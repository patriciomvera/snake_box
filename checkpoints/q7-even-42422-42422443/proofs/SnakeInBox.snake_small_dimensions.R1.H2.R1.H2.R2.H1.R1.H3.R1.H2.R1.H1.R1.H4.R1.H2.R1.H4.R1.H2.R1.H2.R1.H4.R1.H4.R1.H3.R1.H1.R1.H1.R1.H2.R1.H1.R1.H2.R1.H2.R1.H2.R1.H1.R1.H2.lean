import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s35181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 828759099802173576) (lf 9372081002112122585152) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1613893) (lf 1062926485121433612) (lf 1613893) (lf 1613893)) (lf 111830139851395718072385586)) (node (node (lf 900812293645844612) (lf 774704902311346204) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176731410598) (lf 98416223453204) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698569875) (lf 8191237152325639897102) (lf 14698569875) (lf 14698569875)) (lf 8389615725)) (node (node (lf 14429708439) (lf 102266661453876) (lf 14429708439) (lf 14429708439)) (node (lf 2023615) (lf 122057803939920) (lf 2023615) (lf 2023615)) (node (lf 123710025162911) (lf 7231916398394055458848) (lf 123710025162911) (lf 123710025162911)) (lf 141304224686305)) (node (node (lf 18144022421519) (lf 8855301932278463594524) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905971869) (lf 9127100424) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906726115) (lf 8707746005082144538672) (lf 15906726115) (lf 15906726115)) (lf 3162411))) (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 806221308240166920) (lf 1417261) (lf 1417261)) (node (lf 117661570236550) (lf 8707745985290935238668) (lf 117661570236550) (lf 117661570236550)) (lf 8121131093)) (node (node (lf 918828891447050372) (lf 131951596797976) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124835161333661736) (lf 135800424103968) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1540295950055694358) (lf 6493974571253223391252) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 139104664527037)) (node (node (lf 10268893321) (lf 131954281152576) (lf 10268893321) (lf 10268893321)) (node (lf 12416622761) (lf 15838666860) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329633) (lf 10738073632) (lf 70925010329633) (lf 70925010329633)) (lf 3416479)) (node (node (lf 999903581619609742) (lf 8855446054063609479208) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523341855) (lf 8781532959386884407304) (lf 8523341855) (lf 8523341855)) (node (lf 13429788191944845590572) (lf 12617121852) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 1062947927477813256) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794253) (lf 9445795892225754628108) (lf 1794253) (lf 1794253)) (lf 16443416757)) (node (node (lf 172051) (lf 94568603549726) (lf 172051) (lf 172051)) (node (lf 434227) (lf 974884) (lf 434227) (lf 434227)) (node (lf 15101239449) (lf 792714903646765076) (lf 15101239449) (lf 15101239449)) (lf 140204578824415)) (node (node (lf 155035032076306) (lf 131956697071716) (lf 155035032076306) (lf 155035032076306)) (node (lf 1126004373065261234) (lf 9445363544462503018504) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15772475619) (lf 11811553316) (lf 15772475619) (lf 15772475619)) (lf 3244303)) (node (node (lf 8265006124671624773784) (lf 8855446056262632734764) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567457) (lf 5903597691702104670220) (lf 70922862567457) (lf 70922862567457)) (node (lf 13503584177088541573222) (lf 8781713136357328388164) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 10470121500) (lf 11208351879) (lf 11208351879)) (node (lf 7449485359) (lf 1153057303689166860) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 882783596853886990) (lf 16040845519) (lf 16040845519)) (lf 1153058410315284664)) (node (node (lf 117108525670547) (lf 138549740404776) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675520925874) (lf 1062946276330856496) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8389402653) (lf 1153002877057892372) (lf 8389402653) (lf 8389402653)) (lf 70927023743041)) (node (node (lf 33537050976269) (lf 9371657643955939688476) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311925) (lf 8191020976244990836744) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 130849266335780) (lf 1892455) (lf 1892455)) (lf 3195163)) (node (node (lf 3154452519) (lf 9298239976024551850036) (lf 3154452519) (lf 3154452519)) (node (lf 106115557105825) (lf 8781316788803793485836) (lf 106115557105825) (lf 106115557105825)) (node (lf 70926084202577) (lf 140753461313646) (lf 70926084202577) (lf 70926084202577)) (lf 3260753)))) (node (node (node (node (lf 155655) (lf 3309923) (lf 155655) (lf 155655)) (node (lf 828759099802173576) (lf 9372026971011221946454) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 11953940559313576148996) (lf 792710505600253964) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2007219)) (node (node (lf 1155211) (lf 1008905279020490804) (lf 1155211) (lf 1155211)) (node (lf 1071961176664227982) (lf 9933086740) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933397) (lf 999877188910710798) (lf 5704933397) (lf 5704933397)) (lf 70926889492541)) (node (node (lf 18143619768329) (lf 131953475846196) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361316282518) (lf 129754385449040) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612319) (lf 8707655924293503942688) (lf 140202699612319) (lf 140202699612319)) (lf 9482770506747171700960)) (node (node (lf 6375596047) (lf 8264916056523206393896) (lf 6375596047) (lf 6375596047)) (node (lf 9298023808194401697948) (lf 7231916385199915925512) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1941613) (lf 1062946276331094064) (lf 1941613) (lf 1941613)) (lf 3309867))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 7315267629) (lf 806225706286743560) (lf 7315267629) (lf 7315267629)) (node (lf 1646665) (lf 9395896332) (lf 1646665) (lf 1646665)) (lf 7852564565)) (node (node (lf 1215997190170861574) (lf 98966515908636) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 106114751783081) (lf 16577200160) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038103) (lf 87970862596116) (lf 14967038103) (lf 14967038103)) (lf 1153060609606910140)) (node (node (lf 101715094446217) (lf 123158724870216) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 16577839214) (lf 12953526425) (lf 12953526425)) (node (lf 70925010214945) (lf 122056528871456) (lf 70925010214945) (lf 70925010214945)) (lf 3211529)) (node (node (lf 35736342732825) (lf 9298239969427482083368) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114341567) (lf 1071931485487497224) (lf 17114341567) (lf 17114341567)) (node (lf 139104127590573) (lf 140750105870396) (lf 139104127590573) (lf 139104127590573)) (lf 3309885))) (node (node (node (lf 882786900221427845) (lf 3449251) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 59927477723149) (lf 806222408020246540) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925327) (lf 81373390077966) (lf 1925327) (lf 1925327)) (lf 974935)) (node (node (lf 14161191059) (lf 94569274638376) (lf 14161191059) (lf 14161191059)) (node (lf 1482931) (lf 130853897093156) (lf 1482931) (lf 1482931)) (node (lf 15101141145) (lf 8781442893991406600212) (lf 15101141145) (lf 15101141145)) (lf 9445881521099733975230)) (node (node (lf 4093911069) (lf 139654083887216) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026805) (lf 6936615357632695353352) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930162520133) (lf 12616957988) (lf 59930162520133) (lf 59930162520133)) (lf 3178773)) (node (node (lf 303139) (lf 9372026947921477763116) (lf 303139) (lf 303139)) (node (lf 96718788228421268288241696) (lf 7231763265011608305676) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140203907735783) (lf 15838576720) (lf 140203907735783) (lf 140203907735783)) (lf 3424585))) (node (node (node (lf 1122313) (lf 11274838056) (lf 1122313) (lf 1122313)) (node (lf 4228243471) (lf 846775145766289422) (lf 4228243471) (lf 4228243471)) (node (lf 1513271053890756680) (lf 1062927584633061390) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 8523833403)) (node (node (lf 7822230220957885309074) (lf 102266124582956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 466967) (lf 1071955129416925232) (lf 466967) (lf 466967)) (node (lf 191323345518620) (lf 9445732846229017837588) (lf 191323345518620) (lf 191323345518620)) (lf 70926889525345)) (node (node (lf 88521223348365) (lf 8855193845887406506012) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810909) (lf 6493974564656153624584) (lf 68723570810909) (lf 68723570810909)) (node (lf 1108016365720846502) (lf 1153043558988234788) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326235)) (node (node (lf 15503532199) (lf 9298239979323086733370) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695665) (lf 720652911562194956) (lf 141300197695665) (lf 141300197695665)) (lf 70926084186161) (lf 3359063)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 7181131821) (lf 9298276029010826690656) (lf 7181131821) (lf 7181131821)) (node (lf 1026937276964864197) (lf 8781442889593360089100) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 2056419)) (node (node (lf 147337511018500) (lf 1135030259721961539) (lf 147337511018500) (lf 147337511018500)) (node (lf 35737416622121) (lf 1153019920830693396) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916741) (lf 122055320911886) (lf 14295916741) (lf 14295916741)) (lf 8389500989)) (node (node (lf 10330428900450345598996) (lf 123157785346106) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639541) (lf 135805658841168) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161129118) (lf 8707709967489032486944) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9482770504547611443392)) (node (node (lf 105014166282383) (lf 8264952085320225423400) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592303) (lf 8707655911099364409352) (lf 4362592303) (lf 4362592303)) (node (lf 68726792478821) (lf 8781650074967428808752) (lf 68726792478821) (lf 68726792478821)) (lf 3211569))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (node (lf 4094009357) (lf 98415417786376) (lf 4094009357) (lf 4094009357)) (node (lf 1477224663142137864) (lf 122055186694156) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 16712114405)) (node (node (lf 1215997190170861574) (lf 116558702215196) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 132504104607917) (lf 98418102239268) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150809) (lf 882786895388770324) (lf 14430150809) (lf 14430150809)) (lf 70927023726687)) (node (node (lf 10805780617) (lf 131955623329876) (lf 10805780617) (lf 10805780617)) (node (lf 9150449853405299277976) (lf 630578717038575624) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345490593) (lf 129753110380576) (lf 141302345490593) (lf 141302345490593)) (lf 3178765)) (node (node (lf 10625756967207516225564) (lf 9297969755648862617644) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819226783) (lf 9445732839631948070920) (lf 12819226783) (lf 12819226783)) (node (lf 9298240007368015970476) (lf 1071964470836330564) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884109) (lf 882803942651101196) (lf 130304812884109) (lf 130304812884109)) (node (lf 1053962173398220938) (lf 6493974567954688507918) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 2023639)) (node (node (lf 46730922074131) (lf 105564391079976) (lf 46730922074131) (lf 46730922074131)) (node (lf 1482805) (lf 999895880608145456) (lf 1482805) (lf 1482805)) (node (lf 1117010369560772760) (lf 882786896194338836) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023841401)) (node (node (lf 237589) (lf 6346436649659320827928) (lf 237589) (lf 237589)) (node (lf 33539064504365) (lf 78074452492296) (lf 33539064504365) (lf 33539064504365)) (node (lf 13134604253569890156580) (lf 999906875724562468) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3326229)) (node (node (lf 55528088969251) (lf 9372026949020989390894) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115691421857) (lf 8781289767206029213708) (lf 106115691421857) (lf 106115691421857)) (node (lf 9372026984762366017742) (lf 1153051255569743952) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3195211))) (node (node (node (lf 9740205143286557491204) (lf 12483387450) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318524477583) (lf 9530433550) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271053890756680) (lf 8191147080333092323342) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16980599003)) (node (node (lf 2080579607) (lf 123156845821996) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 1071960077420576828) (lf 1564857) (lf 1564857)) (node (lf 53332690001951) (lf 8781713109969049321492) (lf 53332690001951) (lf 53332690001951)) (lf 70926621089857)) (node (node (lf 87971467526284) (lf 7822194192156302082076) (lf 87971467526284) (lf 87971467526284)) (node (lf 95509714830349899516968988) (lf 87970057289736) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8255283307) (lf 1071986461069115428) (lf 8255283307) (lf 8255283307)) (lf 3293473)) (node (node (lf 22542605918217) (lf 9298167925027583557696) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445602264933595545776) (lf 8781370831999322030092) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 141303419363565) (lf 3195229)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 1342130966160048162) (lf 9372063014101892137072) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1026937276964839556) (lf 8781496932788888633356) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1728691)) (node (node (lf 112710479093893) (lf 95667712540696) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446953) (lf 792721503333777440) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098995421161226388) (lf 130851414065166) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139105067180221)) (node (node (lf 84122774184073) (lf 138550948364346) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 1062971569863491678) (lf 3825541145) (lf 3825541145)) (node (lf 8657838175) (lf 8707745996286051516448) (lf 8657838175) (lf 8657838175)) (lf 3252619)) (node (node (lf 122608365592719) (lf 8855337967672552390696) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 8781496930589865377800) (lf 4228341791) (lf 4228341791)) (node (lf 68727060930605) (lf 8781713125362212110384) (lf 68727060930605) (lf 68727060930605)) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 98415418146824) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490495625) (lf 129751768203276) (lf 13490495625) (lf 13490495625)) (lf 16980549845)) (node (node (lf 927837190347636870) (lf 136349911810076) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1080969475564880044) (lf 12013142052) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711868617) (lf 1062930883167944724) (lf 16711868617) (lf 16711868617)) (lf 141304358985951)) (node (node (lf 3959676957) (lf 131956428636256) (lf 3959676957) (lf 3959676957)) (node (lf 516155) (lf 8190984947447971807240) (lf 516155) (lf 516155)) (node (lf 106993846205060452603936802) (lf 9445804910420125663264) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3293453)) (node (node (lf 123708011454623) (lf 9298023798844391161900) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356162593) (lf 8781713103371979554824) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826572574827) (lf 8781650085962545086532) (lf 69826572574827) (lf 69826572574827)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 129754989961356) (lf 9396215820) (lf 129754989961356) (lf 129754989961356)) (node (lf 129756131000460) (lf 8707583856803861233678) (lf 129756131000460) (lf 129756131000460)) (lf 1693423836756623416)) (node (node (lf 83418980732527781374738436) (lf 123156577386536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568007182266614972436) (lf 11811577904) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16846151899) (lf 999880487445594132) (lf 16846151899) (lf 16846151899)) (lf 70927023808625)) (node (node (lf 18143888187405) (lf 6346391615862070296604) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860077) (lf 666607514057605128) (lf 68723570860077) (lf 68723570860077)) (node (lf 129757741859012) (lf 1153029265336860708) (lf 129757741859012) (lf 129757741859012)) (lf 3473689)) (node (node (lf 88253503491431971867082756) (lf 7896071253637961613364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744801) (lf 7231790286609372577804) (lf 141300197744801) (lf 141300197744801)) (node (lf 1974385) (lf 8781713150650979549278) (lf 1974385) (lf 1974385)) (lf 3342667))) (node (node (node (lf 110512261111941) (lf 15033524320) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403519221903) (lf 98416223092756) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698586323) (lf 7231970431693979353102) (lf 14698586323) (lf 14698586323)) (lf 17114816699)) (node (node (lf 10268893319) (lf 138550008840236) (lf 10268893319) (lf 10268893319)) (node (lf 1466535) (lf 13154803780) (lf 1466535) (lf 1466535)) (node (lf 1576329145255452702) (lf 999887084515000352) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 141304358969537)) (node (node (lf 846764701413179532) (lf 6862999529118679597084) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 139101174472877) (lf 846751500763168776) (lf 139101174472877) (lf 139101174472877)) (node (lf 909419) (lf 8707709976285125509168) (lf 909419) (lf 909419)) (lf 3227941)) (node (node (lf 31339370061833) (lf 9298239982621621616704) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602263833815416992) (lf 882782497342259212) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 140753663541484) (lf 3342685))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (node (lf 101166882300070) (lf 9372026963314640552008) (lf 101166882300070) (lf 101166882300070)) (node (lf 55531042054213) (lf 1071933684510392332) (lf 55531042054213) (lf 55531042054213)) (lf 2056437)) (node (node (lf 7379454317793297612932) (lf 1008900880973979692) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071953480082833550) (lf 135799618797588) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 981902380739747986) (lf 107761669537806) (lf 981902380739747986) (lf 981902380739747986)) (lf 8389615677)) (node (node (lf 14429642887) (lf 105565196386356) (lf 14429642887) (lf 14429642887)) (node (lf 1368215) (lf 1466448) (lf 1368215) (lf 1368215)) (node (lf 140202833862863) (lf 792721500716531744) (lf 140202833862863) (lf 140202833862863)) (lf 141303956250849)) (node (node (lf 52229017165839) (lf 6420241649148895789096) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905906333) (lf 1062924286098178056) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846266603) (lf 8781532981377116962864) (lf 16846266603) (lf 16846266603)) (lf 3195179))) (node (node (node (lf 1335435) (lf 3211631) (lf 1335435) (lf 1335435)) (node (lf 3288703013) (lf 1112466082901360648) (lf 3288703013) (lf 3288703013)) (node (lf 126457663258758) (lf 8781532961585907662860) (lf 126457663258758) (lf 126457663258758)) (lf 8121131061)) (node (node (lf 918828892453707914) (lf 86871887822876) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318524526761) (lf 10737836064) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967038163) (lf 6936696429023057936404) (lf 14967038163) (lf 14967038163)) (lf 1153060609606975724)) (node (node (lf 88520954912905) (lf 136352327729216) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622745) (lf 16577822828) (lf 12416622745) (lf 12416622745)) (node (lf 8657838161) (lf 1062937480238071840) (lf 8657838161) (lf 8657838161)) (lf 3514795)) (node (node (lf 1318945) (lf 9298167911833444024360) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 999873890375827464) (lf 12953575611) (lf 12953575611)) (node (lf 13429788193594314358828) (lf 122058407919676) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3506487))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 33538124849165) (lf 1071931485487259656) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925325) (lf 6493920524759159963662) (lf 1925325) (lf 1925325)) (lf 991351)) (node (node (lf 188435) (lf 95668115193886) (lf 188435) (lf 188435)) (node (lf 483379) (lf 2023460) (lf 483379) (lf 483379)) (node (lf 16711852233) (lf 8191147083631627206676) (lf 16711852233) (lf 16711852233)) (lf 140203773386943)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (node (lf 137451571470514) (lf 5460875831733246869512) (lf 137451571470514) (lf 137451571470514)) (node (lf 15504007331) (lf 1062946276330831908) (lf 15504007331) (lf 15504007331)) (lf 3260687)) (node (node (lf 1008911880453079196) (lf 9298167914032467279916) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35737953509409) (lf 639588115316588556) (lf 35737953509409) (lf 35737953509409)) (node (lf 13503521126143666995246) (lf 14898937936) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3293509))) (node (node (node (lf 1171591) (lf 10469531676) (lf 1171591) (lf 1171591)) (node (lf 61026184060943) (lf 806225706689396750) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972559) (lf 78070694576142) (lf 14966972559) (lf 14966972559)) (lf 8523849851)) (node (node (lf 117110136348821) (lf 139649252048936) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296319124) (lf 1062947930162167856) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389304349) (lf 122055723565076) (lf 8389304349) (lf 8389304349)) (lf 70927023611969)) (node (node (lf 1946329101) (lf 7822176177757792567324) (lf 1946329101) (lf 1946329101)) (node (lf 68723839311917) (lf 81372987424776) (lf 68723839311917) (lf 68723839311917)) (node (lf 1612353544697692198) (lf 14898937892) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3244315)) (node (node (lf 11342766243) (lf 9372026952319524274228) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728433) (lf 720652908609404940) (lf 141300197728433) (lf 141300197728433)) (lf 70926084202545) (lf 3293521)))) (node (node (node (node (lf 286727) (lf 3342691) (lf 286727) (lf 286727)) (node (lf 101166882300040) (lf 9150666047623862812768) (lf 101166882300040) (lf 101166882300040)) (node (lf 11953940565910645915652) (lf 8191147079233580695564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2056439)) (node (node (lf 1171595) (lf 1008908577555374138) (lf 1171595) (lf 1171595)) (node (lf 1450033) (lf 1062947928283119636) (lf 1450033) (lf 1450033)) (node (lf 7852433477) (lf 9530114062) (lf 7852433477) (lf 7852433477)) (lf 8658067517)) (node (node (lf 18143619751945) (lf 138550545711156) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515577) (lf 129750358917200) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161194702) (lf 8781442900588476366880) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9482770506747171700928)) (node (node (lf 52228882882575) (lf 8855211866882985787432) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298023808194401632412) (lf 792708306576998408) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 62129722712165) (lf 1071953475720052784) (lf 62129722712165) (lf 62129722712165)) (lf 3326251))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 4094009381) (lf 1112470480947937288) (lf 4094009381) (lf 4094009381)) (node (lf 44535120437257) (lf 1062926485121794060) (lf 44535120437257) (lf 44535120437257)) (lf 7852564533)) (node (node (lf 148436083138566) (lf 102265050841116) (lf 148436083138566) (lf 148436083138566)) (node (lf 132503030849705) (lf 1062947929088426016) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761431) (lf 8707583860102396117012) (lf 1761431) (lf 1761431)) (lf 1139548161054703804)) (node (node (lf 10268876937) (lf 131954818023496) (lf 10268876937) (lf 10268876937)) (node (lf 16711688377) (lf 17181335680) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450596896) (lf 8707863089876363362336) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3227913)) (node (node (lf 53330676293661) (lf 9372026945722454507560) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325103) (lf 122054918258696) (lf 12819325103) (lf 12819325103)) (node (lf 9298240007368016167116) (lf 999906875724660804) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3326269))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 98415686221836) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695883) (lf 8707529813608332689422) (lf 1695883) (lf 1695883)) (lf 2040055)) (node (node (lf 945853788350218387) (lf 95668786282536) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1532083) (lf 130849870561316) (lf 1532083) (lf 1532083)) (node (lf 16711950489) (lf 7231970434992514236436) (lf 16711950489) (lf 16711950489)) (lf 9445881518900173848766)) (node (node (lf 270365) (lf 138555109113976) (lf 270365) (lf 270365)) (node (lf 35738222026797) (lf 7231763262812585050120) (lf 35738222026797) (lf 35738222026797)) (node (lf 55531981545509) (lf 1062952873400696868) (lf 55531981545509) (lf 55531981545509)) (lf 3195157)) (node (node (lf 6644080675) (lf 9372062976718496792620) (lf 6644080675) (lf 6644080675)) (node (lf 96718788228421268288176160) (lf 639588118269378572) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 132507192058031) (lf 15972810832) (lf 132507192058031) (lf 132507192058031)) (lf 3457353))) (node (node (node (lf 22541666164743) (lf 11543863340) (lf 22541666164743) (lf 22541666164743)) (node (lf 7449468943) (lf 882803942785318926) (lf 7449468943) (lf 7449468943)) (node (lf 184724396580936) (lf 1071934784022020110) (lf 184724396580936) (lf 184724396580936)) (lf 8255266875)) (node (node (lf 7822230218758660702340) (lf 105564659515436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 974871) (lf 1071953476324278320) (lf 974871) (lf 974871)) (node (lf 191323345420316) (lf 129752305074196) (lf 191323345420316) (lf 191323345420316)) (lf 70926889525313)) (node (node (lf 103914654638229) (lf 9297915703657241051164) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570745373) (lf 6936696422425988169736) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925227) (lf 15838576676) (lf 1925227) (lf 1925227)) (lf 3178785)) (node (node (lf 15503515811) (lf 8412724209487914467392) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695649) (lf 8191075021639542636556) (lf 141300197695649) (lf 141300197695649)) (lf 62129722499121) (lf 3424599)))) (node (node (node (node (lf 548899) (lf 3457383) (lf 548899) (lf 548899)) (node (lf 7181033507) (lf 9372063005305799114848) (lf 7181033507) (lf 7181033507)) (node (lf 954875284611965060) (lf 7231970430594467725324) (lf 954875284611965060) (lf 954875284611965060)) (lf 2056371)) (node (node (lf 147337511141389) (lf 1144037459110920259) (lf 147337511141389) (lf 147337511141389)) (node (lf 62125695688745) (lf 98417028399136) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443416773) (lf 8781650056275731136526) (lf 16443416773) (lf 16443416773)) (lf 114852675792889672658419772)) (node (node (lf 10330428896601853558792) (lf 125356808634426) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 14898937907) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918370892693662) (lf 882793493264105504) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9482761497348356702400)) (node (node (lf 122606352326799) (lf 8265006128515753967656) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592287) (lf 8781442887394336833544) (lf 4362592287) (lf 4362592287)) (node (lf 68726792478765) (lf 129754184122416) (lf 68726792478765) (lf 68726792478765)) (lf 3244337))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 7315365933) (lf 806241099449761800) (lf 7315365933) (lf 7315365933)) (node (lf 1646789) (lf 8707863078881247084556) (lf 1646789) (lf 1646789)) (lf 16712114389)) (node (node (lf 96217938911367) (lf 123155772080156) (lf 96217938911367) (lf 96217938911367)) (node (lf 864788446912544936) (lf 103366105989156) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101255881) (lf 81369229459476) (lf 15101255881) (lf 15101255881)) (lf 115457138711704186634747966)) (node (node (lf 12416458905) (lf 138552693194836) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 6936606350433440595976) (lf 1531963) (lf 1531963)) (node (lf 17248821409) (lf 130852622024736) (lf 17248821409) (lf 17248821409)) (lf 3195149)) (node (node (lf 10625756967207516209176) (lf 7084387488397454164012) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 129751499767816) (lf 17114325167) (lf 17114325167)) (node (lf 9298226494919463764140) (lf 1153029265336959044) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3440961))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (node (lf 103365905588364) (lf 98415686582284) (lf 103365905588364) (lf 103365905588364)) (node (lf 15906480325) (lf 6936696425724523053070) (lf 15906480325) (lf 15906480325)) (lf 1693423836756623476)) (node (node (lf 46732801155093) (lf 109962437656616) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661720085) (lf 999897535378866224) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867253129368) (lf 8191237155624174780436) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70927023841393)) (node (node (lf 4093878285) (lf 8855446045267516456984) (lf 4093878285) (lf 4093878285)) (node (lf 33539064504349) (lf 8707502788712033533960) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307497681093) (lf 13153894436) (lf 130307497681093) (lf 130307497681093)) (lf 3375385)) (node (node (lf 29140078370853) (lf 8264979113515059462196) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744829) (lf 5903624713299868942348) (lf 141300197744829) (lf 141300197744829)) (node (lf 8855513644349823500462) (lf 129757271130206) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244363))) (node (node (node (lf 9740205152082650513412) (lf 12482797626) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403519221927) (lf 16577052686) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 96766553096206) (lf 5839167571) (lf 5839167571)) (lf 16980598971)) (node (node (lf 5838675991) (lf 125355869110316) (lf 5838675991) (lf 5838675991)) (node (lf 1515687) (lf 107764152664132) (lf 1515687) (lf 1515687)) (node (lf 69825498701855) (lf 9445804903823055896596) (lf 69825498701855) (lf 69825498701855)) (lf 70926620958785)) (node (node (lf 103364831715476) (lf 8264916049926136627228) (lf 103364831715476) (lf 103364831715476)) (node (lf 139100906021037) (lf 8707583853505326350344) (lf 139100906021037) (lf 139100906021037)) (node (lf 893035) (lf 1153051255569743908) (lf 893035) (lf 893035)) (lf 3326241)) (node (node (lf 26940786663433) (lf 9371954901322555981888) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595545760) (lf 9445453618654073847820) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 132507192107185) (lf 3244381)))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 1204357) (lf 1204357)) (node (lf 1342130966965370924) (lf 9372081028500401651824) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15503909065) (lf 882782498147827724) (lf 15503909065) (lf 15503909065)) (lf 9224480056518695862450)) (node (node (lf 112711552835717) (lf 105563317338136) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681343016) (lf 1112492472791433248) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761367) (lf 140747018862606) (lf 1761367) (lf 1761367)) (lf 141304224719085)) (node (node (lf 10268893333) (lf 109964048269376) (lf 10268893333) (lf 10268893333)) (node (lf 8120639529) (lf 1112518865231642718) (lf 8120639529) (lf 8120639529)) (node (lf 6510338081) (lf 8781532972581023940640) (lf 6510338081) (lf 6510338081)) (lf 3260675)) (node (node (lf 855771900802154638) (lf 8265096200508301541416) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8523341883) (lf 882780299124572168) (lf 8523341883) (lf 8523341883)) (node (lf 13429788193594314408036) (lf 9445795912016963928112) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3424627) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 135798813491208) (lf 59926672416805) (lf 59926672416805)) (node (lf 876611) (lf 130851279847436) (lf 876611) (lf 876611)) (lf 16980549813)) (node (node (lf 927837191354310794) (lf 138548935098396) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1080969475564880040) (lf 16576544804) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430052505) (lf 1071938082556903444) (lf 14430052505) (lf 14430052505)) (lf 141304358887647)) (node (node (lf 155033153011730) (lf 136354475212896) (lf 155033153011730) (lf 155033153011730)) (node (lf 1007675) (lf 76974940848136) (lf 1007675) (lf 1007675)) (node (lf 15504023779) (lf 882802288551657508) (lf 15504023779) (lf 15504023779)) (lf 3326221)) (node (node (lf 123708011454621) (lf 8265096202707324796972) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738222010401) (lf 9445795890026731372552) (lf 35738222010401) (lf 35738222010401)) (node (lf 62129856929839) (lf 129755526299716) (lf 62129856929839) (lf 62129856929839)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877965025420) (lf 16577036300) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1827023) (lf 8781370833098833657870) (lf 1827023) (lf 1827023)) (lf 17249018101)) (node (node (lf 83418980840616371656237074) (lf 125355600674856) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103916265447573) (lf 12013928496) (lf 103916265447573) (lf 103916265447573)) (node (lf 137453853434066) (lf 9932767252) (lf 137453853434066) (lf 137453853434066)) (lf 70927023808609)) (node (node (lf 2214830101) (lf 8264852999531353325596) (lf 2214830101) (lf 2214830101)) (node (lf 68723570860061) (lf 6493920521460625080328) (lf 68723570860061) (lf 68723570860061)) (node (lf 134155788370116) (lf 122052099571748) (lf 134155788370116) (lf 134155788370116)) (lf 3490073)) (node (node (lf 88255274378863047984037892) (lf 8265006135112823734324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557171377) (lf 666609716033650700) (lf 106115557171377) (lf 106115557171377)) (node (lf 70926084202605) (lf 9445795937305731367006) (lf 70926084202605) (lf 70926084202605)) (lf 3178833))) (node (node (node (lf 110512261243017) (lf 15033172035) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403384938639) (lf 135799618437140) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 103363622961166) (lf 14295916691) (lf 14295916691)) (lf 16846250171)) (node (node (lf 10671546515) (lf 139649520484396) (lf 10671546515) (lf 10671546515)) (node (lf 1466519) (lf 13154312260) (lf 1466519) (lf 1466519)) (node (lf 12913288357932668993566) (lf 10737713184) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 141304358904033)) (node (node (lf 1302559) (lf 9297969746852769595420) (lf 1302559) (lf 1302559)) (node (lf 139101174472861) (lf 882780298319003656) (lf 139101174472861) (lf 139101174472861)) (node (lf 876643) (lf 882802289357127728) (lf 876643) (lf 876643)) (lf 3309861)) (node (node (lf 10920724719606218145828) (lf 9372026958916594040896) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 565315) (lf 76971182948364) (lf 565315) (lf 565315)) (lf 132507124990128) (lf 3162463))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 286725) (lf 286725)) (node (lf 96768366002312) (lf 9298185950421209350228) (lf 96768366002312) (lf 96768366002312)) (node (lf 11953940565910847266882) (lf 6936768482219049484300) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 2007267)) (node (node (lf 900812294652502150) (lf 1080959575597277230) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071961176731410574) (lf 9932529684) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1744981) (lf 8707745986390446866446) (lf 1744981) (lf 1744981)) (lf 8658067573)) (node (node (lf 7895918115861830975622) (lf 109963242962996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023591) (lf 974928) (lf 2023591) (lf 2023591)) (node (lf 140202699612375) (lf 8191147090228696973344) (lf 140202699612375) (lf 140202699612375)) (lf 141303956250817)) (node (node (lf 2080563215) (lf 6641602578033813061672) (lf 2080563215) (lf 2080563215)) (node (lf 7084401006900703232156) (lf 1071931485487136776) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16040943843) (lf 999895880608383024) (lf 16040943843) (lf 16040943843)) (lf 3244331))) (node (node (node (lf 729663413244969092) (lf 3260783) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 4094042157) (lf 806222407751811080) (lf 4094042157) (lf 4094042157)) (node (lf 126458200129670) (lf 9445615748240659480588) (lf 126458200129670) (lf 126458200129670)) (lf 8389566549)) (node (node (lf 7527046286980775231620) (lf 92369446043676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 12013797408) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761491) (lf 7231844334202947633172) (lf 1761491) (lf 1761491)) (lf 9445872513900345131196)) (node (node (lf 101715631349909) (lf 138551351017536) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622837) (lf 15972810803) (lf 16711622837) (lf 16711622837)) (node (lf 6510223393) (lf 1071944679627030560) (lf 6510223393) (lf 6510223393)) (lf 3383707)) (node (node (lf 35736342749209) (lf 9371954888128416448552) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 9127460872) (lf 12953575599) (lf 12953575599)) (node (lf 132507057823917) (lf 129754989428796) (lf 132507057823917) (lf 132507057823917)) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723173) (lf 1071955126732570632) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679499) (lf 7231790287708884205582) (lf 1679499) (lf 1679499)) (lf 1040503)) (node (node (lf 679955) (lf 102265185058846) (lf 679955) (lf 679955)) (node (lf 417827) (lf 129754385448996) (lf 417827) (lf 417827)) (node (lf 16711852185) (lf 96766955749396) (lf 16711852185) (lf 16711852185)) (lf 9445881521099734106334)) (node (node (lf 2214830101) (lf 136355548954736) (lf 2214830101) (lf 2214830101)) (node (lf 137451705688242) (lf 5903597689503081414664) (lf 137451705688242) (lf 137451705688242)) (node (lf 15772442787) (lf 1071953475719790628) (lf 15772442787) (lf 15772442787)) (lf 3293455)) (node (node (lf 1008911880453079192) (lf 8855464070661142249516) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862469153) (lf 6493893502061884063756) (lf 70922862469153) (lf 70922862469153)) (node (lf 13503584177088541573166) (lf 1062971565098647632) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3342661))) (node (node (node (lf 1237127) (lf 10604339230) (lf 1237127) (lf 1237127)) (node (lf 3154436111) (lf 806232303759261710) (lf 3154436111) (lf 3154436111)) (node (lf 16040714383) (lf 999877188910350350) (lf 16040714383) (lf 16040714383)) (lf 8389615723)) (node (node (lf 6641530511650192507012) (lf 95669054717996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675319574676) (lf 1062946277069520944) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 191323345518676) (lf 8707863083279293595668) (lf 191323345518676) (lf 191323345518676)) (lf 70926889590897)) (node (node (lf 4093878293) (lf 8264898035527627112476) (lf 4093878293) (lf 4093878293)) (node (lf 33538661785629) (lf 8707529810309797806088) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911075) (lf 1062971565098647588) (lf 16040911075) (lf 16040911075)) (lf 3277083)) (node (node (lf 11745435815) (lf 8265006138411358617658) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728417) (lf 6493974566855176880140) (lf 141300197728417) (lf 141300197728417)) (lf 62129856716849) (lf 3342673)))) (node (node (node (node (lf 548871) (lf 3375461) (lf 548871) (lf 548871)) (node (lf 3959808045) (lf 9298240000213807661152) (lf 3959808045) (lf 3959808045)) (node (lf 117111747322053) (lf 96766418878476) (lf 117111747322053) (lf 117111747322053)) (lf 2023651)) (node (node (lf 1155085) (lf 900825483422752832) (lf 1155085) (lf 1155085)) (node (lf 26941189365801) (lf 1112518860265586708) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704818709) (lf 1062927584633421838) (lf 5704818709) (lf 5704818709)) (lf 8389566573)) (node (node (lf 31338296188937) (lf 105565599039546) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362543157) (lf 135805524607056) (lf 4362543157) (lf 4362543157)) (node (lf 8265145767599913156766) (lf 7231970441589584003104) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9482770506747171569856)) (node (node (lf 88521357582479) (lf 6641611585233067819048) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298010295745849426076) (lf 8191147077034557440008) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68727060930667) (lf 122057602613296) (lf 68727060930667) (lf 68727060930667)) (lf 3440943))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 3020201997) (lf 806232303356608520) (lf 3020201997) (lf 3020201997)) (node (lf 180324806459400) (lf 1071933684510752780) (lf 180324806459400) (lf 180324806459400)) (lf 7852433461)) (node (node (lf 148437156880390) (lf 105563585773596) (lf 148437156880390) (lf 148437156880390)) (node (lf 106114751766697) (lf 1112518861070893088) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101255893) (lf 8781370836397368541204) (lf 15101255893) (lf 15101255893)) (lf 1153060609204256956)) (node (node (lf 12416393365) (lf 139651399532616) (lf 12416393365) (lf 12416393365)) (node (lf 12416524441) (lf 5239505895649074839560) (lf 12416524441) (lf 12416524441)) (node (lf 17248821471) (lf 8781650066171335786528) (lf 17248821471) (lf 17248821471)) (lf 3260681)) (node (node (lf 53330676293657) (lf 6862999537914772619308) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 8707863076682223829000) (lf 12819325087) (lf 12819325087)) (node (lf 9298240007368016167084) (lf 13153992772) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 130304812916909) (lf 806241099718197260) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925339) (lf 8781316789903305113614) (lf 1925339) (lf 1925339)) (lf 2089207)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 98418102501424) (lf 1466531) (lf 1466531)) (node (lf 1008923978503880856) (lf 103364025614356) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 9408965512754617893054)) (node (node (lf 1946329101) (lf 139654620758136) (lf 1946329101) (lf 1946329101)) (node (lf 35738222026781) (lf 639585919246123016) (lf 35738222026781) (lf 35738222026781)) (node (lf 59930162274341) (lf 1071960072789655588) (lf 59930162274341) (lf 59930162274341)) (lf 3227925)) (node (node (lf 811043) (lf 8855301942174068244526) (lf 811043) (lf 811043)) (node (lf 96718788228421268019740704) (lf 78074720927756) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407411994799) (lf 17180917840) (lf 131407411994799) (lf 131407411994799)) (lf 3490121))) (node (node (node (lf 40134926082057) (lf 11543273516) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 98415820800014) (lf 61026049777679) (lf 61026049777679)) (node (lf 184725470322760) (lf 7231916388498450808846) (lf 184725470322760) (lf 184725470322760)) (lf 17114833147)) (node (node (lf 7822230220957683957892) (lf 109962706092076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123072213014) (lf 882808893070671932) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846488993820) (lf 130851816718356) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70926889394241)) (node (node (lf 103914654638221) (lf 6641602571436743295004) (lf 103914654638221) (lf 103914654638221)) (node (lf 95507501207548606221221916) (lf 720650712538939400) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7449976939) (lf 15972810788) (lf 7449976939) (lf 7449976939)) (lf 3211553)) (node (node (lf 15503581351) (lf 8855446067257749012544) (lf 15503581351) (lf 15503581351)) (node (lf 141300197630113) (lf 87970325725196) (lf 141300197630113) (lf 141300197630113)) (lf 70926083956785) (lf 3490135)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7181131823) (lf 9372081019704308629600) (lf 7181131823) (lf 7181131823)) (node (lf 1026932878649892996) (lf 103363488743436) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1859795)) (node (node (lf 1206988891270258692) (lf 85772107743256) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 62126769446959) (lf 135800423743520) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295802005) (lf 9445732842930482954254) (lf 14295802005) (lf 14295802005)) (lf 141304224768237)) (node (node (lf 10330428900450345598984) (lf 131953878499386) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543129) (lf 14899634270) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 8191237162221244547104) (lf 1843297) (lf 1843297)) (lf 3162371)) (node (node (lf 122608365609119) (lf 8855301938875533361192) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523358271) (lf 7231970428395444469768) (lf 8523358271) (lf 8523358271)) (node (lf 68727060930661) (lf 130853695766576) (lf 68727060930661) (lf 68727060930661)) (lf 3309873))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 7315234829) (lf 846775145363636232) (lf 7315234829) (lf 7315234829)) (node (lf 13490495625) (lf 8781650055176219508748) (lf 13490495625) (lf 13490495625)) (lf 16712114357)) (node (node (lf 783713206178758790) (lf 125354795368476) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8855301943827497320616) (lf 107764152565796) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711950551) (lf 999880487445233684) (lf 16711950551) (lf 16711950551)) (lf 115457138711704186634616894)) (node (node (lf 12416393353) (lf 125358687682646) (lf 12416393353) (lf 12416393353)) (node (lf 4228358203) (lf 7231754255613330292744) (lf 4228358203) (lf 4228358203)) (node (lf 140752589668512) (lf 140748226822176) (lf 140752589668512) (lf 140752589668512)) (lf 3244301)) (node (node (lf 106113677910173) (lf 9297996777246626889772) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325151) (lf 130851011411976) (lf 17114325151) (lf 17114325151)) (node (lf 9298240007367613317292) (lf 122058944790596) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3506497))) (node (node (node (lf 2617368583) (lf 3539325) (lf 2617368583) (lf 2617368583)) (node (lf 129754989985965) (lf 9395658764) (lf 129754989985965) (lf 129754989985965)) (node (lf 13758931085) (lf 8191075022739054264334) (lf 13758931085) (lf 13758931085)) (lf 13872528070710259515448)) (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 999895882286219312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867118911640) (lf 107762072190996) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023841377)) (node (node (lf 237581) (lf 9298185917435860516888) (lf 237581) (lf 237581)) (node (lf 68723570860085) (lf 8781289765007005958152) (lf 68723570860085) (lf 68723570860085)) (node (lf 134706081079493) (lf 1062957271447273508) (lf 134706081079493) (lf 134706081079493)) (lf 3408153)) (node (node (lf 55528357437477) (lf 8855274923874838855732) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691323553) (lf 6493920523659648335884) (lf 106115691323553) (lf 106115691323553)) (node (lf 9372026984762365821102) (lf 130856782774366) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3260747))) (node (node (node (lf 9740205152083657170950) (lf 12885450816) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 105015240155279) (lf 1062947927880466446) (lf 105015240155279) (lf 105015240155279)) (node (lf 12470386349580669698066) (lf 8707655914397899292686) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 17114816747)) (node (node (lf 5838725143) (lf 131952938975276) (lf 5838725143) (lf 5838725143)) (node (lf 1515671) (lf 135802840023108) (lf 1515671) (lf 1515671)) (node (lf 1576329145255452758) (lf 792721498568949792) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 70926084087873)) (node (node (lf 103364831715468) (lf 9150359765465805717532) (lf 103364831715468) (lf 103364831715468)) (node (lf 139101174472885) (lf 8781370829800298774536) (lf 139101174472885) (lf 139101174472885)) (node (lf 7449960547) (lf 7231970450385677025328) (lf 7449960547) (lf 7449960547)) (lf 3178789)) (node (node (lf 26940786647049) (lf 9298185939426093072448) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595480224) (lf 792710503452672012) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 141303419363505) (lf 3277149)))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 1138823) (lf 1138823)) (node (lf 1342130966965354530) (lf 9372081032898448162936) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15503794311) (lf 8191237151226128269324) (lf 15503794311) (lf 15503794311)) (lf 8389599349)) (node (node (lf 774704907278172292) (lf 109961363914776) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11216124826914795126824) (lf 882803943993278496) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12618104422856248672278) (lf 8781713106670514438158) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304224719037)) (node (node (lf 88520954929289) (lf 123158187999296) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639513) (lf 15838576691) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329681) (lf 9445615759235775758368) (lf 70925010329681) (lf 70925010329681)) (lf 3318163)) (node (node (lf 999887088878010510) (lf 9298113868637915480104) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4228243487) (lf 8191237149027105013768) (lf 4228243487) (lf 4228243487)) (node (lf 13429734148749317144620) (lf 107764756545596) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 3473779) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350157) (lf 12013600776) (lf 33538393350157) (lf 33538393350157)) (node (lf 22146793538) (lf 140746884644876) (lf 22146793538) (lf 22146793538)) (lf 16443547861)) (node (node (lf 7600842271574514024582) (lf 139648446742556) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1080969475564863656) (lf 417828) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101239497) (lf 1153002877057531924) (lf 15101239497) (lf 15101239497)) (lf 141304358887615)) (node (node (lf 155035032076316) (lf 138553498501216) (lf 155035032076316) (lf 155035032076316)) (node (lf 104466222637234) (lf 8707493781512778776584) (lf 104466222637234) (lf 104466222637234)) (node (lf 15772459235) (lf 96762392346660) (lf 15772459235) (lf 15772459235)) (lf 3162383)) (node (node (lf 864779649745649816) (lf 9298113870836938735660) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35738221944865) (lf 9445804897225986129928) (lf 35738221944865) (lf 35738221944865)) (node (lf 69826572574767) (lf 130855037943876) (lf 69826572574767) (lf 69826572574767)) (lf 3195205))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 1062947927746248716) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 792711602964299790) (lf 1958095) (lf 1958095)) (lf 16712114361)) (node (node (lf 83418980840616371454885892) (lf 131952670539816) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702591025301) (lf 11812134960) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389402709) (lf 1062930883168305172) (lf 8389402709) (lf 8389402709)) (lf 70927023808577)) (node (node (lf 2214830093) (lf 9150296715071022415900) (lf 2214830093) (lf 2214830093)) (node (lf 35738221977645) (lf 6936642379230459625480) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008066820260036) (lf 655396) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3522841)) (node (node (lf 88255274414894044026257412) (lf 8265105214304626065460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557171361) (lf 81373255860236) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129856946257) (lf 130857722298476) (lf 62129856946257) (lf 62129856946257)) (lf 3211601))) (node (node (node (lf 756688309476966532) (lf 15301959780) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131404458745999) (lf 846775146168942612) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 8781496933888400261134) (lf 14698602707) (lf 14698602707)) (lf 16846119099)) (node (node (lf 14429642899) (lf 105564793733166) (lf 14429642899) (lf 14429642899)) (node (lf 1564839) (lf 16577495108) (lf 1564839) (lf 1564839)) (node (lf 140202833862875) (lf 1062937480237711392) (lf 140202833862875) (lf 140202833862875)) (lf 141304358772929)) (node (node (lf 2214846479) (lf 9297996768450533867548) (lf 2214846479) (lf 2214846479)) (node (lf 103915996946589) (lf 74772159692808) (lf 103915996946589) (lf 103915996946589)) (node (lf 1007723) (lf 8191237171017337569328) (lf 1007723) (lf 1007723)) (lf 3326245)) (node (node (lf 97318121824393) (lf 9298276011418640646208) (lf 97318121824393) (lf 97318121824393)) (node (lf 680003) (lf 999876089398722572) (lf 680003) (lf 680003)) (lf 140753663541424) (lf 3211615))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 101166412513416) (lf 9372026969911710318676) (lf 101166412513416) (lf 101166412513416)) (node (lf 11953868501719538221060) (lf 7231916387398939181068) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2007251)) (node (node (lf 900812294652502148) (lf 1144009971319988270) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8781505959783715618958) (lf 12013699092) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933445) (lf 8781532962685419290638) (lf 5704933445) (lf 5704933445)) (lf 8658067565)) (node (node (lf 1253401) (lf 123157382692916) (lf 1253401) (lf 1253401)) (node (lf 2023575) (lf 2023504) (lf 2023575) (lf 2023575)) (node (lf 122610245099679) (lf 96767761055776) (lf 122610245099679) (lf 122610245099679)) (lf 141303956119745)) (node (node (lf 4228112399) (lf 6862963506918730334248) (lf 4228112399) (lf 4228112399)) (node (lf 9298023808194401697964) (lf 1152996279987765256) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16846282987) (lf 11811815472) (lf 16846282987) (lf 16846282987)) (lf 3260715))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 3288702989) (lf 1112467182413004808) (lf 3288702989) (lf 3288702989)) (node (lf 126458200178822) (lf 999876089399083020) (lf 126458200178822) (lf 126458200178822)) (lf 8389566517)) (node (node (lf 1171471) (lf 94568469331996) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 10738393120) (lf 132503030849709) (lf 132503030849709)) (node (lf 1827031) (lf 720657309608706068) (lf 1827031) (lf 1827031)) (lf 1153060609606975676)) (node (node (lf 10805780629) (lf 139650862661696) (lf 10805780629) (lf 10805780629)) (node (lf 12953526441) (lf 15973376110) (lf 12953526441) (lf 12953526441)) (node (lf 8657838113) (lf 1153009474127659040) (lf 8657838113) (lf 8657838113)) (lf 3178761)) (node (node (lf 53328528793625) (lf 9150666016837537234984) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 1062924286098538504) (lf 12953575583) (lf 12953575583)) (node (lf 139104396091565) (lf 130854501072956) (lf 139104396091565) (lf 139104396091565)) (lf 3178813))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 1071931486091722760) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794255) (lf 666610815545278478) (lf 1794255) (lf 1794255)) (lf 974951)) (node (node (lf 10134659219) (lf 125354929586206) (lf 10134659219) (lf 10134659219)) (node (lf 417811) (lf 135805524607012) (lf 417811) (lf 417811)) (node (lf 16711950537) (lf 8707655917696434176020) (lf 16711950537) (lf 16711950537)) (lf 9445881521099734106302)) (node (node (lf 2214830093) (lf 138554572243056) (lf 2214830093) (lf 2214830093)) (node (lf 1548349) (lf 639585916293333000) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 882808885621522468) (lf 1876069) (lf 1876069)) (lf 3326223)) (node (node (lf 1008911880453062808) (lf 9150666019036560490540) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 96718788228421268288241712) (lf 6936615359831718608908) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13503584177088541540398) (lf 1071978764487606352) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3375433))) (node (node (node (lf 1368199) (lf 10603749406) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 98415820439566) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 9529753614) (lf 62128917192777) (lf 62128917192777)) (lf 8389615675)) (node (node (lf 7822122132367603810436) (lf 98967589650476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516153) (lf 1112518862144634928) (lf 516153) (lf 516153)) (node (lf 191321466372124) (lf 8781650059574266019860) (lf 191321466372124) (lf 191321466372124)) (lf 70926889590849)) (node (node (lf 4093878285) (lf 8412471988117571960860) (lf 4093878285) (lf 4093878285)) (node (lf 68723570810925) (lf 8781316786604770230280) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911015) (lf 1071978764487606308) (lf 16040911015) (lf 16040911015)) (lf 3293467)) (node (node (lf 11342766215) (lf 9298167921729048674362) (lf 11342766215) (lf 11342766215)) (node (lf 106115288670369) (lf 6936696424625011425292) (lf 106115288670369) (lf 106115288670369)) (lf 70926084186193) (lf 3162451)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 7181033517) (lf 9372026976508780085344) (lf 7181033517) (lf 7181033517)) (node (lf 112713432342661) (lf 8707655913298387664908) (lf 112713432342661) (lf 112713432342661)) (lf 2023603)) (node (node (lf 147336437276676) (lf 1008911876090257472) (lf 147336437276676) (lf 147336437276676)) (node (lf 62125695688749) (lf 1071955127537877012) (lf 62125695688749) (lf 62125695688749)) (node (lf 7852433429) (lf 1071934784022380558) (lf 7852433429) (lf 7852433429)) (lf 8389566525)) (node (node (lf 10330320810210796666888) (lf 109963645616186) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3825639449) (lf 130853897093200) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194654) (lf 103364830920736) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9482770506746634698944)) (node (node (lf 122606352326807) (lf 6862972514117985091624) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592315) (lf 96766150443016) (lf 4362592315) (lf 4362592315)) (node (lf 62129722712109) (lf 8707863098672456384560) (lf 62129722712109) (lf 62129722712109)) (lf 3178801))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 7315234853) (lf 1112477078017802248) (lf 7315234853) (lf 7315234853)) (node (lf 180325276262408) (lf 1152998479011381260) (lf 180325276262408) (lf 180325276262408)) (lf 16980582645)) (node (node (lf 148437157003279) (lf 109961632350236) (lf 148437157003279) (lf 148437157003279)) (node (lf 132503030833321) (lf 1112519960582537248) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711868629) (lf 792714901499183124) (lf 16711868629) (lf 16711868629)) (lf 2089087)) (node (node (lf 101715631349897) (lf 123159530176596) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622825) (lf 5903588682303826657288) (lf 16711622825) (lf 16711622825)) (node (lf 15101321377) (lf 9445732852826087604256) (lf 15101321377) (lf 15101321377)) (lf 3326217)) (node (node (lf 10625756950164884652056) (lf 7084360466799689891884) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325179) (lf 8781650052977196253192) (lf 17114325179) (lf 17114325179)) (node (lf 8855504637150434525356) (lf 1062957271447371844) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375425))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577741) (lf 846775145632071692) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794187) (lf 9445399576558056931342) (lf 1794187) (lf 1794187)) (lf 2023655)) (node (node (lf 29138736029715) (lf 102265856147496) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466515) (lf 135801497845808) (lf 1466515) (lf 1466515)) (node (lf 1117015867253227672) (lf 8781496937186935144468) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2105473)) (node (node (lf 4093878293) (lf 6346382606463792283672) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311931) (lf 8190993954647226564616) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134604257418382426148) (lf 107757508788260) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3277077)) (node (node (lf 124256760676515) (lf 8855446057362144362542) (lf 124256760676515) (lf 124256760676515)) (node (lf 96718788228420168508112928) (lf 8707502790911056789516) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 140203773452463) (lf 1071986461069115472) (lf 140203773452463) (lf 140203773452463)) (lf 3162443))) (node (node (node (lf 9740061028098481635332) (lf 12080144436) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91277957943850287122137102) (lf 12013649934) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 184725470445649) (lf 792711605111881742) (lf 184725470445649) (lf 184725470445649)) (lf 16980599019)) (node (node (lf 7822230220957885309060) (lf 116559775957036) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515699) (lf 12617932860) (lf 1515699) (lf 1515699)) (node (lf 1826911) (lf 140747421515796) (lf 1826911) (lf 1826911)) (lf 70926621089889)) (node (node (lf 103914386137229) (lf 6862963500321660567580) (lf 103914386137229) (lf 103914386137229)) (node (lf 95509714830349899919622172) (lf 8191075019440519381000) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7315742819) (lf 17180917796) (lf 7315742819) (lf 7315742819)) (lf 3277089)) (node (node (lf 1384489) (lf 9150593972437638709312) (lf 1384489) (lf 1384489)) (node (lf 7121298999747529801888) (lf 8707583855704349605900) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 13577380161132323242032) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 1342104577880981538) (lf 9298276037806919712880) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1026937276696404100) (lf 8707709956493916209164) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1859763)) (node (node (lf 95118293049477) (lf 92369177608216) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672361) (lf 792721498770374688) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443416725) (lf 129751902421006) (lf 16443416725) (lf 16443416725)) (lf 141304224768189)) (node (node (lf 10330428900450345582600) (lf 136351925076026) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8120705081) (lf 14899142750) (lf 8120705081) (lf 8120705081)) (node (lf 6510338129) (lf 107762877497376) (lf 6510338129) (lf 6510338129)) (lf 3227907)) (node (node (lf 122606218043535) (lf 8265042157312772997160) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 103363220307976) (lf 4228341807) (lf 4228341807)) (node (lf 62129722662957) (lf 140749300564016) (lf 62129722662957) (lf 62129722662957)) (lf 3326257))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350181) (lf 882803942382665736) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646729) (lf 9445732841830971326476) (lf 1646729) (lf 1646729)) (lf 16980549861)) (node (node (lf 927828394254614662) (lf 131951865233436) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1080961229026328744) (lf 135802839924772) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 15101255833) (lf 9932406804) (lf 15101255833) (lf 15101255833)) (lf 141304358985967)) (node (node (lf 6789122479188201341064) (lf 125359358771296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 499771) (lf 630578719991365640) (lf 499771) (lf 499771)) (node (lf 7181475939) (lf 8781713116566119088160) (lf 7181475939) (lf 7181475939)) (lf 3260685)) (node (node (lf 123705863954589) (lf 8265006130714777223212) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 140746616209416) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 8707863109667572662340) (lf 1957999) (lf 1957999)) (lf 3522881))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 129754184654988) (lf 12013633548) (lf 129754184654988) (lf 129754184654988)) (node (lf 15906480269) (lf 87970459942926) (lf 15906480269) (lf 15906480269)) (lf 1693419988264583224)) (node (node (lf 83417800140907063963435012) (lf 117659019165736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337364) (lf 1112511165563125808) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967070931) (lf 8781532965983954173972) (lf 14967070931) (lf 14967070931)) (lf 70927023841345)) (node (node (lf 499741) (lf 9372026936926361485336) (lf 499741) (lf 499741)) (node (lf 33539064438813) (lf 5903624711100845686792) (lf 33539064438813) (lf 33539064438813)) (node (lf 134156258156770) (lf 1071964470836232228) (lf 134156258156770) (lf 134156258156770)) (lf 3424537)) (node (node (lf 55528894308389) (lf 9297996781644673400884) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744817) (lf 6936642381429482881036) (lf 141300197744817) (lf 141300197744817)) (node (lf 9372022478413690945710) (lf 140752387571806) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3293515))) (node (node (node (lf 9740205152083657170948) (lf 13422911560) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131404458762415) (lf 1071955127135223822) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 8781442890692871716878) (lf 14430150867) (lf 14430150867)) (lf 17114816731)) (node (node (lf 10671562903) (lf 136350985551916) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 13153894451) (lf 1564851) (lf 1564851)) (node (lf 1576312652513853470) (lf 87966299226144) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 141304359002361)) (node (node (lf 103364630315148) (lf 9297933718055750565916) (lf 103364630315148) (lf 103364630315148)) (node (lf 106115557073053) (lf 9445453616455050592264) (lf 106115557073053) (lf 106115557073053)) (node (lf 8255299691) (lf 103365904662576) (lf 8255299691) (lf 8255299691)) (lf 3195173)) (node (node (lf 31338833158153) (lf 9150666030031676768320) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602264933327044768) (lf 846753699786424332) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 141303419347121) (lf 3293533)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 1342130966965370914) (lf 1466487) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 126458200178888) (lf 107761535320076) (lf 126458200178888) (lf 126458200178888)) (lf 8121131109)) (node (node (lf 918820095354028164) (lf 123155503644696) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11216124835161333678124) (lf 98417028759584) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1540295949585891350) (lf 720657306655916052) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 141304224653501)) (node (node (lf 10805780631) (lf 125357211287616) (lf 10805780631) (lf 10805780631)) (node (lf 12953526453) (lf 15839158380) (lf 12953526453) (lf 12953526453)) (node (lf 53332689952801) (lf 999887084515360800) (lf 53332689952801) (lf 53332689952801)) (lf 3326211)) (node (node (lf 999903581619609750) (lf 8412724196293774934056) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8523341871) (lf 107761266884616) (lf 8523341871) (lf 8523341871)) (node (lf 13429788193594314407980) (lf 8781532987974186729532) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3408183))) (node (node (node (lf 10000343173) (lf 3539315) (lf 10000343173) (lf 10000343173)) (node (lf 59927477755949) (lf 16577003528) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695949) (lf 8781713105571002810380) (lf 1695949) (lf 1695949)) (lf 16443547829)) (node (node (lf 1204243) (lf 92369580261406) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1466404) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 7231916391796985692180) (lf 16711950549) (lf 16711950549)) (lf 141304358756543)) (node (node (lf 155035032059922) (lf 139653010145376) (lf 155035032059922) (lf 155035032059922)) (node (lf 1126004373065261234) (lf 8781280757807751200776) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15369789603) (lf 999895880608120868) (lf 15369789603) (lf 15369789603)) (lf 3211535)) (node (node (lf 1008894837821505688) (lf 8412724198492798189612) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 70922862567473) (lf 5460875833932270125068) (lf 70922862567473) (lf 70922862567473)) (node (lf 69826438324271) (lf 140750642741316) (lf 69826438324271) (lf 69826438324271)) (lf 3227973))) (node (node (node (lf 10134610055) (lf 10201096216) (lf 10134610055) (lf 10134610055)) (node (lf 3288719375) (lf 1112518859728715788) (lf 3288719375) (lf 3288719375)) (node (lf 1695887) (lf 846754799298052110) (lf 1695887) (lf 1695887)) (lf 17249018041)) (node (node (lf 83418980840616371656237060) (lf 136350717116456) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 846777897163571348) (lf 16577331248) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6510256157) (lf 1071938082557263892) (lf 6510256157) (lf 6510256157)) (lf 70927023743073)) (node (node (lf 4093911069) (lf 9297870667660967264284) (lf 4093911069) (lf 4093911069)) (node (lf 35738221977629) (lf 666607517010395144) (lf 35738221977629) (lf 35738221977629)) (node (lf 134156258156740) (lf 129749620490276) (lf 134156258156740) (lf 134156258156740)) (lf 3162395)) (node (node (lf 88255274414894044227608580) (lf 9298167918430513791028) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197728441) (lf 8707529812508821061644) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129856946225) (lf 140753327095916) (lf 62129856946225) (lf 62129856946225)) (lf 3244369))) (node (node (node (lf 900803497552822404) (lf 16107044931) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 855780697969049742) (lf 882803943187972116) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430134419) (lf 882783597659455502) (lf 14430134419) (lf 14430134419)) (lf 2072701)) (node (node (lf 10671546503) (lf 131953073193006) (lf 10671546503) (lf 10671546503)) (node (lf 1564823) (lf 1062957276212330564) (lf 1564823) (lf 1564823)) (node (lf 123710025195679) (lf 1071944679626670112) (lf 123710025195679) (lf 123710025195679)) (lf 141304224751809)) (node (node (lf 6375612447) (lf 8265006121918684200988) (lf 6375612447) (lf 6375612447)) (node (lf 139100905971885) (lf 999873890375467016) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040960235) (lf 107763951239216) (lf 16040960235) (lf 16040960235)) (lf 3375401)) (node (node (lf 101716705222793) (lf 9372062987713613070400) (lf 101716705222793) (lf 101716705222793)) (node (lf 811075) (lf 9395535884) (lf 811075) (lf 811075)) (lf 140753663525040) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p35181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbe17687b90f491d8642787608e5b1cb43b747f19caa1fc27a2c76d03653d0e0aa814b17cd3d063948733909e1cca79fc3c51b510d0616583408feb1fd441387c08d9319dc3644f3d8d22167a717ce2f05413b660148ed89e2f33ac2468dba8f033c5c3c04f3b80ae00fc03e4f398d7a09f42ea4f378cbe04b42674f35866e2432799c927123a1b6c4914f318a4e13a23afc75f01b221343a44f2f877a0a7a796c169024e06fa795c25511d11e5e3d687969e5304fc007821c9e4f11dc30d483990721802792c1491e153c8e12e817b01751cb6413872c9e43139c40bcef30fb91d2e40b884f0fb901de427874a80eb01dc00080749e3f1cdc77b81b28f9321243e4474d90821d3278ec7631e37030409f4f198ebe3c5e42687ba8fd721243f5433f85960cfa78ac75f109a1daa777c6bb1ddd3c4e02b803d01013c463f287738f5a1dca787c4510b0b161c2c2861a9e1b064c76140bb811602ea785c3bd03613c263c3876502793c1e020843908293b0e2988ec29e0b181430886aa9e071aec2ea46738ce60cfa194c32907dd3c0628c84e883bf0b440ef4eff9c56205277ec12300fd3bee02b8e368e771eb439d4ef9820e01c277bc8270edd3bd63c0884d0f1d3bce42787f092330cdc48c4ef19c4a13a2777c52d0a213bb619b821a9dcf02247734eeb82be13a2774c08b1dcf015c05b4ee580520242771c7950fc53b862428e789dbf110421f8edd8ca219342854edb85f2185c2b44ed9811e1cc4399884d109e1d7c394813b001201ca76ac43f1da93b5e0a68e829cff053473f4ed5886637a2769c02900e53b460a980929d9f02fc0734ecd846a024a765c1471d46030473e4765904e1d92764c33702793b1e2fa85d49d8b129c2854ec38d761442760c04101051a5e34b869d0c353afe02e843508453af613f85d69d77197c2694eb983da0a0275bcea901213ad60938eb3892a039a758c6910492059c2cf8df301253abe40e87f687b30f641f583089d5b1114755c2cf059a0092754cdf30b3d3a9e0fa81d88f2b20043ca4ea58ff2139a73cc0351cf13a8e0188159011d3a860c6819106113a7e2928470903b200440e451388aa0292287c513088e143a364c64d0d913a760208439082d0cf6165833c9d37049c0e04e99839237c274bc0710e7b1cf4426872697cb05545f247d98fb210f274ac7bd0fb93a4e01a8e9181223a3e23583ad8e761eb43f2433d875a0cf2731c0910e6a01cc395c8410e55215e73188569d1b1cfc745c84f102d3a2617a82f10335216642c88569d0f062409d4e8583760fd2741c0c102753a0673b80908f7b213c3de4e7f8182023c73ec13b1cf737e43984e79811e101c73bc73b0f5a1f1242ac7fb109a1f6a3dbc7b70f72215273ac12b00fd1e6e424879a8cb3190c32c4e73876209fa3ccc155183d1c86390879905ad39c617f82d69cdf320c0c48db49cdb007400c8e6b826201fa726c64b1c9921161608623108939a6253850c908b190c18888449ccf192c1978e4c9c130ecc2e946618c960cbc33047e98c96198224ec6430c42127432b8e630fd107ee0fd82ed1c121dfa16bc2c105ad3996326866d0d89398e42c88429cc31ecc423c849108d397e6a08d49047a2ffa72ec6370d4d396e391884a85cb0b2417243a385960e8a18dc31b0c860b0431181d3108b195c16a82ff9ca221120d0c353199906760ce82ff034139660d78e578e663956427876c8eaf1d5c08a43a387460cf2409c835102520de3258635064a1982392c725106e1802142c2850ea5394e72887548f631ec4728c8510f311e76392879d05d9393e08882ed1c121d4a3abc75710921eca726c62f0cc120ce41a88329c972d0c0c48b608eb704c404147238e461d6a170c2c905c10b8e16482e29c9304ac0414e47845a08bc6074e459a8608d45fa4e4383aa07ea720c2350ae6167a142c8590fd10a0e14182fd05091d3e3e086ad904e1d3a16fc2c905bd1aa635686030d5138fe1658673068538f631b86ab0c22155a700c2cb0679157e31c86aa879b0e441e682ed1c121eba2acc64f03d6150c2b443f98ab218142af43f587f20bc41fa4a17887a025470087ce93ef27dc50b86d7143138ee0b48e398112010c04f43e987d20f5c1844de9894e108240cc8190f7f21043df43f185fa0fc2250c64909411e360228de884df09bc176878d10921e82105c089008a11540504205840a0bcc1054e37811602e271ac1ed0a7615a2719c03304720244718c29d1c5f1ccc42787909c5b022c05b80b9010201fc08083b1065a37b2715c84d0f011c6604887350e321efc2044e2989d2389e39b8e25904e1fd2711c3fb0a9a10223c4c3fb0a9a00ec204471d8e3a1e22710c57f08a1387e09180e49c3b00ec1fd840903ba386e3e1877b90021dea70cc4d70c351e0e42787829c2f098c0564df59bea1e0a6f8c0331be2024270ac57904c20862709c08100fe384619682029c1f214441c4e0d8bbe1672705c5730b39382642c879c9c0f09742ec82b69c0b042c0d74e038f02380642687309bff1cc46fec84d0e7937ee08e83089bf321343af4df78ec237d6427873e9be7207440087389be3076c6f7c7350ef321043bc449d88e612726f6c64f03d20c221a0c3af0cf20d026f5c465017937a622a84149bcf07a42b44de580ca109a6f1c30d06920f1a329c6430ca5) (ReplayFast.packedGroup 6 0x42060bf813aa0ff15e410c507d80be0184184507b88a63f6a83cc04720ef114c24a8412a0eb3c540d7507382fa3f1409d50719bea02ba837d067035e41b677b87429c9300fc724506b80ce0c22741c17d1d0541a606080d8a0cf060c055506582fa051c831c0ab1bfe023a830c26b015d417e0268070a08b4114047505d821601c282dc25f0159416601e809e86730ce419d8e0e819f072411181d9019e1c5a82bc57f1ec5415622b824f0145414e73b8f7ea0a308e4048504f83122042826c189015d412e0c984631dd1412623280b91d423ba27a9c4651ea5411e04890459cee1022821c5830b03160430d504181ca039c32082e0a07f18fc172503d81820534743503b845a3e162bc81c91f09077e242840303be03a281cc2270af23b9481bc73b0fb140d61138ee4a06715e43d050318af21f3a817c7cf0ff93ace229845081df011c75940e981de006c074502d8afa086a815c23903ea40a67728f411da5409e09981c6a04b058c2468e789d6b011c75a5023831202aa810c17b203f1194773501d882a104c22885530aaa11e426c861aa037123406c4fd380823f4a80cc43900fd405e41f807ca02b1a6c30d48398e721cc438e8dfd1071404e00580aca02300cc0e48095201f380c70a500d808204c47e9500b891a101a804c73f0e66024a803c24f041540160bd83b70389400e2ec85aaa00319fc2d54fff8e6202527fec7130e2219b43664ffb875e19e43664ff9881217647f34ff78a7615a2404c54f10121f5237bc6f70d4d3fd61358de89fe710fc22485ae9fe3025470182189fdf02dc02f83089fdb125420c4feb8afe17cc2d74fe98eca10f27f3c5470b5d3f96098807c9fc71f643b4813a9fc3160c2c08dfb8922124c30d412f825e37ea7efc73b011d3f76398808e83ab07542044fdb808212547d346398c721a9a7ecc42908453ed67da8fc89faf010c0764fd58a9a07242d08eff04313e3e01c8f8e88f711ec0654fd3886a3f4602e807e9f9f151c7e6c4330f193f2e35d850a9f9303040a8813a8fa3153406083fb0ae6072421e87d90fa21d943be87bf0276077406a840a81ff03ec07f80249f8f37f40554fc58eca1d0c0554fc38bb23f060f782ba9f7f02c46fa82189f7b07bc14e4fbb8c7a12627dcc6870bd2168a7dbc48d00721d8c6fc87bf0fde3dfc2c884ea9f6b3c647bf4fb3803e01fa7d8c1c904313ebe3d087ba9f5b10a42a384149f57104c7d4c63d0aad3e9e21c84129f4b01740124fa3889a202a7d0c4b108413e7e253841e9f3b097c7cd873f01593e6e3c1857304be1f3c00982188e3f15cc0e4871f0fb13e667b284089f2f10fc04f4f95826202127c9cf8d04313e463f784e69f1f167440c8f7e9f1b1e2c3ec4f8b88aa011404f4f89809a385a7c3c15501253e1613582189f07058c01880949f03011c20c4f7f891a102a7bec6310a76155a7bdc6bb0e1d047608e883e9ef320a42e14f7780823dd602e843501013dbe6fc8f6f02753dce3cf885c9ee337e409f8f6f80221e827acc3d51eb13db6014808e9ea709e471b4f39809a02aa786c2411dc93b0e22e84209cfb09e4716c465017537a602680ac9bc7117c05d48518ae6097c10d484f83123a1c426c009015521262b682630b89210600580b0907f07f40ff8308907b117c03180b6907701343988dfd015920e6056800b043120d60148f529043015c7164719806a1c62408c0311cf9203e2328f3890171184761480788ca3c3232ac45b1bd1158e3238562880f0fec203440b87f6102a202c3fb080910261fd84088c87190c32a46578c86195a24fc649093d1ad632286b48d67191435942d585820b5216cc2c105b11ee61c78de28ce70b2c339475d8f721d723ebc8490fad1e7e424879e8f5b2124407471f8f5a1c7a3d5c7ad0f551e2e3d6878a8efb1eb43be47698f5a1da23a8c7ad0ea11d1e3d687468f9f213c3e74777909e1dda3f6c8070fd91f3640387cc901320d440847cb906a1f2a400c85110711f4e40087d28f5320043d4471790821c5a23ac84d08e91e8642687a08e2b213438a47fb909a20823f3c84d0ff5180641f86008faf20ec30047d5907a180229cc80b0a711f4e404853888eb1f9c23a443d8faa10f23e8c7d308791f3e3e8843c8f471f5c21e47a18f9e10f2176c7a305d91e7e3d082ec8e371e7c17640158e36005238fc71f00291c5e38b80148e2b1c5400a4f6b80821052289c0890a2538d63278e34816b022c05a4deb811637aa05ec08b01791b1632686c4868b0b2c1a2434385960d0a366c64d0d991b1e32686c68147022405140a58112029204ec08901391b2e32686ca81970b3c0654de78c9e379a2b4c64f0ad1073e16681ce816f022c05b40a18112028204fc089013d02e623280b89db7183c76d48278b8a13e441287ff904e1ffa73ec14d018239f404a4f6980ba048c01f8f67886e01fa7b2c7bd0e513d8e22e84509ec3116c7344f5f84e20c22414c80110513d7635885c49eb704c40e34f5182463d427acc3e71ea93d5e394873f00e202ac083817b037d3d5602c805b06113d467a880e69ea73b4c038831903f53d4600f807c9e9f20642ce472f8f5a1cba043c7dd0e66023a042c085002e021a7a6c69109d13d2e29687109c1f0bb43008e0f0f3d02e6045806104f602e27a4c00b00dd3d1e09a807c9cab086c3d2c71d0ecd)) (q (ReplayFast.packedGroup 6 0x2ac004916982aa04ea0c3d169030e32dc24691b319f6100428b91c117fe115c6b583f9238e05946a491b909ca472423787dd0f7a47128e4c5eb0b2a16646a0824b11e546e601c83fb2371471e0c38cb7091a145c8e08bff236633ec27387f30f7e4716805842908562e0402e8131238700f403f51c182c645b48dfce2709cd46f63ee87bd201546ee2158b80a36746cc8b451b98fde1fcc71287a10f7e1f847bf858b08dd46ce0c391b3196d46de28f91b582fe42ac3984187830e10ac5c0812b007e10a47e851a7888214b48d35169a2d2358a8d9c525029610fc55f848d2176139c214842b0fde1fe45c087e70e7601748d1842108462ffc24d803d09ee20840c18c66a2d3061c0fdc42b03f5061e0c39168a36301340fd4f5b87da3d6a8d7c4af084146b611a8090a35707b48d4c3b10501469e2538fcaa13b051484e51a5828e090404951718e6637f48b8808ea34700d489551a180fe02040f28e10a33f01fc04081e52121467671284eca33700f430f51998d6213e28cbc24b0145465612e8e549d533aa404a519387c20ae28c8cd53231f010421a90c0a31b15e47ae518b9e3603741aa84eaa3131a4427551878fea13aa3d5c7ab0ff1461629983e5038d460e3b487f8a30304941f381c6a2ff101c8bec7f509cd3d56091803f07aa0f841f390411eaa031c80b517b88ae38e28bcc3ad08dd45de014804d1bd202ac7698071073a03c414681e1106945d63ed846aa2e70b6c0725171800202aa8b7c573043945a68b48d5308a611546b58d5d17fe11ac3ee87db0e663bcc0aa808f012613a400385930f4145b60188163011d45a68b487dd08d635728b5c59109d145a61fd87330f9e45945ff84570ae635aa0c3c3fb0882145c29285231ac633ec6b7818708da1f743ed87330ec21ef46fe916b101635b48b287a117fe15b48b4516b82f6064c63380ab0002002420384df0275061e2928cfb0a2e358c28a818703f742fc5c04187888210fc0c38c67032639a20c3c04d005e2b0455e916b0e521cfc0388073015a02ac18c81e1052606140c381faa2d70fec39987bd0f9e45942048bff0b1645a622b8d6a8adf00bc1fd87dd0fb61f7c3de87cf1bfa1cac203856f0ae202ac03880730916121c4008185030e0c640f0871aa2cf3a54203516582aa458e01a808e9d07042c0a280c101b21d246fc8e829f2f00f47cb8efaa15342a45ff916322a60a9c13c88b70bba35b2854cbff2152458e11a88a6a153162412b461f88ae42a22dac61f0ca516b62d684430b6945862e5915f83da15a28aec1e5040519be337867108a1456e2ad855720ef011c2199076a2b30e7c359515784fa064405d515584c2086a38cc3fb08561c6232bc6230cad454e031845f1c6d198e33186b2a2a3017421084b700fd188631081111cb6190a8a7c39507910e4e1c983c8a263188436e9130a29b034c0884e6187261b9c18b86431cc20f228a5c46d223202b28a4c57f0b61451e0c490f70155451601982470121450e000808ea283145c234513f82ba021c885513d8a461784234513b8f4213ac89cc56b0cfe16c289bc7a1102a167a89ac193038944ce22685aea263190c73083c6a0bb00ac82e512fa25a0eb4885512d805244ae0ae808ea2534424235411f8266047c1844fcb88c23f2a7e3cfc70e4d449e0aa84e6a24b10f471284e48b0316d42d7866f0b01448e2318193016d44861f681c6a23f37fc7fa511d87da0af288dcfc70fb54446292817d222211aa88cc7470fc9445e2b99115a216444e3d087daa2231f6c6fe8f38a21f030438f510d82fa02aa885c52508d51df63be881ea2131cbc3f251078d76143a74cc22d1d3144161168d48a20707240ed5037a06e0242880c3ad01213f8e0608fe2a1ff064c73e50fd8ae640da3c7cdfd0f1d43ee0c180ae9c47002c863478180761e0471150f98afe175287bc7470fb118fe31f82e09ef33de43d150f588121f0c3e2877b0e5e076c879c00b00e543c67f4813ea10b097484250efa05e13da876c54721d719fc2d950e98a8e1e32873c12b1e7542f62b987d90ed21e2c85e4e1b9c36076a137c39704dd43967af90e3832e02da870c53b0c35437e3b08783217b42f409d50dd89b2135c85250db8ae608a42ce881d0f45436601d854d0815216e400885b0d65435e2b987a0a1ab12ac21050d39d161db2868c5730f9d150e24a8542a19f3b9c1d88efaa19b118c0cc8ee6a19713dc24d84209e1f117478750c984c602ba863c57304520862862c5730431430e21b90c0a17342e420350c188be01742118821084142fe02e84370ca942f60078218a177123480590b98fea421a85bc3110c8542d60bd813aa1671e0420450b1894e15a421350af81b2002403850ad818242027b2c04d007241747b2900b8072402a855c7e709ed42a612780a08e5b1cb40d750a78306146c83750a58aa6155430d50a39de6421a850d08720ce1d1c3fc509f90521d1284ec02b009a417439487611d05426e0be8f388a8710cc20940158eca00520f5c1eb0a86073a84cc54d1c19424e02b8f5f107e424a84bc1ef0a8e37c284ac2d103b1424e0948f3a9c1b15b47065091826a04841844f47907e3d1a847d0810a3637e47c84f5f816e3d7c71b508d8ea21fe2845c17f036142260cb819906113d7e1d88f5ea10f146c273508582f602f2841c2f1033d) (q (ReplayFast.packedGroup 6 0x18c2e34f9f88b63e7a93bc49b084d49d619b85791ee149ce40b84e8a3fb37a40f0804d015600a403880f1073a47f26e0cdc124e309e48a9526fa22611a20c0c053030202aa936c04d005211b43ee87db0fbe1ccc6fe872b1eda02ac038814302f6041c0e0402180421564211526b8dc61712934c5c310571e2c415526780ba108a932c8030e8e02aa931c22d2076380c7c15261820e14540e2525f809a11b48848072a4bb10fc050525b82fa04f292cc05703fe07f475080b4a4af098c7188092a4ab1a2c1b75253897a021221dc0110876492c19b92518ece493e38e821ca49b05b4125809ca4970cdc0ab813ea49305f40d8876d0ed61d846fe80a9001204ea923c32105bd48062bc9200904f02dc71b817b04ba209a922c463016d490e8bc916c8b8f117c3f187db10521f9c27c84f502f6126c05e842704ba15842e341b7836e20f2920c51708dd44ce2209132a47f010420b523d8d2215b4754523ba0163a5489e523988ca018c2b28422a46f17742375235844e0242919c56d0aee2022918c57304660cdc21e87a30eca1c7409f800f22dd48be22b8251014548b61de82a0a457052c09d5229807a11547d3522782be146c7a64f239bf238ac09e8f23042d489611485eb0ae611bc911c74b0b394886017842b080d487e02b8efb219e467a90ec035080d432e3f38dfd0a36419c0c1804b2195486e75081c4a433090404852178c0a126290ace350821484e0ae8fdf89d23f7c3fc5211832620f2907c4330ca946ae41e8e37094e46ac213520d9cf6023a905c0630ca948261ed82b4a29b1a7c2d64501907a140449442e9a37e024a137c26f0439045e187914c821f045c174810ea40f00a4894506b80ca41aa902c4550825480e4278730a4031ac42e051ff8856013439887351bfa1cac05680ab00e6479c078839d03c247f618c8e4ea3f7054c42751f9808a1062894c04d225201c28fbc0510f393a3e747808ea3eb17b423851f3809a3ce439e91e6a3e3018c22f8420a3df10ac5d951ed885611aa8f5c5e508d90d2e1a589029f8f010420c4d4383123ce260bc24301292fde1da86ca97eb319c641854d192d26e6478846711d926d60268fc700e526ce06080311a8604fa4d8cc1717ed26be11a8bf4935b26b44dc89b1069226d24d6c9ad13660d544d749ad869e0d844d64341868217528f4c02f1f32479e215802f00e1479601a80909d2f013474b80aca3c728f42158af8a3c3299c0268a309faf0b241678fd6982f090460b51df8fb611b2427cdf91bfa213a8eec7330fba11b28edc5f12291476673b8094a3af07d45b15045806a41128eac0fd0049352e2b284269a871d9439b8094980b193c32685d697eb2fd46024c17980235e41218d42980308f411c8d4a97ef2fdc60b82371801474607d8024a39f2ffc2a68c38a39701340544291852207841e651c78aca37928e2ce9508d92fde120823b047e2fda8d9c44d088217c42d550b78c4642da854cc83183e36d48278cd49d0300d47408406a01311342238f558c9e19342e84ed5805a3a1e026807297eb09145fa4e698182053c2c7d04d0a2337dc74344fb8036005c082441b883613520c3cd5d1cd233ec29284fb030e1f742374187830e354c8e591c689f7061c6a98d5d1cd233ec29291cb09f6358c2c784531ad611545ff8443088210fc2ec85e70bba17ac6b78d6d1a821aec28885d502f6097413c8c67046a40240574e69830e354c6ae90a90a2e358c7348c6700c63b52734c1871aa611545ff8f55196e45b46ae90a90a2e358c398858f088210fc8d98e68a153061c6a9845517fe3d5465b916d0e661f746ae846f030e354c22a8bff1eaa32dc8b687311bf2114c6b587371c4a472c2748ed702f603043438d6f1aba11042ee85eb1ada35044058e7d1ac63a1c6334f55a396163c0c38d5308a635ac85491cf1a9205ac7aa87371c4a474427486872389474e2b687a0a3a3473c6a4816b2152163c6ae8523238b35bc09391c4a39f42a40c38d53239611545ff84531ad6357422082490d22024c39b8e2509d2148c28b8d6f1ac6202c6b68eb18ada177475850a9830e354c8e5845517fe114c6b58d5d088205ec854816b1a92092434880930e621cdc6fe8df91ede389409d856d09d200246b685230a2e02ac6b78d63100e319a854d0a91eab472c2c781871aa6114c6b5845517fe2b0c55f808f012600a41208b811a82048c7aa81c6a15305ec0c38d532396114c6b58d5d08aa1cc46fe8df90276002405590a918cd47362f5846ea397061c6a98455239305545ff458f830e354c22a8bff02aa163a763c4710b3a10a42a384169bd71aec763458f830e354c2298d6b08aa2ffc2c78deb0fb9163e2c791c90a5a35ba8e4c515030e354c2298d6b1aba179c23751c788a635ac22a8bff1bd71ccc766458f9ac6061c6a9845517fe05540c38d531aba14542298d6b08aa2ffc2c784e909f61a1c67d85331add13ee0c38d531aba11545ff84531ad6163c27491c90e621ccc3ee846f0b1a1e8400685eb1a8217746b685d91bfa471c3ff8443087e442c214906718ce09e403185d51bd61084357817b093613ea8e4c08f0126001c2cc8593222611ba8e3c7370fc2024c2cc846e8b1f1fbc3fc8e250e761f84047809308de001c2c787a0830f061c6ae51c587ca07028dcc84d027546ce6fc8dfd02f6) (ReplayFast.packedGroup 6 0x20f48d49152a6e709842e1536b88be4daa9b8d23726df474c3ed52238a9a07d446d482180c6108c210882117da303461c91cf217e08bc911536b8852018c8a9883d07621084080936aa6db018c211842110422ffa911c5eb0ae630c4911931ea6d74cac0cf536982be146c91387f11e154d9e8dd8d5ca6cb149c1e081b0a6c709d405d83a705714d862838426a6bf00d40aa935921c7389c04a405f80be438a9aec11d1ab54d6e1168ab8a6b30554274535784622e629aac441089a16c29a9c0611ebd4d4613a80baa69f018c41e818d1ebd4d36327865100c6109a651c16702c6328a8bec48d22fa402a9a5c437268d4d2604a8e77080d4bce01a8153066e4bcc04a534782624d029a2c22d046235329a1c275032202d29a0cded01093c668058f191f912ec628b852317614cfe2468cb69e77048c79d52dba5b6402a99ec035220344042364b778a462dda08dcb750bc22dda082c05f032e12a4063811b020934be28b85231a5d47460b18ca8a12737b48a9827504e220f422f8057011600fc9838f3b1d5604a484993092183193c2134deda2a609d441e845f20de015c0ff90c100f2108c2108edb020237b2860c1ff22a609d4138883d08be41bc02b808b1d56430498484270c9e15648e8507f839241fa99dc65517554ce60ae9086a60710fc981533784622e5a97ad2f5257d4cd61168cfaa66740cc6e5533196be42b45d1532f845a3572996c22d19654cae214920aa65304ac79d81ff21cb118c02b90e4a64f05fc09e532585920b2c1c65323890a0ba2990c7e709e94c7e28f846ea63b05ec2928f24a17742ec203531b806a48d298cc441089a16ca98bc4290ca94c561d69234a62745e4047531188c6064c05d530f88c602f2986c345070d4c2e30186110ab53fbe7508feea61319440808308856f0adc15c8327040d474602b808b107e01e48e8530782323cea93ac6b112913a562048e95259148f61d692809c3700ec70d513182ae49d2189c24924790a461898290862f0c5c8985073829641ca410c03d10413ed601c8fb49fab08bc7ea4f9b84523e6a3abc1a50ead41c613590708f4b08943d2479f82aa1e7a8f4c42b23d126ce0a689b28c430c743104e618c3a39828a8c43722a1423e0a5908ea023089c80850b188b642c2424c5df10910b0601682c085ab0c4416a525b8296496a21dc01308753a0e0158e8298030904600502587f640923e9c3ff0fa514e61ff853888eb0ff423a4851845221427bfc0391efd4b9622b92e48d6b0e6c35a4d4b88ba352a8e3c45d238d195e1888656a2af11948ab4543808e150a95ac1511e353d3e7a7840886eb0dd495a5205808a48128fcc45523f14c163188660a60711242d853019046171297fc2c3058a4bf62bc821ca5f741346fb8140a5f30f8415e52f79eb2071a97ace9508114bce39c8579249d0a1e1d28286a5e309ac05652ef8e621f9c27c45bd8b7a13e22dfc5170b7616fc920885509f14bb61168f92a5d714648cc4e7b82aa459473d82c7058604fa704ce090ba1379e29d8de69c9310dc7245053806a414c8b652e98a4611ba753c3fb1cf1144e022851285830b141608ea6a5cf46f488550998476426285dce9508d104760ad90ba80b3016403f811d0101016602d8059025e20fc04252e584a20282971c16f20b14b8628d91c0a5bf1fe439d916c9dfb00fc77e52dd84c638ca96dce771f051d6e02e875aa5b3424404152d78bd64b5612092d3a5020eb49494e6b80ae39aa7b3c05d1ecd4b4612a820a9c471f6c6fe87dd0f06097c711905aa59f1de43c243c9a3ee1ebc1e452cd84ba37a2965cf4100e93d5e0268f56a593145c23550af809a419a856c14521593a96274856b21d51d46292842b005e1234085815b1d4a1cbc3a890aea0d3051483441db8016076a963c063241d4b162ee846c9fdb011c7f64fa780823e9a961c7bb0f8a1efc6fe872f0fbe02b4039829308d9386e70d8408a58307d4026802d0e4e01ca95fc51f08d549960c1851b24c94af625384cc8e4f1c9c95dcdfd20b541be02b8f5285ff060c83742d585aa0bfc85b52b988ae0292878c3370af243c2315c55b08a6155a16bc62b05ad3d0e0ab8f42a56f01a4103475781e20c543ab83928f6f1edc34942d58c460b5295ac31f05c318ec17052b3845e2fba958c8590cc54abe19b8b3287670ecc36552ad903a39021b9c3731c7d443e01b910ea557052c92452a99c5637e410b800f027d41c68388f84a54f446482652a58fc611ba6f7cdef03b94a8e34b870c8f3f45a473d80928d6b19a435a405380a601543cf52a19bfa37a294fc3250c6a0b8294ec1c903b14a6e12e82baa23f447c7b652998bee1a7c2d843ab8756380294bc00d0159467e1d8919e9ceb00fc73a5265a4ca13da94ac74710051e9619b924b0f4a4552949c15d01254a4614e8313053d3b4611e8ed0a51f072470a505180664142946c52324854a2e06180f1027547de02791f6a513018c01252878956159c18452859f12098c94251dfa0b637f48ef52858f1e0a72941c25f05394a06292846ea4ff0cdc925800f1e4538160ad8e04a4ab0efc92a51558af2455293ec45f00c620f4210927b82f649e624d84f68e430c8c16f471b805a07d423887dd0fc61f7c3bb87950e560a84916807300ea0f0c1dc800b009e014408581d903b61c6c31587208b8f)))) (q (q (ReplayFast.packedGroup 6 0x450485d93b70fb61f9c0318465016e05ec9fe84f70936119405b817b09f238dc05c915703464d3493e8427023e172c49c88a10372131c0798921128a1b74310440587f615cc86887a1224a1f743dd84690b2a10125add0d128012b5e11485730bd60fec86887a11f261f7440a87bb000a11a4a0a93e495a7065c160936d15a6364c56b8b930bba0fec8e987bb0fb6402c234914116b614545c6812702d2064c0df4ad7832e0b049b68d9315a6412c56b4b9187f2250256bd39f07f650246c64ad397222e3c05c8057026200f480f807d02f60634569851727521f743fe846909f217649ce86af15b62b7c29983d90e220cbc8244ad3a03e05ec8258ad715a63c64a034b9197222b9c5718057026200f480f90491cd601f40bd832706423c649f68cc6a82b137420354138ca2193428754118172455c23282c9063e3fba9e2d4111c6d4db69b693c50bd60feca0485eb17564c44a08c25d1dfe2e02a07c23f0d22168a9e2d04b0bd60feca048573278a358aa06c5eb28170feca04c8212281501e02b8131007a01f4735904b20920c9c19093ed19c55016130857903923e4aa00c7dd25914db69b68bb307f650049cd8ddd2282500e81887dca803015c098803d00fa39ac80f817b27fa2c8c78c904919d60c8419393eca7fb3ab478c8e3b15154fb60b493eca777148c345833713cd4db65d9904b1ba50b069dd8c39181a10ac2f593fd08520b0284cc7cf10450b0622f83fb1676295c61d936d21320b0440a53ff80c6195461853fd8852119459d8a5722a64db412e8efea7f743443fe53f580c64fd29ddd3bb18194fe67d7878888e3148c23853f183264fc29ddd3bb18714fde348815709d14fd625381930a5e143c21385cf01794fce1fd90d6a46715d491953f18d76129c28753ef82d60f7416d93ed838e12f407453a587f2473c479536b8c96134a160d1d31875065e9b5819705824e946c34819881220642d053eb818e009278ac3bf1a4d1c6e0a4871b1e2a4eb29d2cba5274a37229eace151dea4f629e0c3fb0f414e966ae90f3805e1e242a6823b03ea1f1470d872f21e51d3e805874f20350ea61d486ca8583065c9b582c127a94e162ee856d0a9a4e9288bc5dd27090b061608d07222e4f029f4c15724fd445e1fd9116a33b402c246815b233a1f0233dc67b06854f7e0bf84f8a7830b046c9531d8ace109a79bc1490e370cdc99342c18e360b048e28cfa9d3f402c654471b9a620b069e093df058217ac74f93df27560b0616092bf1ba60b046b581f50e361f043e28ef70e5e01d4083810b00c6117c2538205084e3a7c2f6939b1bbe33ac98e8b1f272e159c0828da506120f7c16d865f06611c6e8f584012442121422f8063094e2c7c6ee8f17084e3a7c9cb81050ace17b41848f371bbd0b0601787dd0fc61f7c3f287770f7a1e543958773244235ac0fa807500e6041c085800b00120b0438d8ceb0ec21ddc2428dd30446076416880e90286420238dc1f524421214017822303b20b442f68ceb2736377c074931d02de3692160c77703ea088c16082a1035a2c8438d42d583ea0b529f3c1f51ad53cde2968f36a7cb15cc114859e8947128c7e5531d8d7614b498e53e38d1627e298ec4a7263a143a9f0c51716dd4f7e5d991c517014f7603184a7084d4f6e3488b969dd71a4477553d984c2089414f40d181a21c529eacc0d18724dac5ff91c58bd647129e8d36f23d54f3e1fd87ce904315cc8894197832e208458353c196464eee2f59307a75611b20cbc8211b0e20849b593cf032e4f42867cd610f1200ec9ec4197832e433c12e9306a19f015c77d80b5087e05ec86793d4a60f4f6c971c5df1b95433e01e92e2832f34840cb8465219e4eec9e09306a7af4e443e150cf99b604746e1419788ca433c05c901f007a4f5c0cb805716060c24094807d03de08a46ae81c9278d4f6e77f8d5c8f031e049d353d9a7261f0a9ebd01f02f64f5678c8cdaa7a70014203502fa05e4e029e8c82118514f3e4108dc8a79b05ec78c53cb903a168a9e4ce2b218d4f1e2a68e1a9fab15cc7ea53a38a9a4e8a971c0a125c609529e2c03b0a9a08ec7a753c38a9a35029e0cefb2776079417a8202a77f05ec78c8cc4a77b000c91553bba19e067c77353b9830e02829dbc039091a42ea7a5c6bb1e954ed60b7809ca7672c7c8484119807e046406380e6a7631abc38553af81ee0c22797c23f1e5d4eb60bf8f24a7571f749d4c3fb21a1208602b808b104200f475590c2a74f15cc1178fb0a74b08bc7a751c5a38a1e229d1c56d1e9d208652b843708be20845ff53a182ae48c29cfc5dd1b294e762f38d96a73717946ee53998a3e11a29b9c57926e54e5e0cc827d84fa378a9a6c45f26994e565be803b272715349c8c23b103a15cc9c68e0aa037052c017810b0182406a9c7c23f1e79382e1148e0aa71b1c743bd910305263ec29c3c2610b8944de2b685df226d436e9c390daa717052c2734eff847615cc77f5387847615cc0e487a1270d4e261e2852103614e1e3ba8f930526440a7c8c51b02b612347c85385a6de4a029bad2811ede1f6a77fceff26e94dde130822926ed3bfe77f8fb0a707042c856814501821d7a9c0c17f09ed4dfe7f490aca6fb0524918537982b64de29bdc15b087a38949bcc48d210d43be28d90eea6ef41fc77f9098a6eb153411d859ca353) (ReplayFast.packedGroup 6 0x191a798c14702fe4e22323c6871e61191632286470b811f4e2468b66839b07343e952798bba440293bc1f525964142911c147035d483628d84e8a3df0f9438751dd866e4aa20cbc25d274d02ce0cb80b31b0d4556299870ea28312348c45137a3a61cc2754c6871d510de61bc81c081a3034403851259022336a883c73921b720a49b950cf828e48343e85095859203aa25cc52d220d02ce25c80b3032e00d490c8739272635727bcc5770f4138c684a80ea8fa3051c84044fb895213ea25ccdc9032f065c21584b9171e12e40cb842907f6015c3e8845f084615848a9825d1b264e7c6ca856d1ef12b3e2dc84f48fa3015c25c8197085202cc01a84651b2608d45678efd1dd233146a0817b0fa12b3e11a90bf1b1a119402b8421093600d4683851f236a024225cc197085612e42f58bb3097217ac0cb8467085202cc85f8dd31ad6414439887198fce49f225cc0b3032e10ac214803508020fec38c8acf1c62486439887330fba12e48e98bb48973117c2148063084212ac32a8423269a2eac2b391e308de145428e8bb707b2454c2e785cb09721c42718c42923de2b3e01a8131010a07bc8a9825d1c6635ac1208e3124311c6605980350e32486451dd3f30e611c660cb842b016600d45d9822701221ccc3ee90bf1ba64c7c69841978166065c51d8d93159e2e3c11a803501221cc438c858b278140be8128cc689731294255845f00c612e432f865b084616142b3880f06112b3e51d93071b2528ee0598a3b0bd600d45674a3b816628ec81785ed2736377c6b590cf20a2436c6e9502fa05e02ca879c09121b71ccca0050cf8a664fc2817c22726793bc618f8308832f02cc0cb8ef1046a00d49e190469de3364c0cbc0b3006a3bc405981972096089c74985171ba5065e0598197006a42fc867845f086e015c210849b217e0fec6838d8d0ae6147c81750cf9a12363c0a38087257d065e05980351de242fc0cb80b29de317ac567d1dd243128ee0598d31044e28e62928e92832f34c46e982270a3e3a4a059c197016610a4160c06308be108c0dcd15303da46a20cbc1b91b0e20f40cb82c1037202cc2148ad31b9202e48ab8465080205ec567816d14724d9c10283f9244528e65be8a3b14724e5401d854d1fde047c3e1840b1f6a12145af8b1985b603a2567cdc91b420fec0ab8ace816702cc41e4acfa4623682059c17b16320b040dc80b3007a010c78c90db16bd02ce0cb8b19058206e41fd80b3159e34f41cd8d8a959f05ec78c8acf02d2027411083fb219e15b43d08261226e1eec85e8f9309c64f4a567ccb326ee337a2ebc33722a902ce0bd8b19032e0b040dc846501723c64059802f0bae097477890db1c7605a4221809d04aa43cc7aa8acf1576176477f50f3832205ec750811f05b60f7407280e9038e02fc2428515080e1eec3e08df91c4a050427283330cfe0e2286dccc121e632ca778c2cf2249175e059802f02f63c6405c8465032238dc00f91250bae3a8408f90db02d2039c072848528220b6c7788406a1b700bc1fd8cc11966153486d45d78c9e193454185d7088638ea892c2c9150242d6093904982d20392059c17b1e3202e482480b3174a04c4735807d16062c1c7508321064e4fb466d5049817211940c88efb1c6e28e451d8b5f003e3fbc08f816901ce0394242941105b62df486c8ef1838e36843e0851502ae1a447784b1983723722160cc290373065c16081b9085210ac58c9049007a2e3a824ce6b171d407e2b08f789df3376c8c18fc896332c64214806308be20f48a9842303223ae26bcc56d0b852c662158b190bd611942148d79002e00f49e24d799cd648445d5851707f635e26cdceaf0b4535e69fd927c963310a45d98ad3807a39aa0dcc197058206e4569485b8bba4e8a1cdc56d27f106e658c885b03720e6c1fd939f28112c6e0b4809c87372c6442d81b9005e2c6c2ee921107352c6e9088d909633216ca06885b03720fec90893d11ba9216e42d8d9295cf145c571d00b0fea376a56bd0b51079216e0dc885b273611b43ed87e70a2e018c22f883d22a646a40bd81ed24ee13da42dc1b9005e0fec42d939b032614bc891931100960184140846d074a1f7c0e2872b1df1216e6ec8549a80647aa1cdcd3f0a9a08bc2b98f4e837306e456b806308ca16dc0179123016e38dc0bd825d1b1a0e6ca05440582d2071a1cdc5e70a2e0fec2b9840521a21e8c3d0848b090e1ff438e87bb09f2102432285490b2e3e4c10d82c5073619a442d4ad78372018c2328e3704ba2b5a0dcc4650372005c0219123016e38dc0bd825d15c63c646634ae388022b8c2f68b1925921f743de8f1724412b8e5718dd30a2e4edc1118cb895c711b43f1879527ce0a720dcc0b922ae11940dc8ae715c6047c7f78b1b1b1e145c6cd87bb0f8237e43f38e251bb6331c0b4809d044249f49f793e91af1376e246815109cd366e05c846515c6455c5738fef2442402c2428cc702d203a404e82db04a92c6e05c846515c6455c5738fef023e064c29781c507d60f746cd86a91af238049dd41b98172455c23283fb037217642f692111632145c96487dd0fb6018c3de87e7016e48840bd848527fa377c29987cf0ad63d54750811f0cbe49e42674b198172455c2328b1b1632376c08f8fef0a660fac0e281c702f605a478c8ce4837300bc9088dd30a2e)) (q (ReplayFast.packedGroup 6 0x4cd4154827504e200d49978905113a246c0d481ad1d1d50de152915304ea09c40428905845a23b65618abf21210cfe2fb942885bf41fc65642a5a2a609d4138860b00ae39d4a1b9439006a021409a88ed0122234c152824d0e6a246c19f82df0f7e243c48284090692075c6a45437a2a609d4138860b147650dca1cc2a311d950de04293b396464eca9aec22d26b9182e214805720de454c13882750c1550d604a8e039c0641fa999d3330e61182e9a6845f2682108c76d9090867f0b2c19f860b212150ce8bc8090a86305dc0de53f182ba2a4a0a6c153029a2d72426c17d109a48aa767c16702ba3442038c4851d9d016602c943128664b6c73d8a3b0516336c01a80910e661f7403892c9208e4fc2a19c059204a08b465b543180b250c2930d00b0f823894356848d1e3203046ed817b24c20362a18d025189150b685f8dd6a837147469453b79b4e17846d45047a17e338a727ca3b204a33aa06bc1d711cd01ae0ec800900d6035a718c2b5041f0bcc7184059841e01648238e4ea2ef05544275047806a3da40488731208e34849ca8dcb217e10dc22e90cb1b85411e01a80910e661f7488592c91ea342fc6944e4f841e00d48238059285a083c066803507f6024439887330fba45dc7a88ba51d26148c9648bb717561e848a6845b0ad62e5c727933d0d76506a7a8c0cd041e016401a80910e6237f473d8a3b05163d441458a3b019a39ec038803501221cd439587311bfa3d045828e87034620ca8bbc03501221cd439587311bfa39ec2ec9101174a2c147a08e87213620ca7a8c0712136348274dc17d1d91393e9ca8bb49c630bc41444071806a505c0384833863201346f480ab03c2393a175c04d1bd202ac0f0839d0f3901c601a80910e6a1cac3988dfd1d2644041fd8f411d0e509c6f4831905d604443ac88330a4617bc2dd87a080b3083c038803f006a322c51c8c570246016463d8167012a1ce439887350e661dec6fc87bf0fba101c2428e9b1ea207bc633924b039202fc7184f5194e629bc01a807d1eb24edc15d4059a85a09340388a7314de00fc091816b07c23d444ba81bd22ee0ae41d8883f00b212f408c517780e2048c4ba8515285a322c1fd91770be61f6c8198c9894e300fc08c80ed059e0c224a7c1c925e5160612685ad0d421602038c20f006a322c04887330fba01c48858c5680e350b46458b51041e00d404887330fba3a6c39a87bf0812151c3988df91d0229c473d8127259232442978155129e01c463d494f83461214066824d02d645340748837129d4a2e0ae816718a5438e01a816721c64af24bac16b07c2071a4a7c973129e25d4291928b0c414af63458f009c1f14bc95e407182aa3a04243803501221cd43df84090c521cac3988df90e721c7499e924b066e003c00480c3027a08740388e63073a15f429b831903c2383a8a6c24d229950b6a168f67807e04ac7b353958af24e52a16c20f019a28ec58e8b21192e2ecc6e494279dca00d4a0b91fe9c9f03c41ce8e4ea4a709747d8420f8462083ca139253006a508ca168143011e1cc4427942fa17e370aa16c03f07f605748d18e790e6212146fc812b01ce02fca15c17d24554bde1168abaa4a750ac1074f51824600fc03e92f7024600fc9298f50a8573da499a536d845a33f28bbc5d908d1441605f9168841f083ca11932e841f44141108035284e45dc20490450f761f143df8dfd0e5e1f7c1078d211c0e2dc2107c7c50e5e1eec6fe8143044200d41f0820f26da2e92107c16b07c2083a8bbd42b22ee08b45c051778a8e08b41108e7b07f62b040c391771fd640c46b6542b947608b46b55427845a319a74dc5d908d9381e0268e8708da02b40f78e06866713a4199867f0715083e3dd83fb1d36083c3d04e9b8f7e1f7c23585150f7637f4057817b1d3546660c49198934b26844d286e1132547668ec84089c930174724427384e6509a84ac2cf21294e5601a9394a8530f8c15e542784ee0c22a12d0251965508e8859421875a468aa0fc7890f86507638e8196a83709742ea4ef185923bc2a0cc52d1f95505e04887330fba1cc46fe8f411e72069c23543f386560fcaa0ac3e3057150463578f330dba1b8c49d52cf8a9a4e9c9679102a81b136c2284fffa066059c7ff5099a1323d7289ad31104ea14bc0c9941322460184231811f1fde0f9c89a540b90521f8c96254098a9a2062a03c51d08d139de7c18e771efd50063548942a7974f2c39c53fd9fd240f29fcc05d08494fc696d8b62a7db3ebc8054a3f947e28f418453e78a462b8a9e9c16119b54db6026905f1da6041c0f781bd26da0aca94dc167172d3d3e2b9929b0bb23d3a2edc5db0ada1a1c2cf53d1829a311a9e2c52326b14dbe9b792c4a2ef1ca439f9176a7871454235529ba74e4a6c8814f419dca3d0482f50478a8e411a9e0c64b0c9a1c42136c04d0e621cd46fe872b015602b41368070a50f1174389870f0cbe1af48358421250e108a9ddd06b0ca928ee11a8035147602429dbc25d26794e8e2b685dd0b3d4e762b685dd0b394e561358839907202429c9c04b0ca9404e04887390e621c746fe90132189459e8b3846ca3b3059c8ec431382ce0c4a1b6c29106d94db60bd825d239520d60bd81c084db03c41ce826d10694d9e2a685a0a67b0cdc0a992a91ffd4a6e0f7929aa60f030487852cb82ba) (q (ReplayFast.packedGroup 6 0x1d29adc76b035d4d2e6fc934aa68f30a4031935b241e4d1a9adc147005215b404787311bf2370c9a5c7a1002242029a3ca3b1b594d0600391d28ebf1d7c7e445418a8215a2996c4f70fce1daa889c5dd0ada0fec215911308d94ca69d884f49ffb0fa47fe52338e6218a424392330f4149e60149278a5ef08d49495037845a40da976c42920f104860218120a59f3fa499352698a2e45fa88ac57922294976125820aa4b3092c0b95251890a48128bacdfb0825439e2929242a1cb17745d950cd846a49e285cd33517d9393e0bf8e4f215942ce399912ca1571a7c1f1932f067e1c4c138832f040d424e8988b96a0df14a42f0846ea083072411580c1066e1c5c3c2894e9e9f08ac7a74a17845a285a80bc27517493e5e2a382a29ee70b4c454872111293d7e9be8d489e9f0cdc4a745398296191a0e5c1cb0a71087e007821e9e8f3fa47e44efb8c760b921ddc3bb1ee539ae02084391cd509d69a682749d5b08b4a1a4e9f885249f26f6c547220509d613a808b00ae37b46f7c0411d5537b602f8af89acb44c43ed4c1782a6305a688c17f028e433c04780110e621ccc3f387a10fba13e42dc931e99fb08b40484cb9887239d260bc033182d327e2bc87a122e92f66116881095a715e40e492ec8a7f082c12581731f1509d68a9827104ea424429f4ac78ed2200a546cf6f0fdd2a2e2bc926920fd29ee60f82471aa5253e0e492fc91db09241238d468c1b053c1cdc337039215e411592511e350c1e118822d1a8d0b861708bd9006e2fe2170c033006232c2151c16105a637bc04a418d8e964e7202fd09300bd048612593b480fb08bc881407980ae10a473a405fa0de01e403e805f1ad901f630684291bda3c4a02fc07900be0484098803d00ae3f9403e934301163aac561901680fb07f40ff803d00ae4d0c17d830724b23fbc151925c80bf01e46ae8121007a01e41fd805705c215b42ee807d193e29e453d818d00be32d203ec03d00ae0e6c23190cd1df609c44a788ed00f9253e77d803d05464ee21cdccfb0ada0fec9bf8d6285c301e41708cb9024201e401e82e100ae33f45638ac50af20e6c6b2805f88c6017c8668e9e87370fec9bf418da2264e62090c60d00f30b8402b906f007601e4090904b073606344a7854d0f121f0c3bd871d0f0208bc12e8f4f1f2e06d405a494f9b9e33c45738dd8873710a4569418d87f60e6c0908079031a09c401e805726860b847f281ff0546028421f8ead16463fba0c6c0790242015c9a1803d00760b847cb80b5028606d47f2818d03fe07f49308819951a2a2c184412180f200f402b88191a2204844a74e9f9e8e4392090cd11024201e401e906f087e0284110824b19da15340e48e1d05a6369a688c12105c241bc6ee412180f200f402b8121103310a46f68080824304843058819129f507c77d48198ada153403c803d007610fc0508221049620643488da082430b846e4812104e201e401e827505c2015c6888ceb1d3e253c770c46300bd3a7e9d98b23163e405a4a7c145129d34461708d30824301e401e82e100ae3e5c71b8143087e118c050824b0241253e675803b129e04746e9494f9a56145c246917e824333ac1fd857902424dfc6e94121a60e344203cd06f00f230ec9a581208d9b00ec11792ce824337b44a78429010a04d4090807908be1b324a7c2e100f2253c2318efb04ba1e0461c494f80f2253c17080790c1630e242dc03b10b5182e01d938485c34d2c84990bf05c10e2e2928bec85c30b8403c919b18510b866f6845f1df609d4138825d233601e483782e1071610a4042934d14ae42421c5cc3b0c160e2a170c07923360cfc83782e09c9f1d843fe84f897e70fec819438b87161f8c4148c31231a30f2366c05714ae1b3254dc03b216641fa54ac15721e128e6292851717d5253e5f48bdb023a309a482c57927d91b3652d8f5e8c1b01e45ff460b8bc230f229fc43726810e2e234838b273214a461b438b97e6501c5f542e187f62f745f68c3b182a03040a290f080f34d2c03c42a9845a08c46a442a58ca2133a03cd09300f2182c72740e3845a2b1203cc0e3044201e48a9827504e20a94305840100ae41bc045860d007e04ac87381ff05560aa4170838b26b614fc05b817b26121b3497b93288d9b0574110803508024d1c366851b217214d424284cf2156399c2d642e1844202341fd82e102ea055477080e88c1b038c03c860b00ae0e2c996935d08c64f3405b438b80f2182ca1142df8e6644aa071c0790c1600d41fd906f147101ee0b888a680f34cd48a9827504e20974152860b0802015c837808b120a07fc03c807b05560a8c1548d21154a253c30682df0a7e02dc98486cd0a6a038c33f8d2f26bd038e2d6930b260a0d14267838b01c60e1a366c69f229a4c2c366870f098e1c2a4a7caa921c918360468057152a05d44a780c7208114fe7f993030c6e156c306853f27d60c22170c63f05c216b2482d15304ba182c83790e705bf0b7c4828784867f093419f4a9584ba50524a7c08b1d560c2454a8aaf129e2a6a16fce9f25b60b7aa0ac03519463a7c04a87390e6a1c743df900b05bd42ae2a393050812133c3dd849b21554d1e1168d5aa66750842364a3994724ccc048532f849a17dca0a508385ea420a74fd2db193d24163df8e9e913b08b455f42a5a68e182c8a982a5286e) (ReplayFast.packedGroup 6 0xbbc47e829304062342349c57f0d3e17641bb89b926061bf42ea4667868e0b2c1648389117622ac45488b30c4e199c38386931172214c42390b6953b240c0ae8aa494eb240c4778a7504212a4e78881b094eb024c82893f094cf240c4778aa52526299c91e8aa494cf23bc55281a514ce1f74399929314ad299e10885ed16562a9447781a514ae4a4c39c891f0d3e2a94292846b0422176414582f905ee09fc04588ef034a1dec52b92930e6e38940318eab004e299c57c91e3276a2a1c85f93791629299e17c828b05ee0a042bf827f01160bbc17d84531bde16ac55f8a3f149f151c0fa91028f1f1e3c14d491f84222a9457783bd123d28d6026905a945b089c1128a4e91df23bc481c1a514ad23be1138210913310aca134865807a02822aec03d25c9069652481a504220a2c481855d04a221945188a37148202cc2f58a2504be3bfa432c211034a240c2ae82510516219455a8ac5085602cc51a4865834a0844481855d04a2088417782f90516080457c81c903ea0a2c17c82f7085602cc9e3827f24b229d22aec90305de0be4108828b0402069430b86090c320b244328a31146e088c46488e703ae23cc2ae92e5008628a424c848d11dd219648182ef05f208441458201034a28b455a842b113221945628a3594ce47842f591de91334b940218898945b07d411188c892a310ac8e2490395de08440d2890305de0be4145820105960b244a883bd152607d44668349119d2546108891f85160bdc17783ef05963cd2481c28b05ee0bbc1f782f90402185c30482c9145a28c451a8237077a23ac9158903123e16a42ae489995262ad43a78a7890cb0bbc17c8211051608040d28089059a0bec16780b3153a2bfc55a8a37047607d40318025008604dc53f810b12a1069652491b9212a21940d2889894cb042c44b489985f60bbc09b8211152629e4518810b00c60a2c17c82f714ce09fc12f8898834b46e443282ef05f208441458201212a0bdc0d28a2d03ea018c13f925914c921960b78864834b3e2c17d82ef026e149410882f9051608048dc820b05ee0ddc0d28a3e95231d947e441a585ee0bec0fa88d111b2225c1e281a502162a4445f852d033d240e16582c9120624341aa8924a76329140fa8ac8a3730844552828b05ee0bbc1f791b915dd496612f88caa37308441de8abf04220a2c17c82f705de0bec8dc820111a207d451f51b9a12a0a2c17c82f700ae09fc8dc522b91a2075c48151b991fa097c53749d586c20d3c4ea4fd788721e32432c4951fad08469e68aa5042221928b8c525282929260448a4890cb21945375095811201147554a71892a4812432c865028e29c49d8808e81c7091c071505d8fba45c43ed4a7182fa21940a387311bf229a66fe91b8918311541058f8b1fb64962432ca5705ee0bec0cd817d163e21940a280c10a4a41cc915800d0eca37e43f0843d0fde23049404a49807a3e92432cb1f011205f416682cf10ca00f44338025009602ac462c73f1bfa1f6c779852502964a043e788c18b1a13a2432c8650c1e28a2432c17d008614940a58a690ed61fbc0d784e7020e121484a460f82fa3ce46fe87db0e7e3bcc0268525029641cc94084e9002216343e74211954a4f3456d82f705f641740cd860f149208440be814b10ca228c9da81708423183c524817d05ee0bec0cd82cb1442219c4628f39066e1d1c527824d118208443ec460f828e183c53893b18002000c8395325828e29c60478a6b8e6229a66fe8df91099183e0a3852514d2298c53884850c1e05d41268a6b27622892535c525028e0b2c164912d0e6e3bdc71293590cfe0e1c1db81b3020e42540238a6a94e30ba41168a668c1f0be417b82ef0c1e0b2416780ed14e2011c5128a6ba86a29aa534c0cd01823a8c0b887310e6e37e4712924b26b229a433f824d2649479e34f8386a0bb4f345528adb049e466c82e943928861d448f392b90086444453151e78a4a00bc0a1917f090a4444531804302de42545348107288a1f743ef87610e56492c00491e6a88b14948f65443944a5106885943f8fba1f6ca1dc7611bfa2132a1cd05d080250e282ed19b08ae022482e8a25146e0114755804b0a864e14514505da0ba10a41278a6f0a4a50ec0be8f390e7e1d0c3b08ef71c0a29fc02192b902de2bb4a1ec33724b550ee22b9205090a150c7418a86a873466c8f1505da33641745359111146d41768cd905d144a01140448eab009605f4a1bd4370155417602280891d56012c22b911122161f7c395905d0a86298aa1bcdfd0fb6442aa1ac42b00b15086215912ea83f28ec52b53cd95b649c49e654158d2224f2a03c2cb059228c451a93eb85a60cdc48053cd8c2e0be417b82fb107a067c03190b08cd705fc28f80291a22433c0a38011018a030c7b687310e6e1ccc6fc87e70f423bdc3ee9327270213e433581b1263e0e3c37086b310ba1fac24f53b985f20bdc17782fb147d3a3e0188e8e9f4b0b341678fa4a76b0b34167803f1f494ece02b8deea76300fc0959094a733094495c5385818241ca979c035046202549798731001e37e49254fff84623ffa9a0c5dd02ba4a043ee87db0e664d040474df3848e45146f9939ca02f4df480b534b828e4d2a9bfc51f1b694df62ee856d26ea05ec41e537582964dd29a3c00d23a5405e9a39016a6bb1cc48d1472d8e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x140c8e88bec8a07056c0ae8bdc89fb140c27e8450949f05a482c4a4d88be4d3a50fc155011d11fe2308eee81fb11fc07e80ca9373237446882951195260e1139292920b1da43c58f2891fb03b457948e58eb61f72429c6a3070d1d563aa8abe8eb71ccc8d6800721a11d5602f824700661d542ec85e70bba024439c87310e661c743ee8b2b164e15cc9d3825d01da4b2458a84610d7617540aa8f6f089a05ec40547558066017c12391008ea7018c22f84228e0f1d8409d466788aa38ea00ac1c9066e00dc060843b002a4ad215fc56126e506966fa907e80bf069402f8af8824747ac2f287dd22021e0c06bc0051c29017e0d28b1f02460afc57781a5163e048c06b823100be035c01a8059070b4cf419ac25d22a5017e15f8aef01ae10a407691e300be39b49da90bf046229bc4298a86857f035c01a80ed05960b241f0824d070e26e415f867f0286023c39b8e25278a2caa15fc2cb05920afa06bc6170c12156c06b42bf87c209341c240d781ae093c52b420188c23c0a06bc20114ae0fec076905508ae05a415f816d1fd610ac19a80d7120a29e206bc2c901ae0fec2bc822b27da29f206bc8c901ae23ca19aca8f15e21c1c564420181da080452b82bfa0aa466c0b4816d11f9080617c82ef256d048e58f81a502461d6c9dc820115b62afc0768127149a295c0fa80ed024e0334017842b03460afc1648667149e49dc7408e630e721cc4242800b0012013c3bd8df901d2386c0ec811702860c3c3a987551ca20b5c50f91f7066a04fa100d3b9005e10ac56d85e5164e2b6c55f81f505de0be410088e50092295c14c86671cc6013453748e595b603b417c82f711ca29bc13f8982949b0b24167804320911d6e09181a50eb62afc01d8a4d23c6295c3339100949f199c0484a4d81da28ce16482cf008642d2514c4571c751d6e09181a50eb628a2516c16d245d28a617c91a923c628b45198a29148a46f48f54a2d945a29dc4778ae8945b11b43ee87db0f7a37f47fa900b14c5263e21591eb22323e2248fc22727291d6e0918b1f0eb64ee42158a5701da239456d8a6f11df01348ef48e58112115c82b86130c32484426d475b8cce00d49dc842b2201048e091803f0eb629bc4168667150e42fc429489d94de1ce438e8abf20762c9a429d04f162920b65248a568eb7292452b866708be3ba40bd8811150d048e09182f905de080c53780ed00ae3f92091ca4901da0b24167875b024603940b58adb145a295c01a8aef04be4cf23adca4914ae0be417782030eb64094543475b81da10a43ad42eb84ea02ca166c2cb0592092c42941a5963e0694166891f11ca401c14593b9157e00b40268453057e295c44e8a1f0122072441d826b0e621cd4399825d11de37f439587dd15de02ac4c781f7149a3d04880846b01e20bac41685230bdd2936229842925da10547cb8a86931f3b4c7d68df091cb2afc9dc804d05f20bbc100898f11ca199c77287311bfa416c56d48e585f2029c17b827f149a097c472498f85f2029c1778abf04020bdc13f93b913062b6a4c6c0c12495260e02682cb0592088c12f81f520b6260c4c7898d0e8a09443ca8aef06920a6a48fc91f157d29067c1809314f2050c70f49b985960b2412691e6923f114c16681a501da26e452b8033123e22740e480910e721c7481d8b270afe17cc5278a4115dd293e1f0824d057a425c2d74a4185961c1c19b8a8710e24ed24dcc45325ca38ec5778707150d247e17c82ef040606947ba490383de3a6247ed40714510b360d28a6f05330b34167808b251106960d2829914dd23960fa88ca90a70f841c24299834a0a644298b1f0082239412e825f04d62b6c477c2f905de081c076824d07c20ad42f98b2691cb2394020802705f20bdc17782fb11de199c048883b147d23be02082f905de081c07685f3049a4be2472c041004e03b417c82ef05960b2410388ef049a0f841c28143011e1ce4398871d1bfa37a44728a3091df0bdc17c8289004e199c46588390af24ec4574429990a60a6455f406b801601aa14cc027045a011c58f8a8715de114c0e482a30a8e10cc14c841091cb289481d8a44834b069402093b8834b06940238a86834b2c7c0d28853808a295a40ccef505391c1e16582c927d5069644e81a48ccf089c1168ab0834b10cc0d2802701221ce43bd84530532104456d8a4f157d0a6600b84850422195458a42118a2e47020d2c0171ea6117c2198edb084503b617c82f705de0bec108828b0532199c04580b301da2aac57f8693148206947558047158a080440c813703ea29920d2c0630ccd03b6108828b0532199c059870701da1a4c55a40ed8422240c120828b0532199c05982c9059e06943ee873301263e0c7728091028628a451b8027092a03b20d2c2110bd611b40d282110516240c12085eb0532199c045842900c6454c22f84231d5609742b0802701221ce43ca8829053a35e49d885cb04ae23d2423c52526451c1e38391530ccd1c1e108890320a2507439c469381164eca333ca6f0422097c14c81a50422199c114822714b9199e0d2821105160a6417c82f704fe095c4724299954a0a6491e8a74853308442f68b2b042217945938a750e661f745528a9d0a4a442c108828b14ce0be41778667052a0a6410188ca8ccf247c533821111de10a414585890bda1a7c333869305f2) (ReplayFast.packedGroup 6 0x35ac2bf824f0be63fac05191490cde114431b887906e61a9a12ac1f31a8207e45ff82550bb2179c6b786bb08c216241cc808909de061c29683750e2218bc1d5852519f619bc355816d232d0eae0448187116619bc1b986aa86eb35bc1f683e307ae0dd437f8cfb0ce61494488893f120e24ec35a88570cad0e66296870f07da0f8c67d91711a9109560fc8bff03e6350423082551ade17d445b85730b1202240c383731a921a4411989470b3e23d471e866f103a025c4a08e630abe1f8c6a98931080611b21b9c18702da092c0b78cfb0416028465b85251aa600f48dd8ae284ab1a1c291927308dd07e60fc8d6b1aba095439987dd06e60df62f392e886e707cc0fc8d6b04aa1cc46fc8dfd0e721c7455e8ac1046a15cc7b88f6f0f420cdc0bd801310c621b46a4883d218a0ddc1be8c6704ca21d4437884d030a0c341e642559d9a35aa0fcc1f31a8215fc0c385f304aa16c41268d4908c20cdc0fc887106830eac1a041f983e635042bf81870be609542d8824d1a9216ac0fc8461066e061c04989b30e621cd465b8df90f7e49fc09e8c6702fa33ec579845084ab07cc6a085f30cfe09541268d4906e61a6c3178d6f1c7e0cdc09f89150dde245a1b9c25503e635041268d4906e607e42f9857f08c2061c19b866f0d4e1aec04985d50e620974954437386e60cdc43842558cfe07e40f98d410be615fc230818715862afc7f5886b114e23d431b84510cde21e43538d6f027e0dec37a88ea83f307cc6a085f3030e08848a4867f03f235bc09f85231ab907e634f82a883e711845618abf04aa202c5ff859102aa21840f988b103f215fc75990dd073245b424a8cb6873315fc0c387370e6638943ee84eb1c3640020fcc2550a0e33ec4058bff02aa07cc458828b1ad6090404988a705d21cdc12d85151c4a13ac33f86871ade1aec1f281c7098a1c320f9c80b17fe05540fc81f30f7507e612a8861090a16444058bff0a0e33ec230818703e61cc40498a1f22da09040138cb71ad610642bf8af31d6507ce12a886310c216444058bff0a0e33ec230818715862afc6fc87a10ad611440f9854721ba35ac12080930e7220747dc8d6f0a62357445985eb09ba168a0f9c48508020a2c0c38abd158222d420c8fc71f0218a429b80171702081465b85512246229495a8fc9101a319c0fc81f3073206143ce459190162ffc12a850719f6354c1fd8035121e05548b287310e6a1cdc39987a10f7e38943ee8591090a14bc09388b3038e03a426e8375117516462b58187081613ac2a3867f0b2235ac70d85aa921f354c65b933f22da1cd43df90bf100e2e02405c2550a0e33ec0c38e3b013e41647c580171702354c891933f18ce013440392bb0f75201e9108d5c84ab141c67d828b030e050c40384d910162ffc71d816d196e35240608e5f06860cdc92588e90ece37e412a87a924aa35bc29885f11aba244448a846715e2243c2198d529cc738f42af84189cbf08946a44e518a623dea579cac3157e151c86e8d53006a41142058429090a049c707480b811a201c22681430a0e33ec145818715862afc11380930e621cdc3998e250fba202c5798253070605ac65b8e1b0b56151c86e90531aa5386e2ec85f11aba4ba46b74af3900e141c67d818715862afc43688791ade2bcc2ec92e91ab92bce55f8ac3030e21e426c844d0286452489d85af21ba18dc6a986a702d64cfa43cc4d709b2113423086bb0be2476c2d785d10d364382405cd6b04ae15cc43687a0900f11842838cfb02862bcc4058bff100e3572405c187051602240b684511a9215fc33d8337044a3caa403c4610a0e33ec0c3828b011a089c04987311bfa21e42918d6f1016201c0bd8c6715ff097c057487990f223c4228857f04ad2bce283852f19f52bc60c387310f76458c8058bff1c7632da552ce2308d9141e5798c6715e2354c2838429051611840c38d5d0166442c97387dd0fb632dc399876123462ffc0a5804325ca02845528d4895e7141c21494411ab92bc621985079aba2bc45ff850725ae35aa283caf315e22ffc6ae85071ade17b494087dd0e66260a283c57f030e17c434f85b104424a4c3988dfd1bf22134633808b23e220f42838f6295e72bc45ff815d1aba149414584611a92397c1de8af3252635ac39c87370e6615fc3ca8ef70fba06cc237910b020e17642f68d6f0d76175412e829b03de01b40428b8095e33574292828b08c2061c0448af10afe386c6a483bd15fe027c22884d9066e0d0c488890d1c3f14b47424e1b95e24b9457fc0170ca92bce29285eb25021f747798eea95e33574292828b1ad617ac91292810a8e388c3c68c670166354a574c2510d3e476a564c24125261cdc71292ca958b3c1c7d48fa69013050c0ad917b196d199629b85910cca2022558c1551ed9083613a8d410bca49049408d63209633ea09fc15526b21fbc3fc8df90e76287c0498001000600a409f8b81041a319c13a82271a812aae2f2846e841b37f410680ac954b088493f4a9d80ae4c3a547ce29012529f611194048e0b05541fd91651cf248cc82244c38e0a1fa216cc30f01a60b6207cc0f9098627bc3708a1294ef08dc4d644c38dbe1bd44ff40f98de21bbc36c89f281ef03dc07c80b688f7504449f40fb898646ba070c0fb01c211ea53ac52323e9299e8528f0694c738dc1d880b694bb)) (q (ReplayFast.packedGroup 6 0x1f34425478f85564572388c25f0f1e416a00cc0191ab91c160ad90a68deb05bc9174673a15a37e47c845cd8e7e2bfa2d1c3dd038d15462e681ed0a8111de99c815d21421fe4000820d8e7644aa0f9c0311cfd061e0ac8e591d4504fe0c1851709ce1fbc3fc8e251bfa1dcc3f080af03620a54920407989623f4a00cc019170207cc6b1818700f22ffc09f804108723f6c2098cb7090a084209fc1f31ac6145c03c8bff027e19fc0aa80191702061c6a9916507321cc4399856b109e1f7463392412592022c175820d0bb210a46b685ab20ae47c49858373894a136a03cc55119f611dc6b58019170200f40f98d63030e01e46a48251014a05bc65b83730abf0304847407983e6358c2a88cfb0a3e00645c084771ad6466c6a08149275a1db43b58ef70ec2213c3f090ad18ce4afc03c8cb68aa311dc6b58019170207cc6b18187149e41645168cb706e6050c28b85511a9111de00c8b81007a07cc6b1818708ee33ec5279059014232dc1b9814302da145c11084e71a921fdc3f78691103a37e442793a31f92319c8108d6c88ef00645c0803d03e6358c0c381a302fe11dc3ee931f0bd6350413a80a1033a092c4338f5e88ef07cc6b180191702061c3b090ad196e3f6c9d48d52803307cc6b1818700321f743b084770abe33ec8568cb70b46150c6a946718a8e47e2332c1652281157e23b8d6b00321f7477981f31ac6157c5ff85a31aa63e2c0a1816d1a92145c7a645a3a75235aa2afc4771ad600643ee873307ad11de00c87dd0e6611dc5588bfe88ef00643ee87bd1de607cc6b18abd158211dc6a983fb085600bc20484070c52121c99f8a2919f6202490686650f9d11de00c87dd1de607cc6b185170a0e121423b84e71a92050c12885128a0f10cc90240d18056034223bc485092a139c0b28cb685ff042c17f401983e6358c0c38ac3157e11dc214842b1aa6150c65b80191ade147423785d90bda179c2f08d411ad635b42af850717fd157e2bf8089240a093c82b84910b6219c4852878c8a0f07cc6b1818722da058c39b8e25257a13a46a4867f049a452200cc4770856354c0c38543196e10a40f98d630abe2ffc00c8d6b0b4635b422e916d0a2e490410881630e621cdc2ec85eb090a1f9c7128d410822104c2748507002e19fc348865b0842352424d83e32651168e0f98d630bba490200cc55f17fe11dc2158d530852168c6b684770856354c0c38543196e10a40f98d6315862afc8b68517248208440b187310e6e17642f284851bfa38946a08411082613a42aa8017003219fc33986f50892410c25284208deb3acc22f8ff518cd19ce9aa824d226235222d1c1f31ac6145c2f8845d030e150c65b81f31ac62b0c55f916d0422058c3988737090a37e4712841309d2005c33f8421084612ac2b390ad19f6164629983d9250d157e23b842b1aa6061c2a18cb7085207cc6b18ac3157e48143c684850926124428b92410bb2141c6b58fe1214a1a542d882511a9205942a8c4e70fde14f66fc898c8a0f10a40f98d630b1248dc2ab8d6d0a7614f491c845d0ba6174420f8c6704ba1abc24d804d015a4a5427a447783e64b246b143d7805246b21c2c5651f510aa60208f6b082618f429e8556850314ec6fd426d8482097c80942558b06112402e8fa714ce11dc21041fb802e007480e41f99e4a1db4a1d876a83e735740fc8bff03f62e0401481f30fba1ccc50f41f383e635b40fc8bff050207ec5c0825518ce00a48668d6b23d611ac236913d1a8214542ec8d6f21563524154838484ab00a48668d6b0af22af4560826b1fea09b441c87411bfa48d4154872b0fb63504743913d03de0cfc6b741fb83f6354c21c818703f6354c02084131ed60a0443b8ac3157e095422d90dd1fc23aca140c1fb1aa607cc14043cd8f2a0a7a0fdc3cd03f635721e6c1f917fe07cc6b68abd15821c121ccc03507f61e843988a1e8503061c214920f1f3e005c0338ff7082909b63988dfd1f1209b212ac63d0aae14ec7cf41f984aa061c1cc81f31ada15e4140820b0142354c0fc83fb1f5d0a0612a83cd07ae118c0c38399196e2b0c55f809705022e04773921f02f610a478c9190850309541eb82511ad607cc6b6824b1a82098411083cd02da33ec0a18187073232dc23180690216018c71b8ee108c64914531817b050242f4179813710bd0f5e12a83cd1dc2118c0c38399196e07cc04f90590146005c5c0824b224638dc5318cfb0502051408582f3026e22521e6c25503e6319c6b68187073232dc1e6817d19f605b482c8a2d01462e046b58221049601347ce8d40879b41846fb8fc8873305bc71c425583e635b40c38d4904aa38ec67d839918ce05f4830873f0ec250f21ccc06307310eae48287d88733118c0c38255008602841108e39028635240f98d6d248a38dc0bd825d0af20cdc72a813c84ab352465b825518ce0e6400b8045007a07e48918d5317021f0467d86ad20350e666a4825518ce061c050809f044207cc6b68579196e35240b980c1066e4c448ca924a86eb15b42ef938e84ab061c12a87bd03f20284110878303e635b413585791dd90dce242933f2452354a12ac1f31ada1cfc13591b1015907e6022803d1aa62e0499f880683e707e40f98d412392050c0c38e39014632dc12581651a9107e66ae81f917fe02240f98d4108c2061c5618abf04aa) (q (ReplayFast.packedGroup 6 0x37f49a38e168d132054715862c8b2f0824581805f0b1217ea104c985163e29041778609041217d455f85970c2e184c17c82cd0d4a081c2ab82c916562bbc00c868911c2242c0eb894284132afc2cb82f905de08243bf8ada9233382c746905a91b71a4448c477f8c2e18243bf85570032236c2a68fcd15f12b362a68af8957f29242cb4a4181da2c0a2cbc59714de290452b8b0304be017c136c57304da0014000821914ff37d40564a4194fe2b6c52b8b090ae617d458485d9157e00cc5208b2a8b2f165c9388ada94ff16242f9805f1599165e2cb89858b1223f602f8b028eb71e443c18fb08b2f0a2c23285d9163e02cc4c280570d26165c47e8ee91c6e05ec12e88110eb629fc3c88fbd1e750f261a483c8930b0bbc17c828b041202cc16582c9147a295c57c80290ae63adc33f8299008e1dfc12b8019150e38bc4c282d3076e0e1c577441b8932106a520c6871d6d27e647e82cd15d91e760b68f8a8eff386c9dc459785d61a4c52842cf81da0b24167914514810d9e215802f009a165c236914b13f2497c3ed81e1063237f41b380ab0efe0e74078879c9367013404889b31eea40a283fc04d23d1409e29185271a251b2628286c89b03409c68249f7845208d460349c3845a00624ded2b1108518ae315855a937735841168c2c92b7052c4ad49a382960544652499d845227da4cdc23526d902d61d383a5016925ae2a68d9292cb02cc6c041e783ce25944de89c292cb138c27089ba92c725ac4b284e109ba258a4b5c99d1346137c4b54965933625924dec4df13792f8e9598be2a0eb089c4fb506183123be282fc30526a5413e0ae8ca69e83146c7a05043829605545f6492f914a410c46748b1925e22c220cc453083141266b48d671aa232d491d8d5a9c5f48d41138e2ea08704e445f40b580ae02d2813c51b0a2e340a810c4570b5540760ab814b1a19406628f8efe9267145c77f492f828624bc499501382ae3682800c1571aed266e4cd84e313453f1e0ab8da29f7300a47d9c23126793ebe033845d26393bc61ea8ef09f5b055c666816318293e866ce8153183d3e760ab814b1a1d3e5e02c8c82925f138c270892e92e714b438448b1926622cc26e88b0926722ec49984df127925c64b88d830bba35ea4b8c5eb0bbe36c2030c0610169079e4b9897709ba25c20f1c1e703c53e0621492509ef706245ff4f758e6a1cac3988dfd23f93dc628b8eaa8c5718ac2094f5f8262017421b91c29eb305f4427935a8b0f161c228420d841a1fe27a6d0a30b7b060c292873f0fba1ff405785bd25013d069bc815b0ff21dcc0d74f3582b64282795c58d24193ca60c481f29e3f016460a4f11a25a057478f4eff9c464732462c17d20e602ac00888c49deb0984777c013218d3bb60c190c883c7078c0124ee78cb222e276ac6750d893b4e2b9924e9d9b494c2ea41fb88b6483c21981fb00ce15047cf498d931a167a755c48d23813a1601a91d89c43022c2328e2090db054443644fb82623e540ff81fd09f606540c7930926d620fa27dcf950262504c0e28f5907aa01fc27d883e9d0300b40374e7f84d606247df49df866e36723e5c9df069227c23dcc6150c22136a3d8c03b281115160e786150c221514a06479b8f9610c216bc79b05ad0c3618687b906921ec416b4e799c4a1e1a738c1d7003139b619b8da89cc701346ae477d920a207a03ec07d0efa382a72fc9050ff115be236856f229539662bf84611d6539562298fa69c8f126c0ae8d489c8b051c7224d118a3e00d46884e45909e4d72721c1631d1d2b1e7e48ac709ed37ce2a3818d831a48da4ebc22f1f0925ee242906892f315346f943cf9e36460c6ed43cb810a020402d909086d70554901436783c20a3472142e7879e0b9c1e543658dc228521abc35706a20d9c1b2897c86af0d5c4bc836b13ad0d5e1ac835712f5188e3118e71216d27de7238e44872b201c4fb839513f538f602e843500823f4c04084b11bce4fe271cd06722324c7a041c041086a01740414e29972e386e0fa80189c13153400c4af182fe2bc2571c53315c5201e35788069bef0a648614deb88b64fd26bcc5eb25c535be2f5939a9adb17ac9cf4d6b80564e0a697c5251a5d29369a68a4c8c5b088c94744c38656130a166c16d05990b6631682d895d3115c5744d638d26463a2bdc5f7229907362bd81cc953f03b454f4b0980be2c220efc03b03bd0ce616183389abb08a47ce4d5382161c122c7c0c102a2163a6a4d0cb24ca1cc48a14d4188aa150a67dc433024e12547074cb784464e32202c1270809319e0be8bff809a446c8f64b819bfa1e84006906695e7119405c91571fdd2bc6856851f028a042c83a4ae387d6409a561c5dd1af12b062308dea957b0fb48aa4a679e0e48fc21f8fa092b705f44ad4a1d805a07d40394a1b88121fd427449fd83ea3b524fcc46d2212417a0eac02f0e561efc0ea8e86936700a4a0b498d903a4a9248bc6150aad243e704827e90ef174470486c890eb12b48f84871889216aa437c041203121b601c926090d7006c7d94867891a058c8df8f8290bf0b241908ea090af058c7148f82909700cc048480d874a0ec40e2480b872a27dc404c3951011201e40589f7072a201a405c6d90dc21b4c4fe48098dd628721cac6f10dba0e52403c6d90da227e21cac6e714350c5e1ca83168f9b) (ReplayFast.packedGroup 6 0x35b46c950a3a7b62eca84bc0b318ed42560598daea12309841358c6e91b7236c71b43c7871e0d3c1e342a3806e0a8a5e9c14717a53cf62f68f3c8baf08942eb47558bea1d5283ec24d253141d613a8b9690131b844044b0188ba2c0237fc62f0dfd27e622e89f8a0db4f049434ff9805e47fa067c779019d01ae000806a9fe737e49f442558886095243cc44110f10a8e12182a28a0314048f848098bb220227f3c15325e5396609393ee8623057c9b240d38622034c72c4a7b94f636ea7ebc3371b4127264e4826b04c231b26bacfd71aea0f146864fd7877e0f0468043f185e60fc27dec22d28653af60c19062860b190417243018c9e0c04182864d1d793e962928e069f2f053c7cb4f999c4e13aa7cbc0390d592f4e0078df917a53e3e231808b0b0f13642c34f7582a22f6a79ec5e70bc23662154c44305513c0e8368f0a9db717b461e4ed382be4af2762c02f08563a525e9c17d02751d6e5e9815f0eb5272e0b18fde888f12342234483a5be13aa223d1871efd006e00b801b094a120c22384209393360c12f8c86938f3e5c63949c1938223c436f86ef139527064e389c90db6270254dca9b08a610526cdc2771581328e902878d090a151c6cd84ea8797010421c83ca97cf2cc451d8b8297af0fec3ec4635865a18d25e9cca30eb605945e9475b8eb605745eb475b99462f9a1d3c3a7074a02ea37fc6ff10950fbe2b9875a855b0c9c15683ee87230e441e34e8da60a16b2261c63109851fb6319884a8c93192417687ed0941396e83e80bc9cb3195c72d81109ca700ec8b341ed8ba207b42ea4bd782b6057c5eb4e5188a6104a717c5250b7a1f3c2dd85b91c3b02bc94a84f89c0f50fc2374be38a462b3239ec73d1d0d2cae1df822527a909b6120825f04d92c9e01d910292db0d544b6499da0ea267461c4b1f8ca24daa528d2a7248128363ff8a508c6b079431a4a0b9416283437389ec960310dc2b2926695f345e48284aef8b921c32576c51d159b48641d691cc8b473fbc08f85a2956b097c7194ab38ca2193c20f4aa58be6452254fc32d065e134a54dd0dd1cb116762b9822f0b39188e1888622951717ac5524a8788562a1a3adc75b05392a1e01790f4950310ac5208ff924bd26b611189ac8d5b0304246900b0f761f046fc86ad1c4a462a50dc5b10b5e19fc2a38a1a8f8b0efc11b829e8e5f1efc3ef87c50e5e1eec6fe8e0694f312341fd84e70fde1fcc3d087bf0ad63f9c7bf4a6f9de61f3c89c84e894db093c95c4a57887213ee29784fa94a31f8496440058ada08d41358839000a000453f90c4949713e412e86af0ba928ce11d8d76928708ec0fa8942834b09ac0568a3303492906026802f08564b0a4cdc99b17c514462888d4286c70d8c27447079a86062406087070e7d28de42787ee946710ac02681d50e8202b2518c51713412816531819e940300bc7cc8e8693f3019c2b3842288d33c8423449ad84c22a2a4c2d1072469206640c862c9287177c94248fd8ae608cc79e40d7844e035c91a48dba33e02da44ec4610be23c0a425c32b0fd118d61d893ae85b30b647298116893f01040f18ec088e71364285411581e60452142c635064a0b8a081c10323a9044e079847301a6127c1428112905b3b5473285b09017178497447c3800a02523d8c22b129d19c624286708eab0fb472846ab8cfe3f7a30cc0e315f20b3616688fc8c2f093c7f946138ada1f62304c2330c110b365818a3b14ae03b451982cf0ae60b345188a790856155e1fd93ec859b2b6c07682cd15de2b6c07682cd0aae038c16791e30c1307242a685730f121ec470e87c306aa3b4a2abc22f04662aca222c22d27290bee1358033045a20e2167c2cf11fa28ec41642cf95f2038e56d80e3032f065c0208fa5088a3f6a0cbc2c904ea40340768a9f14da2a040a3803122561cc442790bf1601038e56d82c9011a0b3c581805f0b120064071884b0e721c740cb915285ef158456142ef8a2e3f7a167cadb14820b24581815515b60b241678755011e1cc46fe842900be162430b860905f20bdc17782fb14de28fc2ab804d109e02ac58a817b0a5e19547b080170b2f110420a44998a5a3b12167c029006628c2164ca870592294a165d09d1f023a0a164c04508aa0284125824f0c26182435582cb1b42236c58442b3900e202c500420985662b6c10482230031038e0718a56856726141048b09059e0b2404686090c2e155c58482210c26186407682cd041622741598a3309321aac1178ab314f21a442468a04859f2c2410482cf046a292a167c209045e2c22164c22f15710ace55a8a51048a27e2104c8fd059e165c10482a722a508262c48597059e09d44a182090c26182417c82ef05960b242fc8acd1606478c51b80ed059a0fb4103889d0d560acc4d6825d15662a6c5764a37a3c6507c5289279146d2b3616782091db62afe2198752913b2b3400c485ba07637d47fa42cf9606250c02f82cf113a478c57c885b0031227600c8209150e22744254a8780be162430b860914ae155c7e642cf92862a1c55f82cf14ae29bc01980910e721c747c242cf8082017c525875508520b3c39c881d273a151c7b584451f492afe5438af9283e017a543c9430bb203b402f856d0b12185c30485571fae28cc00c8af9150e2b347c7494384122c9a485c51b09ed1dfe215925e8d4b)))) (q (q (ReplayFast.packedGroup 6 0x35a611c85ed286532f66b4821119793c8628b8f2124814a0e11192829eef10d47e98f7713f23842a21d4431a7905862428160a88f010421c84911ca1495619b925484ef09dc1ea82b8a88b14648be51858262461292ac22502ae49548ee87a6a88730245ec8cc0997f301c5ec8cbea87700cc7d948798afe118443c8450a563389c8ca523da562310a593c1ef164d1eae0b283bf0d163c041b8c7ab06e1416e2468c468e834af43d592548e4f29bc3b640cf83ea416c39380cf0e8142162c3923c86db0f1429381b0842b072410a836d03b13a068a18dc28def06247e246c982da41521e6c3bf079a416a067c0cf1d010b5e16b81d88cdb057494987390e6e1e5477b83c5053e42140d84509a61650ea240c4db0a8a120401243798cda1b2428483790dee18e4267437987060de2a1dc7b909b6181c2ad521f8a8e487c20454398f721142487c90f0ba5509e810914d8cde45343534e299c5235da78acf151b41032606490a49e2b496478a8d02a83f507c47054258d162382a0fc8cd06aa233aa0ec545004a12040655415a82a2e92a0bc45700860282a0ace1b1b0d503670d8c0ca81333046bd874f1a05501e66d874f1a41501622b8864a7f337742f08ddea7eb05ec12e847ea7e34afc5d653ef94762eca9f6c1c30c6a071a9f5cd7f27d302cc6394123844e048a9edc5ed1b7d4f5611e88a6a51f3c941de817b251e0a6a162c57f0be21742152c52d054a133c32f908885870b1416153cd8bce30f2360cdfb0d8211ca9e3c51709c9446688c9240a78b121426653878af24e1a9dcc4531e0d4ed659f827517a14ece5c2827518d5448629991209eb714cc7ad53b182f607ca9d7c13110dd4e8e35c869515794e7e060814f01b94e762f08938931b179c343898ca737319413a8b7ea73305ec7b75395992e44d46e9538f96a244d45d55193849a464a547c691151d4e3629185e728654e0e2f08dd4a6ff326c2f08c9882c30b4c0b080da906737f4419536d82f6143a9b5c23900311d2e3d0874a81af1ccc3c180d6a6cb14949adc15d26254ba62f692e8a6a7059c95e489d8afe22727d1c239006617b4291943284033e8c100534f87ca094a99fd2c90a2e1f6c7488dfd051e02b299ec51d1af90f363a2825f079949ce28b927324814c76678919b16cd4c469648d8ca61f2e14115907492cb259463a52f58b5e16cc34f85fc9c430b4c01b83371c42455c70087171202012c17291230c0e180c26d52f3a0ea2d22802c10720094bb601b8716a5c705b49cc52d18f3a4b428ddd1bb25914b7e1498e86a58700f422b92e51e3b05cc04f460b8c16006238bc14f0182072419b87171e394ade29192b39f2e21b41f683e11b514ac67cb8d76a553092c0b78512a54b199c6dd529998f6182400c458788c2161a947c25d1c594a262e7870aa50f17ac48c5285805e4bd293fc2751819492612f9248a4f318246d1526b8166325a930c761215943a638e8e2b0fc62054962939d085243a238dc51f0e35496679f8d97078235da929cc730c5a3262928c6d71291410601b90409ebb20ac7ae5109a2122872915d22b1b7947d62d4820aa3b7476c94048db80ae236a161c2c30439402623090091db9431e13090c68afb15f43e75111a222320a094c4610cde48f208cc119061204a458c4f3f877a3cfa2afc55f189133360ad815f1999442688491f4a49f2e5c3458bb6a47f14b4459523d88c23d5470c8450a4671214779938aa457179440c4371846e0b4c3458370a43f00ec00c5149a4d60a7a560c5f3229111fe23f8ac0a3ff2b046945149849a1a648a451f78bce47da77dc8bb1df622a28fec0c102f61e7a8fbc523262547a60028b72a3cf1ce48f0c81d1c150fbe11d83ee8e971f6c92045db8bb61d2c40551db8e9623f28ecc25d1f6547561158f84a3a324145eb51c984be46a23e2c51d0f8a3b8c23751a9866e0624826873f0ec21e0c8d48140a1db12341fd8ef30f7a1f3c2758f7f0ad643b28e2c14314f1470e24684e6a37f08948dec7dd0fb61e0c6fe8e150016385a8ddc84f0fb546e63458523236349cc23551af8af2098411287a50876003c7c951a9801e085a8cfc80b0d16148c9394fc59f8a04f28cbc67d0685465628b84e8a32310ec9d0518f8fba462e3c1862ca2f7055c7f987bb0fde10242748547228f19fc81041d18ae6451a068c02d0fba1f6c3ef87bd0e561024203807303a20342383c14f0e0d45e611583c89c87145c7214e5ba112396a23fc44d08fd09be0e4822f0ae609bc9d351718bd634c28aec5e51a0d455688492c894ff179c23843c984d629fc7c2438f871e0f228a6c60709b5405634a9014a133135479384d2903309840fa822310311c562bc826121310b1e16282c70e293eae320832105c50dfe1bf863e9ed73eac7b55143831205548314f278c7a3c9a205c02f0815037e36b86dd1295036e06f800301b5450688c8eec87e3056428f9312810f021c837428787e20a1a89dcb3b02c62d8a5f2c14717c92bbe577871285ef018c8a9845f04ba0bdc2135139886a47c288dce1b1b19441e70d8d7e946709145194ebd82ba3af287ad37f1a2d38be0c18e2ea1c34b2486ecbf30fb543365b9944116a5430ea128bfaa17b017c55c464ba53e05ac14243998af20e62152c64b05491bde336862f0ded42de0598c1aa16b4d141158c02a157) (ReplayFast.packedGroup 6 0x4bc6e14a49a672121472a90ad19a125fe336812f00f209d40458adb1af6114c7d38435228e12146c29079211e030466048478cda068c03c934d025e015c13a8465011615fc5298c1b08a63e9c78384351d6644e48a384b101f6124425690a513f23b0461390790cde19f433b82031f560c9c0a5851b02e20e243868f1512fd19b6097807904ea11943368cf71a7a2fec774822702f620447b48cb28cdb04bc03c866d1852348411c84651dd205ec7b491248cdb09d42328d031dd205ec7b49442825f006403c812f065f00f46fb412f80f2015c13a8a49025e211c85f84371d86126c593905104721cc439b87330fce38943ee92bf00ae10dc76184ab13f2119493390bf03464d342c4805f0afe14949ac866d1bb619fc6eb8ce30be2203c7248309033e0cbc1938cbe964f36348db91a2908f292409781a300f2015c85f84371d86126c593905104721cc43f38bd91b6a410c22988471f4d2f6628f9380964f01e402b8a49025e10dc761849b006609d4593851f028e46d40474b27886e42fc6be84531f4e41e42428cc30a4a4702097d0bf025e292403c8bd920a208e439c87370e661dec71287dd19de2c9c6944a05940a02da593c1550a2e4b248e182e91952100c5938e4899df015c21b8ec30956129458082390b12017c2328ee91ed204c480a8e37010a05ec12e81ef1c6617b44088cee9c5b10a49644bd9949201e413a8bd91a0d32fe9448e2c97b3119413a8ee91ed205ec5ec8cc4825f42fc524807908ca04bc82882390e6237e465f8d171a52410c2298fa70a2e4c8a65fcee91ac63da40bd8fc919a9217e74f92c8825f162402f8033269a015c13a84651ac602e471b80b714c63404097825d02f605541168cbf1f66025479d803f1aee1cc442f816b1bf244140724a49a17e29228a3c04128c5292652480789ec710dc3a94a4980ae1194774817b086e3d9c761849b18622f743f0c517158d19b629285ed0cd909de3f38e9e80f3292401e919b00f2100413b87e100ba322c6c390bf1b86451c4018da0949301e413b87e108ba00646458c29007644ac398946b285d01e63f08079149251846d64803829605f428d8a69275901e613b87e100f2306c63f8d4f08ba00cc89588031c0f42fc6d54803a8d61cc213bc7e104ee34823f0c7e128ca1004401803d2336017413b8c5718e6149485f8437228e32447618c7b02fe126c99693ac94d31db43b5876114d12bfe6fe8afe8fc3519440182770fc242fc200857f08ae02247b1803d00ba1424703914788ae0224a344e078a4a466c7ce8e071b4636341de92489c0f14944278e070fde17648a384e8a8d30944a34546d886e3b0aa35c43721951f86a3284010afe200c22b80891ec6117402e8277217e10dc6948ec30a2e126c23e85090312136c27b866f0ffe16ac3f085d92481519640194650b12017ca308c829dc73b8c92054659006466c2c4805f04ee5184a328d7f0a4a05f470385ed1b7e2ba40fc8d9ca8d315fc7b1845d0a1216cc3378480a8cf060c28f84f6a8cb162402f8d1728c3022401e946328c1517e76189f928bd518e22e843515662a6aa30c57f08ae02247b1803d08ba017421a8ec313f229c4a2fc4ab28394afe28f92bf270210a4a2ec49b1d8529ae6878f4314d5515e0049062a40708e4a194a6ba406305a401d0bf14d6200c13b8c5728ae01748d187371c4a324421b93791cea3122a2bc803179929ae40180791905200e85f945d28ae29ac292805d086e3b0c24d8c31030613dc3fe88030ec21d1c4264a6b94d6468aa2ed45700f242fc22e805d086e3b0c24d8c1f02ba35246da545ba25644fc3988429219551660f584268047008c2a25457a17e0064a2b827717da00ec02e84371d86126c69493350a2e024439887e7031213daa2bc2771a2e01e602e84371d86114c03c8fa6a8ab060c0c354538a4a05f477c545184be0ef429292aaa89f056c09f42779ebe09daa26c5f10afe3d8c22e85090b561a54240c48109b611f47d7427780ba10dc76184a509562c0485f8277289a2c0c80a8f69185237346e18cdb0a323aaa3facf7f0fea470aa26c277201a36b2a24cdcd21c6370aa18cc8b1b8606248924277a86251242c4805f289e09dca2651659b1a05549019164a89b162402f84371602017476184ab094a405485f8f690032513424682111b1a3e8c6eb544fa89250c42c4805f00ba403413b9450a5f309740bd80ae84ef117402e857f0be6093497c8f5504ed50c6a24900d28a65154a18944f0b12017c02e90bf086e2c0476184ab094a405463d8c9121c6326aa2ad00d2892320ca29c58900be0174a299431086e2c0476184ab094a405485f8019045a4794398945702aa5152a2bc22d1f4635dc8718d8ca8ab213c6eb54538b12017c02e943128a310dc5808ec30956129480a80191afe3e8c6df544f845a317c11e8c5ca89b33bc7d18cc4a897059c98954498b12017c02e900d289210dc5808ec3093612ac2529015217e3da460f8019179a303461e8c3117ba148c2f6848d25d21f743f187db1de61e543f384e509ea088c12f86d7053d405622e8ab313f217c429983d9202a41b2a24c58900be117402e857f0be63d54a24943188ba15fc2f98f550b12017c02e81311ed210dc0428ec303fe12ac139883f0baa0f541da9430a893093497c827784ee20fc21b84ab1d85)) (q (ReplayFast.packedGroup 6 0x294c694450181e6085c0b0803f040a113c1bc8033225605743988dfd007e03cc019845d0b12017c2bf849d009a02b4989825d0bb2301487c8a53040a446c6c6888911b21bf44dc449d94e614021bccdb51afe3e8c0fa83791b7d113e73d842b204a50846838c57154e08e444c4161842e03cc0b085150a4a148c24e943508ba15fc2f98f550066162402f8501089e14dc22e857f1eaa43e42e985670aca294c6eb84330d7a1adc286811f1bf61332227c5f308ba15fc6da8dbf094e1aec3aa8fcb0ba21a6c22784410aca421224ec45d0afe17cc7aa858900be315c5538aa31a52294c68b93350856409444c4161842e03cc24e845d0afe17cc7aa80330b12017c10a842b0a02058429bc25d1bd21cfc3998cfc82c310ac2c4805f0a6e11742bf85f31eaa162402f8a5308a610a4019858900be0724116907700363b946718da30e721cd416982a30ef61d340ec854700da0584208453788ba17cc87c842913f215fc7aa8db50d8614bc25393bb023e383c54f8847090a3e8418382e8893b03cc0198217042a10ac29b857f08ba17cc7aa858900be16dc5298c91093a05f469445379906345c02690648a03320c5298c90842f03cc10b8501007e00cc9388517171e414411c873104ee3a42280c0f3042e49c428b84ef011600cc2c4805f22a6097410a8429085648e48f887530b96140429b81f520a208e471987390bda1dec22e857f094a12ac80a8dbf2206114c759854709b619bc2d545378936145c2c4805f1afe41e425284ab045a331480a8ee510ae490c6cb87310da64c82280c51724fa1ff4399912d20a2341a10bc0f3007e085c9388bab0a0214946f58b708a03018c0198b8f04723a44214933a842f03cc93885010a4a085c0318deb262e341c41e81f5071f05ec1c542178a4614948a9825d00662c5c6c6911b1626414411c8e3303921ce423387950ef61c7493b90290536076410b8315071d1406079850126560852280c0f324e2162402f803f0afe454c12e8d8d2236140471985ed042a375c214923923e2143625284ab202914061028d8d223608e471988890392085446485d91be210ac12985471b6a1a7c22985aa893b0a2c0198589162e34a4589912b02ba1cdc77b8e251c0a06c467190771b6a10ac9998ea709d21bac6eb85ef105e189482284870a8e152c400857b0d06368a1c5c1551db10856019822d1d2103ce2c4805f007e08540318a4b01e6145c1c58429085648e48f88753183e126c25284ab20f22f745788ac702a22fb40bd8f53202a378c606940d040a30f42e585ed134206dc4b4438b81e6292c10a803f25921f743ed87e50eee1f9c3b9927107164b243ef872b0fba145c0168c0d281a081450e80750016003402787cf093a307c21989970f5214cc76d449d94b229540d187bd0eee101c204848b090e14dc111857d03b218043ae81168717145c016806308ba20f48a9927d02f613dc24d84270b962fb4606940d040a23747028f2511b2072411185ed098e076431188de81e7085428080f3093a0e2a280c42927fd03ce10a8a4b24e2162402f80f3093b37ac61840f3807e03cca0682050a1903ce01680f303ea3032079c03f107a05ec05c934d186208145f68c1f0a02422425388d920860c2c46b84c722fe1cb4079849d11bd222629a88d88f53018c22e87531332172c71b450d8866234a1bcc52d11b10bfe0b58b18842b00fc10a8a4b179a01341bc82ff0a1a303460f8c3d085619b629191088a1b0bfc0168c1f0856503461889b50d76129c296936c85ff162402f8a5b05fd0de61bc8079183d0de6026802d181a0814a06866d10d210a483c80cf17b908565258215183e1ea45e6837917da149463343798be622242bf802d085611746188c3d0a5e129c29191ed17fe44a43ee817b020e1ef4287850d243e1b0c220913306f216aa444c45d0afe17cc7aa858900be14cc61886bb0eaa129c9d185d10d363f2c2b28e188f53292c10a8c1f00f22f3210ac5f3042a11742bf8f550b12017c17fca53186108562298a4b005a162402f8517153610a45e68a5514b201342a1801b17ba305416981650f52085417f8bec8f5330540b28c3d257a18ac3f74215834608ac28b85f308ba162402f857f0d9e0fb4299906d0cfe1a6c8ca82e50fee1fbc71288890ef61ea46fe8a49087a02b40c582149537292c96487db1bfa350c5e64a53a41e10cc00b801d1535292e01f8b3a949337f43f38a4b015d25fe34592728c57055c427401b88a611742bf85f31eaa09345608feb214a154c2aa8491003618aa064c0c90831211e12692088cdb45544fe412f9ff22ac2075c04d1d7901e60c4851717fd00fe03c832f0cda04bc03c8275108e25fc52980eb23461cc439b8df91c4a42fc01f8d5a81d704bca17897f0cda01e40978a4920a21cdc71287311bf2294c13a803f807e02fc3e8403f807e4ce424284371c9204ac07589f90642080a529c97f0cda294c423812f00f2015c56d8cb32186468c21487371d86389425393791ab52b6ea1790510e6e38949bc8cda94a704bc03c8a4984ea361a4bfc12f1851211e336812f00f2022c2c4884712fe42f46a791471caa41ec6ad848525c232ca4bfc8470cda25fc0978a4920f6381c11c815d0a360ba42428e551b592926423897f047200cc33681a3025e297404a87310e6e37e47128a49217e) (q (ReplayFast.packedGroup 6 0x10741688e1b2236441c03c8c7285a3233c469842b13bd035606a92c700360354168835f0036022422b905700c601140d0845d0cee15fc0f68545283a040c1adc43323e10b4683b80d48343117424040d58036022422b905701aa0dac0d080d50be200fc0ef801b0112115c82b8063040a11748a6838305460b448ab915311c238042e588cf0ea6109c1ad84b31b4636a428e88d885a314d416843838036115c2bf808920ae018c284845d01aa17c48a685b30342176401f81df040a4d342c4805f058a0e0c57980b9114a0bd404b941c870705cc45241a181aa17c401f81df0036022422b9057040a4d3422e858900be28a41fa81a1272e3e3c26b93dd0ace15942e58e5b0c360b74096865d06610dae031845d22a620f42e593608343006c51480430112115c0d042c59c36446c714897f1b2d0686031845d017220f4502854501fd035601f81df0036022422b9057040a11742c4805f0afe0e0c06a921105890356044845720ae11742bf850906d6408489980970cde38fc26d860708f20b941e682a3119e235446680d503410f3645488b503ae22921c1c01b008628a40ef808908ae415c22e858900be00fc2bf836b058b4e5c7c78e01058a0e0c1c7c5af1cba4d521c1c205005a08841bc8e1b1c52441c6cb8523085645ea1bcc22107ea0de42a38a8711a2233c6ba8e6c86f34084353862f11ba234446788df0de239b2162c01b0112115c22e857f0d760b142b290850d364084318897286d7018c044845720ae11742bf8509289a509a1afc20b0b4a3f32151ce1b05450c161108c831b7e36746bf804d07990b460a183f5054607d4168830512c50b466668d2f1a1e26441af8992854735dc0b28cc48473241c46c81d7126d085e29293e083bf006c044845720ae162402f845d0afe17cc7aa824f26aa19bc2d786370d4e21e40cdc4db08f2141c284401b80360062079c8e711d20d2447540518e62322c4278dc28037006c614803f03be081400d94150afe00cc028845301e6085c0cd8b8b169a08e40aa8a1f1192229439c83830ef6440c55a85472005085e0ef803f040a006ca0a822d04a62322079c03f003608b45d2805108a64d3400d81df16063b9439c87370ef63894079801b02aa361c0318033007e505422e857f042e0a8c16885d91c66097471b42d19bda16aa151c67f0d3e3c046e64217803600fc10294150afe36849a98dcd0be2203c10b4051803601446d64217866e094c700898683bf006c6148051003600fc0ef8b9b045a49c45a6803308ba15fc2f98f5505161864048836b14a62e8a0efc01b00a236b401992711916013422e857f0be63d541458619228603ce5298dc280a3006c614801b007e2e9400d80f300a2066e6c38c8b20a2058602692bb0e61014601f80f3040a006ca0a80631cf611745818d8704723b9439c87370f2a1dec77b8e2500a210a491c91f1241612942558dc302c2368450290151b9a14647558cdb024e05ac0ef912682c3482c6e191f12472361c581944902c2143469040519b0e08e477287350f7e1cac3988df90e721dec3ca80630076117490e9277143a4b6c242810700160024027805119b60764168830f01d2066c6e191531bd6129c12e8d2111ae0a6c1dc86488337066c6d0816b0fa234820cdce3704ba50ea0b0c51b251d03ce938822d00360a2c30c8059085200fc64580f302c2373425389f90be63b9439b8e2503363684126883b04ba0ada0cdc1670d164d7c27585150a4e12142468d21099a049c66d41618caa01947cf8565094e15fc2968fcb1b3612e426b9015033503ce026803b1d01033e6a18c72803b01340148ebd0a2e10ac81291ed267e481c3ed883324bd006e00c801b042e03cc22e803f003a2d440b08517006615fc5c7905104721cc4a1985d9019d05865d58b8f20a23e8c2538731176e37f444e92f90971007600d821701e6117401f8b51003a145c0198cfd0be615fc39880cf8312292200ec03f042e006c22e857f0be63d5407980330b12017c06781610a4600745d58a53173d007628a858900be016421485f30afe2eac99d8bb7094e3e7c00e87551f96159434d844121090586019816117562e7c22981551fbe19fc3aa8aa5049a493a0b0c05908522eac29784a702aa287c755873716c6389409393c509cd033e01f8b51264a2dc200dc1610a2e03cc10b8033007e033c00d8205054231cc0fa905111b21ccc3ee92e90a66326a00dd4350066006c150c04d2285006e2c4805f1906114c21990770036312463d8211090a072420885470545033e0b0851701e6085c019803f054208141bc842b0cd6315c68b8d07009a41dc0fa8ca910d2033a1bcc0331d2244bc11c8d06854350d43358c571a2e162402f8433003629aa0b0c0f3042e00fc0b083790a46149428a80330b12017c102844f071e127402685370afa07d4828823920561ce4398873508ce1e546fe872b05423ce4802806e8afb2b7c5298d7e8a6f36d488d8dd7086617c4469846711b90e3e200842b204a0e3c026902b1cf62b741168898871f271c6488c9b03ea129c1c784b8889f34d46838c571a5222740fa8239009a0974719846720510de601f816101e6113c102850106f211742c4805f042a10a45598a532236363446c8fa30a66375a280c42b0429113e10b803f02c203cc2c4805f040a113c1bc85011552) (ReplayFast.packedGroup 6 0x465c01f809700e6505410281a11b41035664592c11b0d025e00d828b0c3249c422b824f1fd62a9431b85f30112415c22e80730afe025c37a80d50d92077c84282c50aca1744282841f0852501c689909d19a1025e00d828b0c32022422b845d049e2a943378feb20ae025c0cd42c580e6322a0d0c337119d04a60ad87f4820712142834073803200fc00d80730342077c162810315d21bd49728017004e4c5c5c78b63176e2e7c24685230bda42ea081c58900be094422b857f0112118422885f30d9249c455286a1025215942e88505083e10a408142d18a4a2dda162c073058a077e0ef801a858b006c22b857f034201cc57482510dea00fc16282d125ca005c98b82dd1afe320c6df804d0cd90b7616e900b0f7e1f7c1808a4114ea326a180d3e71b2d0b760168c49198a475c54042d1803601cc0d084570afe0224230845109ae161c128858900be4d349ee85650c361a841b585b0858b00b422b857f0112118422884d70b0e2ba412886f50b12017c2f986c924e23fac5528f550a8e1a8430d85650ba214146a5841f002e10a45368143058a34d468b8ca90a461fd2162c525143644420d0c03f003601cc2c4805f01aa06840ef8ae908ae2ec412886f50afe2e3c5db85ed175649043ee8ef30f7a2e7c5b18f7f091a151c87584e484ff042c02687048343006c03981a103bf011497241a1803601cc516801b00e62ba401f853515d234bc2c4805f01aa094410281a1220e26241118d7e83432ba4697858900be035422b802d04a21bd42bf842b034207d41118988834306842ec8a1b198a056c68341a1a176037e2468cc481ab022422b905708ba2ba4128857f0be62b047f58aa51eaa21dc35085650ab6186c022847903421074902409788ae15fc044846108a2161c2f9824f1eaa0e92039c097094e3ebc01f81df00e6035400d8457172e022482b84d70b0e11742c4805f0afe0c041af8b8f04fe14bc07a811f01be10a47cf8e0f09a61594319861a81bf037c5db427f972e2d44a288b70820b0ef4955410396a251045b840df82ae46e206ac097258e00fc0ef8073012e2e5c2c4805f0036022422b905709ae161c9a6803f08ba4f742b2861b0ace08149cb920b094e10a406a8b9f1f2e2d8a06ac497020a0c2432e82dd025a133c1988e1f01d1025e01f81df00e6025c5cb8b8f046e2d448e48baa8143097c3e240978036018c044845720ae025c022843320ee0b1204bc01b08ae00fc0ef8073012e38a45c78b9f17560fec38d8b71145238845b140978036022422b90570a1200fc0ef820500c601cc22e857f012e2ec48a6902122a623642e587530966109a04bc08908ae415c2849197040a018c22e85f1289a46cc8998043012e19bc34d84db05ca233c46688a508f20d4c46a8b95091a2d72039c1df01aa040c22e858900be15fc1808a53007e006c044845720ae077c06a827f0be2120410285d90afe117418080a10206161c2c4805f094e3ebc1bc830500e61a9c31c862f099e0b440b980a280e7006c0ef80d50206028413f85d90be200fc044845720ae1204182820506f2129c7d791970afe117418084d7005a162402f80df0b663eec07a811f1c1e133c21484c3253e18c41e6855b1a96012c039872b0fbe11c2182c02d060a10ac92f8c7b1892055c3564379a32e14bc27f8173125d09fe2bf801b08ae022482b81df01aa040c2c3858900be09fc1c7919708ba0c0426b803f094e08142408faf089e243c2a385652042186c31c862f06f214bc26782d1823e03d60ca86c30a1d02860ef80d5020611742c4805f0afe0c04529801b093a505c2d381df01aa040c253801b0112115c82b9197007e12742f88481040a1764021802d0afe028406f816925720c14215925f18f6509464d40df87ea233c47088d111b21bb41a78da88143465c02180cd005a115c04485150a5e13fc27e83f501420b4446b88d111c622fc1828429098e132407a925901be42ec46f8621112d0e9643c838e84ff11742bf8f550112115c82b84d70b0e227435d85d103da159413f861b074a1a6c38586312041127600d808908ae415c8cb845d0afe3d540ef80d50206135c2c3858900be00fc25382051f5e243c2b2861b092e0d7c1c78481089e151c810862f06f214bc09384ce8903386c71491071b2e055c21591b8889f08842c4805f150e0c149ed857c86bf227473984b885471dec3a6806a8207006c151835f02050f366d48a771b2d0b1622e945e820700fc00d845703be0354151804520ee3c740d1857f0b12017c04490570f7211747e6855505ca0814081806500ce243c20e920508f2136c33b867d0baa097413f8e7305e20e9433790150b621fa411082c5283e238445f88d11cc2237a162ce1b223638a48d48c72820711740d08677086617440f68ec303d6040ca0e42a381aa077c00d808908ae415c22e803f054617642f8914d0a124c641e68e2902ae0b121e6c221005a0c14215925f18e631ec6488c9b02ae0e0e19b874085471204227845d0afe03540ef801b0112115c82b803f0a124084899866f229a136c34d847905ca0e0c1028097079a0a8c29988d509be2362240c44f03be006c044845720ae117401f857f02e608142849021229a1a6c1728f9d0799113e06a81df003600fc02183838112115c82b845d0afe081428490210cde38fc0d08067121e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea44f645f181ae1f7200ec301003617c400e86df0dda1ba2378c52315f11bb637686efa31e202a376c03b0bc212047de8c0a8dd334fc5fe891f18c91b7e6c88d671f4630d200ec3010be2007436ec5e10da30fec318c5790e95007628e801b003a18c463b8bd10bda2be2318c63100363da401d851d0cf217b49018079167d19e603c8b928c63006c61d803b0a3a35a47558cc8803b2c9428e8d45180631ac56585ed003a490c5c28f69197517c6180801b0a4617c42f0846f0fba1ccc3188d7d183a41446a846318a46006c18085f10bc211bc3f188290602006c4e4918c8be3360c6118fa31aad0c0600d830108ae1b2482a919b1c76093c0a185f11b4218c433c83fb0da2371c6448cd91746013482046d180361b4437486df0dba2d7a374c3fb260e311a36fc04d039215e41158e7e8dbb146453c46d18c46323c8308cde8cf3130c6d58c7f1b6218cc5cd46319ab6353c28c86308be30c0430f802708ae1b3c00d824f105a38ec8cd86c9003217c433c8da30d86178411588f48d872ebc673842b1f2d19e622b86cf0036093c4169055028638ec8cd851d0cf217843588a0f03760af435bc2b90d5b0794107c20f040d19e628e919b0d5a2d5433c8c4c8d5b093c22b85891ef629e498e45f18d5a32046d18db90be22e72356c6a11742321c6cf8cd7009a08ac21d87168d372e1465d8679885651122f8c04d22f1133600d8dca860317c42668da10d9e0c02330c57904d640ec2e2c82b0b89134634584d08be3006c2f8866118621a8461d45f18be2006c26686610d36368c6ea85e10cf200d4291944a8cf3148c6a881550cf11a6e34d86a18bc249d234dc6830a3a3aac34d85f31ece333a34dcf671975198636783a90d8a39941d986030762198415d46839aae367c33ecc171c4e4d4a266c6cf099919b63e793008cd707242bc826b04563e4a319cd43252a46622f9c24321c517c636784cd0cda006c2f985230c66006401d866b0be24c4c59d46338a461e6423787dd1de618cc60f867980664c4a336cda106030c0400c8243185119ae33585f1167519ae02c8167074918ce6a38d5126a62fe2318cd5b18c6418465944cd80360ed473283e1099a0cc22f8d43509c72f3403c8c30899b0f8412683b5003618ca1daca2d00360ed4266807309c5160e102941511b9138e00d83a9083a113c229884b0fda15542198410876b006c26680730762006c20e85d1076910762f8866b1b0d01ce229824d07c216b441685b10aaa01cc2c187e9106e0bc420e44cd899a006c27183b1075219b422744e3899a006c2e886310cda0ed44a387ed09c518c641b85ad261618c43f4884b05e24c32271c93106ee138c45b44cd803609341f085ad26161b14039863109990b1628b8c9481f303e4162466d8be236b46e58c8b1852247c6c3466b8bc6372a1a9c3af098e0d4a32ec029006a2e6a31cc639005200d45ca919f174118e62918fde8c6f08c461a46339cce38c472646238a32371a310c155262517ce2f08c3b1b7a50d45da45f18bda17846ca45d18d961b1417886030fd1169e25a84c70841169621f8870894714b4251441f8b4a107c4a286db1291169649f893b0db224e21a0c67b068115fe21592848afb386c5da455b811a2f922a2c34721690de637583788933116c24c45378ca23c9a284c42b14010be617c85088a1b00a44d941fb94a607ea24fc5e31655016e02d849e82270c3c08945098606417a12ac43504a90d4e1a9891a8a0f368c28b8da089a3059c7ef447d806a4c4a23cc64d0cee186c23e847909a1133642584cc86bb01747f2430586ba0c1428c85271a3d141622e805d06be10dc4fc92d889fb01741af843707990ec61d884fd0dd61bc44a544fd92461b9449244e588ba27e426dcab3079911ee799941108f61bcc4a644cda60a0af2261c5191b550dce1b98dcc893b145c61b449789363522240c5190a463612238c5251b01113e4a289490da2251a1d7c91d12721b8449f438787c20e1c1d786790839107e37786df129910761f0930c879b41ac86a8308876b2484928894686630cc41da86f10dc225320dac1b51b410ed64a286dd12910ec64a389450dce24821a5c911123a0d3c49e40f3869603ca1d2c03f1b410e5607e802483bf11740ef827c871f282c1c78a110de227c21c7c6eb0dd21b944f743798da61ba44f943739b7e10ac5db436b884e12cc2114361806a4d221afc65121810d766978dcc86a34cf46cb434b86ba0d441a5435d92020d74486435786ae1f2c4f3435786ae0d841aa89e486af274c1a789da86a724ac370892c8663248449186d9124d0c16292941a860330a4a248dac85bb27544f0834913d10b16a088948856730346bf916518e5077e1da83b10ba906d69e9816517b506860da82bc83370d5c4bb896d12dd0356299906c807f00fc5cb4097987a2edca1a8dbe80e7201c159839510121b944ff403f8856367200dc03f00e62e9400c8073012e068406a801b03364b94022801704a2022422b905708ba10a4761847d0caa142426d866f263106860cd81df003601cc04b8b03033628b457482510dea00fca0a82050112115c82b845d058a14240d09319085219bc1b991f0858b4d3400d82510112115c82b845d0b0e135c9ee85650c361a841b59354834314d4a0482231312501c8138db28337006c044845720ae) (ReplayFast.packedGroup 6 0x60c188c15f077e0c4236ec51d23da1f743ed8ef31bfa42bc7698c7c8d8714745cc8b3f16aa0f040af8457049e060c39381b08d43093436186a1233630ea361c42b23da15fc3ed85471bfa16b4857867f17a2467437a8c4c8d432cfc22b86f516ce18e60ad8a7882372fc462d919b00f2046a31bc51d190e308c68d8d830306466c5d08f390e863bdc1888e051b3e1bd466b45c78e66458a1b8c51d003a1b3c00d853506e21ac42f08501941e0ea4732847d8ba20e3a1b8c51d003a006c1b8847d0a0200d428e935b1a65140668d8d8304ea05745d08029262511f600d8dbd083a09d400d8d33006a44fc2158bb486e3007400d8370877f1fc495e438382ba0bbca2d867f26050dc66de808d2086458c398804f909e326200ec04f003600746d58dc706e2368c34581570706309c5148cd91ab612347a78e7909d50e0e1b88da300363f9c6e34371945a309c01a801b1b8e28b4613815506e2361411380950e721c743168d5a86e328b4613801b1b8e464c12e8ead1ab507560e4822d1fe10076027801d003607541c18da308fa0dc46d1826124a90dc61df8c351452148c345815719ce359c1b884e88707006c00e804f03aa368c23e85010b8e178436785230036368c2e380a70af20e0c51486a10456055c19b91d087070e0c60545c79b2230d413a8a290d8514066dc85230d16055c27491310fdd11f66d18fc708fa08f404987330fba202c6ea447d9b4611f47f3808d0a461a2c31b935e88fb3f1c6d18d7d04ea1a2c31c41d5809e28b40ea8c3087070fec13a8b390af210ac93741d5809e006c0ea85ed070600d42f68227246a1ce4399879510521f746ea857904c2452455543838a46490c0aa8cd302d622da0eac5010706007402780a70d9e006c2bc85c707f600d4370824d07c21b7423e81d48dc340dc69f447d8dc6055423e46dd82aa00d41fd801b130205ac50b86a19a7e4124215939a8b8f35f46a8824d045a23d2280c04f003a006c6dc8d9104ea148c5d785011acd0e0e027801b2705013e2e383fb009e1a0c1c145c584c21712341c5e30e2919e606b882287070e0c02786b1003a018c22f8679090215e4413467980c61ac4367801b26861b2c4a44661a3b2454a1c1c5c70706198434183830cf219861c18a2d1852171c1fd8661009d1a0e00d8c29083a115c514824f0a32404c53c8cda8cf336842e383fb009e00d47ff4661803610748c9825d15a600622e3c3831b59127e2f0851d0d62171a1d1c43705810e0e00e86cf00360e8c362930b07050e8e350804e87071b2c73283b30322169405d41d592920ea41d982b881a709d46bf404f899a075400d85ed093e19e41d1851d0346006c33084571452013c6d3823701a641640a1838281a71eac5b3404f8bda10ac0fa89392212394c49588dd098e013c2649247128a228406989088cc317b428e86608747367c1df8337122a0e8c49046799a9a0cdc0ab82250e81127e0ea85ed0a3a006c516849f0cc32be461d449f8036075428e85ed1aae28b46018035262a11ba0eac4cd003a075424f45f388563a4a2d7c2d304561c5c19b814f1e361d9c1518762893f006c24f86610cf235dc2f98c111452055c2d78cc88cf3147413a86790d062cfc22b8a2920aa093c34dd1c516cd1a0e33c851d08561a0c22b8a2920aa093c0a1803b22fa286c667856b066e08ac8e84683983215140ab92bd0fde117c7f9467984ea14741a985f3173119866c18d9f0d06308c514905519ae050c2d7c337256a460c95e449f803636f46a2849f187609d4514905502861a6a24fc2750a3a0d4c5cc935721c50d4e8f683018fba0a1e3998ab083ab007428e801b003207546ca86cf00360f848c983b304ea2ed421583530661075651686cf1b06308c12683e123260ecc11688eb11f61b8447a40a1803636f200ec301003a02840ea8d851ab6368c00d8dc70392127a0eac01d014207545168c2683ab0074050801b1b8e0c046c28c89123e36aa050c01d060202840ea85af0bc61ac484886cf003628b46d083bf0cc20ecc14389fa8cc327441d489cc8b5f0754050801d060235ec69e83fb18de28b43358d7683ab028400e83010036362c6b0801b191e115c5168da1077e08dc3d58cdf149e2ea402681f50e21028600e830101421ac40ea85e30b5e198484885c58af21714316466198c6247c5fd45af814207542f186b1003a306c63f86611a9d0756180801d1a7a302463780a1088a35ea050c01d0602006c6c58c8f185a358482887311bfa097c826401d81420074180801b0b5e075433c86ef18c919e60ea801b0602007405085af0bc2098c14188fe83ab006c180801d014216bc2f084811afa34fc638846f0fbe3d7c5c6842b009a07541e445af9b7236446b38c930bda148c23787df1ebe1cac5d7842b13f90286050801d0b5e19e451685e10a3a11bc3ee87e30f061e5436e83bf27b11b763168c5e8cf3178428e8263254e11ba2d7c0a1060216bc36e8c6c8c5715e41358f5d23a916be180801d014216bc2f0851d08de1f743c18a2d23aa35da2d7c6dd1a75028600e83010036326428e86790bda16bc3158a2d014201e47af8b988c5717b45168d9f13921f122d7cd5707f649043a587dd0fb615ac3de85af0c5635322d7c45704a21bd42d78cbb0a8e3dfa33cc4571b0631dc33c8a4f0ddb418466446e9941e)) (q (ReplayFast.packedGroup 6 0xddc38941159aa210ac5bf40ef8506273a064c03504824f2c90c407383a6044c07c845308021b3c00d853503460d9435880731cca032420e838f00d2010421c81310826280c4ab84bf095a2864504831d022a1e6c3ac40c981f2074c0398379022603bc07c86cf03a601cc1bc867f0a6a145408986990516038c583801918520ec40648cda80e7044c07c84530d9e006c039841d062236841df86cb1ff63b541d482f10b5618fc16e93e28623006c3678073083a074c07c853502260efc36583a90ba20bf417883b5040639aca0a8310877f006c039841d06ca1ac40e980f90226114c1c780410872104c25f844e80e7074c367853501f2044c00d900700e603be6d080190cfa30a2064c047092a05ac09380c901dd0ec601989ca871f0814a0a89aa83a7006c0e9841d06ca1ac41c741d386ca1ac400d86cf03a6399428c893e86cb044c26641d381f2401c0e986b100360d941c7c5190a010d960e986b1022603e400d8c290a320d941268019071e36821b2c4530d9e20b42d68365142a1554372884b1425074e089801b03a6188c49c41d38226006c616862303a609346d08d61071f00cc26841d381f2114c367801b105a16b41b28555109626ec4e0411b88a63c1c71e8e548227044c07c811b03a60de68fa8045083212f43c641d380361b3c0898e650cfe074c07c9275003641dc294411b83a6046a188c995134e1b9c4d44113803614740e983110d62044a188c51d03a624e418880f90d9e006c1bc83b1089d0de625f84c724090c4600d80f903a60c441bc82210c2d0c460e9851d0d9e0efc0e9851d01f2114c367801b076a022c49c843323e2117c25a857f089d074e0e9801b0839075e83b8cac83a70e3c290838f0622147407c86cf003617849db8d330782132c23e8e65083e1b3c41b8e670dfe00644d289db03ae074c4f585a9136d132e367853488fb147436784cb075211f2265c51d06ca114c367868b02be13a450a88910fde1b643d08a110ad6212c2aa85aa871f0e3c358851d09951406367850089971784367801b099639944a444cb8bc2006c089c93901f2114c367811312920ec61d483b08227174441b84cb097e131c31b84b513c6255c5038a03260a28244d5806d022516be01685ae8c6f12fc26384108c2f147400d863718321a2c30b463788de1f7439980911f0600cc83b8cba8c2f306493981650b8f41dc5f0437986f223d22a2c2f91fdd0de62a2934518310d961bc836513e10e3e07c801b0622401c28e8da718761a2c80681671fbe00a45da431186220e3c290c6cf0a6a046a188c38f01f2006c29084530d9e0934188452181f2401c00d85208a530ad4939438f8a52178407c801b071e4aa48cd8d33176a2bc4676438f8a521b3c29a80f908a6006c126882d0bc2093428e8c3b1a661b3c0ae838f0cfe1b4c37283790b5a284c2aa884a8a5303e4803801b0bc2148628e86cf187601cc33f9077071e058c676438f803200cc7ef42b582a205545f0411d8a5205f4549906e81f303e46e180f9003a1b3c182853500364e746ea40f98c2e03e408e8da102be4af43f78df91e6d047600e86cf0a6a185c29080f90036047415a838f0d62171c22b86f504a220b450785e30c7233022e3c0f90c2e00743678535023a006c15a838f0d6214842e386e9078a197460445c7871e1ac429085e30b8d18be04a8bf30e61171e604815d0b8e1a6a1c7c01b1b160e3c61691a30e6e3bdc798438f80361bd43398cde856b14843678d7b1b62178c1e286b10dd1047600e86cf0a6a185c29080f90036093431782b50d6236c41c78c2d08ae466c37a811c871f1ac4290803502ba39146478275175244b47ef87370dae19da15ac6cf0dd2283c1db8e6507660e3c74682b48c5f093430b852101f218bc31b845723361bd408e86b1245e050c1fd8a6f0d371ff49ef411d8516186400d8b111752337c0ad9379023a1fd43f784290a8e37f42c090af094a47c464746378c5e185c07c8637185219765f9935c8c6f006c31b8521185a00d40ae865d191e09d45d4912d1fbe1cdc37586779dee422a32ec18325de458a31bc5210d621b4c6168035242518be00e86170a4203e400d8db10d6218bc37a8e4f19a118be00d86cf0a6a306c0ae8db10d62148436785790c5e09d45cd865d225a3f7c39886eb0f42224c1d4888e8c5f31fc0c1826b1c39185e00e80f91a4115fe76a86c50cee11421f9c01b1a6503e607c85ed0a3a007436783bf8a6a24e21b8c01b1b290c46416927481f30074367853501f2046e28e893881f30074367853506e2147400d85e10236022c18883bf1822342c22b83f31aee0fd492c868b13e2399407c862f0d4e117c33743f388ae094437a886519921d445c943bf8bc214741df8275014e18dc1f993b5049e4c3c47843f38a3a0efc36791ed0afe1f742a38ef30d36115c1278617105a107c9b183f3075d1a6e7698c188c6f09d4053851d049a18dc9da84570dea1a6c9174637849a1474367857f0a8e16b47328c3b245e0dec1d743bf97e2115c127861f0146010c0a18a7919590c462f0851d0d9e308c68d8d8308ae466c127861f1742028c416804302860ebc66b887b14de0edc0858f448237178428e86370236304463b8d0b03060efc1888d76877f1bd477c8cc882371784367811b07f6178428e86a10dba1b0c8cd8bd11832) (q (ReplayFast.packedGroup 6 0x3df4211450180b6365c29983b507ca03241e684cd0a2e13462688d7e89fb16649ac44f58a2e13467558cc4899b049c0b581c6876b016c1da80c888f3193c21243b5876a361a20cc42b1ead0f3602d8d868567100415943b59aee303411a83938a2e1062178c56113090b76017877e853f098c82641df82fe2d1208cc0b316a1043e2a693d721b1002e48c881500164f2202dc05b021e04646dd40ef84c603ba08cc0b3021e016c06481df05ba046414f8b5317ea3b1214fc5171a62060c5ff8bb28233043c93580c900b6043c58481df05ba0e4c21b805d076a3bcc6ef811919d64de469841198a2e2c8c69881191ade37748a0846e8233060c724843700ba11744fc8ec32196080c3b582f1064e3c946d2816f053e12b408c43b58fba1ff49208d311ade5174a3343939ece0e4a1d0c0011c2d0e4e61c8f1708ee34c216ec0c903be02cc08782dd192e01e45d942dd9ebe03240ef810f0a2e30e47558f6919d5077e6e4810f8192133402d8dad021e02cc16e410f80b636b4059810f01923d7c6458d2103063e6c2e641618e7e02ba087c4d1021d04fe22e90ca821f016c6d680b3076a30a202dc10f0616043c022845501121404064805b086629c43c692050c7a12140b081df22e2377c675829902b604fc64b41df8192016c0878433240a12147c581431e4105860878433240a12443c6863d008a115404485011612016c06481611ade2c8c6ef845d13f2161414c8fa90a76243a0b0cddf0a6608141c98a30821f140461c805b021e058421a805d0a022c2406483a11ade45c46ef845d1d86057424d8d49192e10d402e8ec3093627e422e85170082006415490510066077c3988fdf09fa14143f3867f0cbe0c9c99443a18a2e010449c84791fa5043e0b0805b0a022c24064810f18710a7e02e8ec316021294218410f886a01740878d6f1646377c22e8ec31d7e15944fc8533094a12ac1ec906d086219fc6d28ed102ce4ac2087c51708de2be492187dd0fb61ccc3f38ed11b4a01a40988d73034614cc1f289ed12a61d5c087831509f21c8c3da914e81d700a407541618a020a7c6d283a118722ecc64b81611da10e86280805b053e36942c18b0901920f341d0883d22e205ec61c815d1e16395c76843cda69a36941e68d6f1872377c5d9823d02ce00a47ef8e910cfe10a48f889f9095616421e6c46f0fba1ccc6d28ed118710a7e28080c9053e30e45d98c97054300a4150429f8b061404064805b053e0e848b88c3917660efe896912f04ee1cc21d0c46f0fb610cc38c429fa69a016c2808b0901920a7c6b78c391bbe0e841e68cea87430f9472184290a660efa14fc05b0192160c23787db0fce1f8c41487950fba1e0c2808b0908660a7a1c9ce1b17650a7e3a9856126e647c424d81a3269a0d1c26084f709ea0974357829f044e30fc620844f0a6647ba14fc3a1053e4a441c987af10b21acc334902c8b07016c28b80c88aff07d49164529800e1d2a234c78d23f2121421484688a431f8c920450180b6134606484cd8bd621fc265c5730e95131e77f8bcc898b23948e644c1a3e249ec6f1440d881a1504a1c915e897f05ac75a43bfa7820efa258c517127111f610288c888f313048a8843f1f4d016e02d8dc8879b117421985330a86125409389f908861354407865f07990b765d28e6319150a669a6829905b910c634b906c877f113c836405b877e016c2188dcd25a235e45d28c291e1a1cc46fe801904765054102843308f2096c46444798a662e945838b0307ca41b42278c8b259a26e2227d1f12472129434b4431877e160a20fc20511b90efe1df805a8833059c54743bfa5a230a473583b584da322a0e9c607122d016e02d81d308aa022406484330a861e3490284931b9a2c0c5838d21174a336c16e810b02b6322c02690a685bb117c03191f10ea603ec25684b10a760b7484c405b83a6016c0f18d78861711547d38f071eee38f20f1c455086a01145808f6a80c310e49148f8b008a022402b8f1310de38448d081e301c2018202dc1d3245201a404484010872082c110830b098a12bc25f886b010a2a7c02d8202871f060c9b441d38192074c6148583048235e46908ba508ba00a478687390e621c746fe90af1916018c71b825d218a003c86741d3985210d402080c90482074c69082e902ba146c94984850e721cdc20b8e2509d216342a38019006632da0e9c38f090a090424a83b51a4e329c0b18f8323821cdc28a8e2509d6462433f8da11fa623d445b84c503a50ed61c7848504820ba4064438f886a010420b8547048234841bfd1e725250ba60ae851b05d10c16182893886cb01047d38417087e3df475f430b925623d44a284310f9a16d432c86530cae18744a0830b12120dfc4a340c99b1a374c06482051b8617ac5d5911b11b903261b28f5f01910de61bc8db48193374c1c7843707f2370c2f583651bae36d458a8c31003214cc704824112f227146ea80c904b619fc1f2906c871f0d947af8dd31862358c1bb43659ba60d946e18db501660e3a1d8c4330f1a48143a9853b1f510d961b284551b8617ac69483b1175610cc2a19205063a338c0858939098222821d8cd63071f324418e8efe86cb0d946e943799c122e421bbc26d19210d966e185eb1a524b54618431d8a4a34a2188c26315850b7633784ad0e1219d423c845083a7) (ReplayFast.packedGroup 6 0xfec1858c8f14fa318a185c01b009e176411390bf23ca1ce43ca8dcb04c60a740f78e492861034e02785fb009e17fc10482031852013c2ec80d31b59080e02e84371d86194425589f907b214cc252845d08462c04098869715de197c101808481a730046d091e50e7220746e480739c12503a027c37701a6114c78385530aaa0c2c1ae804f00e6006c20e90bf22b6044c2408c0b2486330a1aec07306ee034c2298f070aa6155400d804f083a358c1858041217e0d748ad81130dbe07bc61883a104c61bc463243a19c664a3465a407381a6013c85f807286ef034c02790bf003901ce0398dc281a74034069435183123f248c1919481a73d7c1bb8d9306ee0eec1d0804f0bce1b3c1a880d318d90d4660390bf1afa0d4423787dd0fb61ccc6fe89f70122000481143bb86ee30341d08035009e179c85f8d8d0a3a08d4a19437786ee0e8402785ed077630846aa90bf077e36da1ddc377077630e21dfc51d15f10eee1d08377009e42fc2f6936b006a50cc1bcc51d1ba50dde1bc8377183d0de61d08377009e09b42f690bf077637dc1bc802715d90eee6308c8100662bb21bbc37705d60e8402790bf18621474263437787420bac027803515da42fc1bb43a3806a2f8a1d0cd871ebe0e841d1909519190e8e1d083a304823da402783bb0166412c2618cd10d0e215a1ddcc7f188e4f4482d86871f323e0a1d1d0b717950e866e4804f04da306c1fd85e90d0e435c40a93e4873f179464c4389989a3e5c63e42c598923e5c43683e518f508f61ee83d10611078e0aa879f0006515a010c42100420e52087c03b021d060663f80511b61013e85f804e81df11342518584809f3d7c02740d7866e0f3a041c0c10f4901461318579044e035c41c873f0741013e0648131009e010422984391cd63f6c728848501de365c61e801b1b9a020c0f78de100a232f2077c01b087204c42998b1f008239449dc85550aa6511c229808300ba379c2129267095e11242258def0c361a542d8934f0e2501462f28af925ba0b12027c04f187a10dc0648d9700360b0400d8dbf1bc2247c64d404f8192013c60680510a66006c1d18c3b186217945e6851701dd013e064804f1afe01447b484f51b19013e06480510a6610dc00d81e307ca1a7c389870f0cb6197c3578ffb1ed2060416082830286013c6de89c90bca23fa027d1630e7220a4027823d1ba9013e8b1873910521cc4027823d8bca4e1a0f1c0c900a214cc00d83a30192006c0f18dbd1b6a179425841e3803600d47b481b50bca078c6d1823d23ca3eb46488ce30e621cd413192571cee12346fe874d015a07a60048e7101b9078e01a85e51f5a145c98941b59baa3dc46764051886e006c0288d8b1af630246c283fb1ed23304160857927fa31ba028cc291b5a14cc21b801b036a0f9434f87130e1e196c32f8ffb1ed206040a182c1006a014404741b5803636847b481b50746006c6e58e7b00d208f401a80950e6e38943988dfd07f6370c5828cdb19163de43d090252386123470b90c90aea10bc275800909e21f1c34784750e49072e78c8bdc83030b8c1c4413f82d64612064c05b1b2603240e583b1073d032602d8c73073e072c064805b03d206042199205090a1e342a38d0708e2078c7c5820b0286088485084e7031a01343f7813f1725078e1cf81cb0192016c2199205090a0eec0ad8f2103c635b21ddc4550a8633120c0c39f03d2072c02d80c91a0631bc0c1851b08aa10cc2a19205198212140ad84e71e6a1fbc00690cb030211746c543b589360a621cfc05b0b260e7a09ac05d086e01fc09a845d05322c042729151094a0f4c218439f8192016c0f48d871a0e0e7c1da8c6d12e238e400684ca876b0fec28b93711b290e7e28b839f1afe4fac0c18bff171d0e7e14c849b1afe4fac1fd8365830615cc877429980ba51b20c0cc6f0c261d1c84880ae80ab146c91380550fde15b45c040558306489c0af87ef0ff237f43f38b810ee6419c0c080af09f215c40d8805522b20e7c1dd41e98396016c6cb80c9053207a2173cc731b2a3e1400c42998c32361c17380450866481404484550f1a124c14c8491090a151c28b853306ca35dc0b683e50a264f04110818d1b2a3ea41b3c7b91e1d0d9634893c7019e1fba173c30b171d033e6fe80ce83d3032402d81e91afe361c17383fb16b50b9e2158b8e83d33d7c0e5c05b181a0b9c06483cd00b6072c23881e90866341c1b2883d23e205ec24d890b0ffa42cc5c741e983d20d9405983bf17110d965c780eb18e507a66808a99152e2da40598035085617cc1b38c508397032402d8d97076a0f34173861909a202cc2c9847103d20d9421b87530ac201a46628d0714ba2b7456c8ea30062470474780190e760bbc2478489085a1a042ca858d0f8e072c39243658a52490c65041e9886e47c42558753269a3f6c24a8e4908863a740f483651bce113c4078203033e0f7c65f4593816635fa294c15d0a3e4b4c98992730b2614a2268cf6709a23f4c2388107198a341ca2a8c7289a33d9c23884d08b2348dc1d691448a0315cc29491ac86cf0d9c74a42e780b6303402d8d970a6603241e683b50a02160c21984011b2e0f9429981a3068e186428b8d971272247449482e70f661f242168029198a35b40b186ab20d9160e219816b0a86011c09384951d6a10fc20b84d5003e)))) (q (q (ReplayFast.packedGroup 6 0x183c22a809c889f183c0a880c10a22113c69684818866483c3c684759f3e019c7fb444f81820544288860f1a522aa4140444988923262226c5250056042c2199205090a4e2c84690688893112422a85431891112e081938a8893112462b4281886648143c6845501123e7c2c38280889318645788455011229cc64884331f3e161c216c78d05024812212c4550036150c65543dd88aa006c2a18c4a87a734cc1cdc01b1a6108066ee8b2903f63752086cc590036316a050cc990036325a04ec5431951021e0438b9e812f0f1c8f84087812e021c30c810d0142080404e8d9d066e0a9c6aa8a2920aa187c6588017226a03049a18d511c02145c54a81b711150a9e2bc8f4f04561c7421d87a2813b15e405082010bba0e6c0a1810902a2351c8a98ccb039208bc12e80431f260274153887e873704246a381c9045e454c12e93a71f261e1c008876515ad0806364924d049605b40908017014610fc6dd85791c6e09742ee820107ba08bc9d3871d1c561f8c40a859f09c248da100c5dd0af238dc12e839b039208bc100439ba2464d0c55b8d510a8a145c41386b115c63562100c8811f250286050820107a628a482a8143073606bc6ce439b98f231841cd8c4487a7321416bc1af1b49080605085dd040201347fa826b0e7e452c74588fd07490286364824b02da04846dd82d707a6013405083dd82a232c21e9c15118890b5e2b68863114e08bc63090f71fe9043604b8087021a0b5c1e98d0d0722042468c43d3907a05ec8a982710af2117c03185b70242268c6528f6f1f921f6c3b38829078e47c417b8427085234647fb913d0af634721e3c45f00c612ac2538a0485af0b5c80e839126fa369441e8579066e05ec19e88731fd204f21c8c24f08ae187c051804302e50cce2ee91da85af04844d185790a4a20f40bd8f6f05ad04360868d16835f15e47fa873f0ec21f3c008924a821b021c04b8333203a0f4c2928c83009a426c0be8fa520e61cfc53481b11f8a06bc2f080111de604343e7938b09d20f1c2bb8625069e1eda199c3d30a4a092c1c886f502de3214026909b02fa052c39f8a6903623f1477983b706650e466418cd5060f01349c240a1845e0f2204bcb9f1b7a028400c8087012e0e44641804d060e05b40908cd502a2218c88743918722345c04b83d38c1e320a1e6c3371cbd0e460508dbc860f04246ce42d78ed61092100cc79021308cc8c840a1803636ea04bd2711b79021e60f8b9f010e025c050820118c2351c0b3911e8143025c043801922a60554183825d1c063db204bc0870212028400c8dbd1b7600a447691450e621ccc6fe87dd06fa025c6ce815519060e4c0268de91b6a4fd483141098892021e5cf808702120064100c85b19050426043810907a636f2084c087014229ec77287330fba1ce438e87311b7a00646dd837d1bfa15cc9d38c831a2e36fc12e804d0bea02ac0bd8533040236d428b887b0f41021e08482d7202e00a4292810902ba44b439887e7225e021c2db83911b750c3689687371dee1ce438e877b02ba00a42bc822d03923ec44a7825d1bc605ec0d88e05035e01b474c830d03b10e46214875300c64c5c1e88db504e2130216bcab10e661f744058d17079a36fc1f0826f8a661332084c0a11b7a36ec13c83dd225a1cdc77b815d0a4a029c2168de3019a05ec0d881af021a042489687330fba1ce438e877b00520d1c00c8af715f60df412381c9274e09bc1c881e10f660b5c74c43dd8896006c12683dd1a36355c0b58155045a229a225cd171b8249c41ee8d5702d645140aa886321f9112601492710cc2367a217c5dd06250f361e68cd4885b14946f1817b084b381466a441b899212dc8f843dd879a335a1e9c01b1906183c6dd43d186e63fdc2bd43cf8a4a042c78883b722da1ccc3ee87350e561cc46fe8031009a37a4037928104ba3f0a1e6d3b110790efe70483f9118d0c160c0853506090eee2ef837504c6207c3cb8f2e87431a448c390d886bb057c28d81831e063bb2101c51708d101ce070802480a34034027c07300a2013c7af8c0c809f013c0288d7e809f013c2ec805106ba0e841018c73003211146ca43a19aee00d41d04203809e080c0c043a182ce4c4c85f85171b190d760288d8684b7098464c40d399da40f46ea40519ebe0144039c04f22a601cc00d835c80e717ec2e58f6280a3013c069807300a22f2412d8c2304c6176485f8a5118390b8692086a50fb5096e069807300a22f2400d8c21217e24cc60e405181a601cc02785d905c2096c03980511b790b867b48c4522da1ccc85f87dd2482320212dc0730036034c7b48dbb05c22b3428b90bf1b6901ce069807304b6006c02785d907f642fc61d863118610dde291849c84b7013c2fd807301a6013c8e7818107f242fc299820304b626c44df8517186107a61bb8c4880e7034c7b480730036013c2ec81e9189242fc1bbd2430a2e32420f4d0bf006a00648288af90e621cd428b8dfd0e9a37546718e1725ba058c829848d03d101ce02785fb0302176403982038412080a039c9b123ca42fc39c8733103a1f749208da300e6374a069cf5f01a50c2e35885c4830317fc00d85fc81a7034c00d830b06ba306c00d81808617034c00d830b06bb04c4027843722a647c43a98f67010a1e3c8b084a50bfa197c302853308350c2e61480d30036) (ReplayFast.packedGroup 6 0x18640ec81e90bba085405581ea842b177402284550b6e027c0a18433040248142428f21042907a6142824b0a26050c95481e9009a10cc9028485050e34c49c28cea850f0134088828721424e146714287995203042888d28850b07a416b8433240a12140268045022229b40a181eb214208560d78da283d7013400c91791a1d07a63ce900705ad07660ec81e9042a00a40f582850bba10bc9b28c52850b07a40ec821503d600a4219928b18f6325c83c817910c63ffa0f5c1d903d207ac10a42778eb641dc7674215842a2f045e3827706662f3a13bcbc71782057c219907902f22efc5e1810b1ee507a60ec81e9179a08560d78c1483d3076430c81eb0b6e08040148c7b02ce3db439c87330e3a1f744058c9b003232441f685330a2e0bbc3d88fff069e223a0ecc1d903d2079c5e685dd01562fb20f4c1d903d22f3430c84331872044483c8203809a2fb46188d5317b907a60ec802903d607a49b28c5683d316dc9bf8c97265e1ab419f41d983d20762100c43308b6483c253852f1f3e2acc00b80671fee15a420a861108823d8428581950d8e4eec08f8eba83d310cc2ee81e903cf17742b68029046a46b475b85db0e721cc4399868d0d0220a438e87dd0c8a4bfc92090d700260ffc1fe821925fa1f5c3ea826710ba204c35a85630b81076630c81d88223114c219811083b310cc0ec81e703d32f342bc8ff504d61d146fe88290fb6170c92085611f3e30c20f3c3e10bb2178461e8c390a661a7c83b824d0e261c3c142838683b310cc0ec845320ee079c0f581e9022232420f4c4ef03d107ae42d801883cf093422983e10b6e176400c885b045a4dfc539853320fa1a7c7f081e70e261c3c325838683b307647fa8c9683b30a1c39f41178bba145c6f9820281fb0a9c00c40aba5021f6c6fe8ff4802b021c00a80fd022e02ac699912d258e375439987dd0e621f9c0694117886630ec039c75300c6022c22a8045240a027c0f58073107903f6938801481c31a1c2f3927281ab145c39887330fce1f7471684c08157186493880ab022e484452680e101aa30d2070d15304e220f4908845f00c6022c22a80450cce3e2c011802501fa03842138ff723f1035641e817b22a609c4908845f00c6022c06a810917c2306409282db02d625d407484ad23e2103421341d78212443c66741178156484408b8c35200e376208bc11704161e748038667044236946b88cf1031710ec2d74117907a05ec61f85c701ab145c563849b06b5034e28b885e815700649088dd51562145c39882770429028628b84f6802b021c00a81d70142035461d80d3005201342198019228a091c398938d1bfa3784055853302f6450c6ea920f1f3e3d8400b80671fee165a069c0d31875044622d8ab303f5034e30c8ddd1386114c77287311bf2034c277820081a741dc06940d583ae035414880290036186408885f507da14cc9e083cd0866374c836867f05de058c0b38ceb0b063692088c029003601340d18619043a2c8458e80191bbe374c291867d045a0724772943310761cc42ec825d04d209946fe80ab03160b0c77287350e561ce43bd802900de076418782ed0e46044408b8210858736941f08fc0852303540eb8619043a10cc014804d069a17d41f6853320da19fc0268019228a1cc46fe80ab1bd21cdc71287390e3a20740148247271a068c2b98e410586450c9ac818521ae2c5c233888d052240a21a6c019048e4e348a18dd6843b11841e684331565035600d81d7002a035461c861906a215cc29983ed0bea006c219906d1862006433f822f043a160c1a6421d8032072428b8259182a220c4db843d0fb238943c5821d23290d461bb8573003230f4117898c869b2f740a88350843b0d3410e40d58036075c00a861901aa297c1e640d5809a075c00a86190a5e0f3c06a85230bce11bc3ed8dfd015605eca0983cc879f14bc2fa83ed27820f3206aca610799028604381d7002a028464c8bcd0052186422e843315660f34648851702aa0bbc8fb93130bb219fc64d83ed01a90f3621989f908ba14bc2538f9f01ea159408f86c11c1d075e00a861903ae02841e983cd079e03ac6ee845304010f3e0268c3f08a641dc5f0810b0e0a08021e6c04d079a00a483243cd803630e20ebc1d7079a183c69943cd802a075c1e682bb0c1e00a402683cf195234d42a18573046a110c41c825d228647fa1e7c23527190f36015804d0576058c8b683cf20c647dc398817b1bfa37a412e8d3508fe0df60c48d288577183c5f641d79932075c00a8bcd15621cdc712823518ae149415d93f718f50aee55887330fba0df439b8e250e721c7440e8155005214949c58fdf090a00646248c9b008e17d41f18573274e3b1c12e859512060aea1b3c3cd1dd5075e00a8151019a05c44318bcd21fa45b204ec22f1785005630c8455008a0274803820b1c7649341108f8b0286075c6d282a3009a00540e98cf0802b074c00a8d708547312c634802b0182492c21d82d30ece1d8c151871683af082c1108045249a401c0e991911b4d074e22e8455011210cc3c692051566074c31e8fa905020d9a04ec619013a11241ee842503ae34da1eec52507ba510484d84290e7e48cc90243dd87ba327483b8c4c889311540a880c1089a043428884491a6e2abc0fd8d2c8893006c55682811a55027630c8449089e)) (q (ReplayFast.packedGroup 6 0x1408181df16762d445d98201033e2eaa100c517031245dc0f187ef09f9077e30c800502062cec1008b53043a077a100c19f04022eac10ed2410fba1ccc2804201833e2eb492091770fb507ee12483931755077e5a7819f843a0802081c01b17690016002861903be1e7412592a90a26050c0fd810305ae17745b98b5316ca067c9c242d78c32040c16b846f0fba3bcc17d844b16890bee30c82d708de1f6c6fe920f00964bc2081c1030bba2dcc5a98b65175a49842de4103842e040a0fdc1110496144c0a1879d03f62d42081c46f0fba3bcc08184e685af149416b8a2f08663e7c26c842c85df4bcc7d28b6a84ef2d4c7d28b7283bf0014803827703bd0b5e22d851505a23b7424c84331f3e1ae421642778b6e12020efc1df16922d3c5a9869102ae177493941df808a11541058221013e050c13b851703be17746d282a7170509de6d191911759077e23784690fba151c3c1818d03be2e0a10acb9723aa00620fdc217175602943ed87ef09ce3e0496441df83be040c79041dfa3aa368a052cdfd16e22eac003c183014a2e02002c619167600140ef90e5000e14948f48b44800f0554989846f0002001c3ed8dfd25e2474c5a941df8222001410b815505ae2ecc83b81fa815706240ef4005815600140fd42118a2e2eaa0fdc01916a200cc89d808f029a1cc20f4c2d71765001621990790b0614540028b530b222d1a002c0051706079e2bc82fa839315b4135822f03923e4c0068fbe833f012c907414d9bfa09ac94b90328157067c7d68177015609dc0fd85dd029a2dcc1818b5302fa3b2a0a6c111015609dc0cf81771f5a06744518e4b22da1ccc17740ab833e3eb42db8b3b03ce17740a68b531b4a02ac0f4414d8b6e08040a682ff16923ca45ae41e78b6e079c18192430422145c758821486072d947588b5c83cf16dc0f3820105ff05346d142fd854e2cc2177cbab16e216f45a841fb83f60bbc7588b6b21ce2d72177cb7321ce2d920fdc8b70bee0b4492188b3145607ea13bc19f0eb605e44318b2d165e14944598277116e17847178b410a5a2ce213bcb33144607ec59e869111761c0435441fb88a617dc0fd8534842b08046d14211a2da1ccc3ee924103d308045d6414d8b6e07a42ec814d16c22d3c5bf916d0e721c748ea414d8866114c0a6851716c60844018848505de104433f924f0aaa2af41f6853305ca3fec1ab41e9829a079c5b08b4f24c62dfa0f3c51724864c4c0198b58833f067c0f481e7033e07a402385b70866150c24a907704ee10fc20b8b5316e60bf410a8bac85fb060ca2d905d000e38bc92041e996662cbc83b83331679067e0cf81e91d624a6c16b851719f6368a16bc5dd26e2001c98941e98bba2ccc348815724e633ec59c41e79d6200145a4419fa0ee2d4c59e8da502aa02ac67d8bac815747ec0c487310fde078c047919500020d6437b40a58b7e02ba00ac087002a02940558073886601ca0c3c83d08be018c045819e8157021c00a80a50c3202ac0f482d7202e061c21991f109364b1c41e817b03ce28e45f5923710aa028216bc619030e4b1c2db8a5d05da0c7416b85170a4a34aa16bcf6d0e661f7401485b705da4c4c2f0846b05ae34c2176c43323e212ac3a992c708be022c176883c85af0c3400c4187886647c424d87530ac24b1c22f8063269a16dc526934322a620f4179825d02f60a8c0c38ac31046209441487330ffe1f8c05092370a2a168c0a18f6d1861061e41e817b030e145c61981f319c9061e41e817b014e061c0aa8f6d061e1cc43f380d327290a8e8a9845f0116457c2a882d683d312540ec84330ea616dc023841723e212ac96381e883b3293409982fe833f076450240cb88be018c04591f1084e457c2ac85510c2a1ee422880cb081e00920c3cc33158e2f7a0b9c453242902ae0b9856d0bba4b1c41e817b0156061c3ad819f246e28e428380290625067e9cc87da830f05ec055843323e212ac3a992c70b6e011c24a8417033e0bf47fb40ab88661d4c96380630b6e29349a19153030e0f9c7008fc7022e368c0bb80aa830f177492087e30fb620a43f382f7093602820b9c5b702e60a8c41e817b0606061a18ecbef17be2bc4619430f8fba1f6c39987e71eda02846194187987233ac0c38d30860710cc8f884ab0ea64b1c22f808b05db067c17e85690a820b5e3dc8eb28587145c18e42a3886647c42558753258e16dc0238495082e07a629d81e9033e0bf42b441e988661d4c2db8047092a105c29d915f1bc5061e292810b030d07661818101084e15a42a0943882e7018c2db9211149a4d0c8a983e71c0210cc3a981171f5a05dc57180ab1b52368c24f880a822f10cc02384951c6a105a055c8ad11560d241a78efa814b076405580a50f3a4aa462b84330f1a481424285b7050a157c64840a58156076430c811703d2011422a84330a861e340b98547014a315c110852503190a461178018850f36941538c6883d3045c02284550a86036c0a18a6d18b2056c62540db88664814242878d08aa150c2db828518ae324484387f3003231ec624874d05a6042c06d4117808a11542db820b200e38ec110809f028607a42ee84330402328c34881171b4507a61518da4815718640ec81e90bba16dc055879d0496144c0a184330f1a48142428f21050a183c69442858866085623a920e8157) (q (ReplayFast.packedGroup 6 0x454c41e825d02f63c643c08cba834b10ac30580190c12369a068c1a50036034464b8001034a03440de842b06ae006c017842b08022fd420487bf0fbe29fc16292b3189d06f6068809f000206f462b8525024215cc11e8c7a837b010c215924d253103460d2801b013e000421581cb037a03440f8428799562b9c69541f19a624b9c67540d180360064026842b07f633ac06892b708d506f60de842b28820e6a0dec043005e006c2158e3b02d2493421f81d7080e121409380e7224203a400f80c70d520d7c458851506d62ffc2b3817b1de206f20e5c1a50002006c04f802f009a10ac20083fb1c1200641fc84091d2a142483f81cb0f7607dc0f88dfd058e129c79c80ad126a03c41ce864883af00bc21587bf0f7a1f7c9e18418834b027c00081a51932075c143835086af315c9738c4886a331243a88c56850f0a1c127845703ae010c5368143005e10ac1fd8c570a4a442c3ee87bd0812151c7798ea50f9d0a1e8898c9683af10ac0eb8c4924764aca0ebc3fb145204849b78286834b000404f81a503ae10aca208d32860710aca208d36860343b42ab873f057716ec05641d783ae00020e5c02f085615343c48e950e5e092c93c41a5805e10ac0d281d71bba093c51481ca83af04b400c41a5834a00620e5c72f037f402c67641a5a2260134017842b07f615343c4907f0f761efc39781071bfa1f7c1258f3923da05ec28a81bf02d2075a096c04d0349027e000809f025a10ac9388058825b000404f86190576006c0968c3908560fec5ad8c30825b006c61c90ff08ca09e49a693971bc64f742b38e5b094e05ec017842b17da072c8218525025a45fc24282a5187a29fc40b864685770c0404f801b18720aec5e643018002138c04f80010c32006c61c852f094e3ebc07a842b07f62f3452d811f274215cc8688f1f0aae1cfc1f08bdd1e7205ac41a421f8af2055c19b821f21e1027e04f80010c320c0c1cc8301085644bc699430188560e6489a830106674b246ea43318af2170a181c09f00020c0c61d842b066228e486e91ec86630fec88a8330860730ec04f800106660d44000842b0c3244d49a68063149a4d0c17a811321ba11b217ac2f305ea14cc32f830286a300bc2158c3f06a22fbc88587dd0f7a473c2044351a42243846194289901a0a2204fc0010856016461d80010856016400083fb013e0d36818873e869305ec08391f2867f1f6c8f643338002444c51d8c3a866348445f641dd86d2077218ec58907610c4e1159070861f09ac2ee92c522964d1c3ed4117965a045c59f430d80862c6a17bd1f10852502c17b43038bee3ff217fc2351d6d0bb6328847883d707ac69941138bb230c40898c3c813f30ec7fa8bcc8003000404f8b8e85cf151c2ce42d78bb21784064423d829608cc1b3409f813e00046bf409f8002027c06d8433258e1d4c11e801b22a6172c06486cf05ce0c1211ec0db086627e48f88753258e006c41e92d10c324d340bd84ab0936006c16b823d05d90bf60c085c90cbe4a8a176c01b22a6172c2e780c90a460cc425a83ae85af0b5c3fe80a11b190b9e0b98d9285af40046bb87331de63db46058c0f0a2e4fda150c1b9084d025e219809681c317ec06486cf0609036e21982c08197154471a92f4813f000404f80cb003618640e9409f8002032c070820b04420a8463b8c510a4a027c63a8fcf0319027e0658455008a027c0a1820b04a2036a150c0010196038410582a121560b5c7d28d0a85af08846c990e905cd0a86065820b04a2033a070c00118e6000407080cb0c32082c0cf82210bf60a846c78d910bb60322150c5fb044213bc0648d950bb6364a070c0cb008a4b8c067cd77035e3652065c0cb181a31cc014804d0ab6418c0be8d068197033c00d80cb09de145c0708029054231d40b9862085430a84070c4ef178a303c6a181732231033e06580e11562033c39840e189de2f140c48d430e7e37f43b087db1f9249045ea907701c105ce2ec85e7019103862ec8f3d0191032e30c819f1b19021e5998109167900160aa800480e7057c0708054802b04245cb40079bfa001a000c015010e00040398087002a05cc06542a38e661d849de912a83d32eac13c80d525ed05ce93880008197021c00a861900022ed496380cb05da045c0aa821703d1045e59e9017165d040e17e8b3281a71ccc3ee87310fce034c5d740cba42229348a9883d05ea05ec08181170196126c0b98b670fc22eba0b9d21122a6293417a8103022e032c24d883d02f609740b982a305ae050c17f84330ea6158456188290fc648da16bd211107a05ec5268103022e454c17a80cb093605cc151856d04ba10cc3a985611586208c41287ff01422ce411a90de85472eb43f08b6482e748441518abe822f12540ec4103907a05ec0818b3f173208c40848811177241dc5b34103907a05ec1f39211022e3eb40bb81730206177417f82d716662d7411a881085af1a4416b84e885ff2b8c5d842d78fee207447e4173a2a60bd40659153086604cc3a981c7095a05ca08bd1530866045c3a94103967a369494d80058af208c419b843b0755000630c80050002040c5da41df80362eca081c01b03a50006002810303be2cec16b8bb316e22d44292815d118a05f400081e30b323f7a16bc2d717650bee7d28b7085af2dc411a92d284033cac5c041df8c32) (ReplayFast.packedGroup 6 0x13a494087ef1bf21e8442685b927be2d3a055c19d114602ac5b7817d169d059e1d281fb1675032e0b38a390195059e51d916301aa2eb208ec21708d5035e0d2811d01ae2ef45aa8b750bce3e9206bc2d102ce17742b687dd05de3bcc745869101ae13b208ecda516e62ee45a9811d177506960ab814b16d5064e2f0919f05dd04761e0811c825b04b435488bb03262e643458bbc8327458c39987dd02cf202c1689237177504b609682fb16a104be2fb88b7025b119c91f4103967228ec5d64005804a001400a8bb281af100c2cd40cb967a0fec410846a800b027c01280010c32001451480cb01ae4bcc6d18b5d01bf145c83040d78c3e005c82a81431452093c00d858901e22ec406f80d72639037e06f868b09d2424c3f740f187da17dc88e82b903ca083c29985f707da4f049a1811f05ea486a065c09f000a187c00b80011452006c01280cb17322d742bc93170aad032e04f80250002187c00b93170c3e005c8918a29049e006c2c480cb01e23e5c98e40f181be359489e40df854e2e1a065c3ed0bee1adc88e4005804a2cec01286190002027c0658401007e009400d80051769033e5d787d324d1032e59d929b019600d400d8b9917e61cc499b80948197033c06580cf253600d400d8005175e3ecc19b82310a2e3a14871809526be47442a38bbd0e6219fc10985f70b4a3c8a067c01b019e040c59f40cfa26a0162065c0cb00b22cb48dd8b38819705540ab8b32813f00945c740798bf60322012c079013e00040128d07005e10ac20083fb22161f743de84091de61494a20814b0f9e45ac4b2402580f2037c04f8001004a11c4215801b23da1f6c0658bf3019d032e37a8d7723da1f740ab876100360fec3e78579066e36449938d0a804b006c03c80df013e00042158025019e032c078812f1eca04b467a412f825a32ba078cc5125ce310a067cd0b25ce3322065c06308c6115c00d842b094e109c0678d7704a2032c9df8de2819f10ac00d8f97019e32ba012c01b00f2037c04f800108561bd46bb802501e251040d78d0a81e331dc1538c5c804b1bd46bb801b019e351400d86f51aee055c1fd808908c61bd46bb804300c6129c2138559004a02fc87840cf854e365203cc0cf013e000407893e9009a10ac03c8ad115aa363c0b9856e81e3037c04f8001085628a45168d771f2e3312067c0df013e0004067812f0a5e13bc0d1802f08560fec30c84a71f5e03d49f4804d02ce365c0c08523201247b48948bff0fba1f6c3ef80f10f7a37f4163872b080e10240568e87090a25ac0f0839d06320b64324811f099e20dc4ee4167805e10ac1fd84b902f63ce439f8dfd0f7a1f3c3ed8d930812162c236412f805e10ac09781672156459c24681cb198d059e253852f005e10ac0b48127215611b48b387db090a37f407484cf1e7220dc0bd850f0df20702097c40107f625949b79096819f033c04f8370819f027c000842b01be4844017812f009a033c22b8cc51f2e12340a88d7722ce094418040cf8036027c37a80ce825f027c63940df813e037c0008c0d085644bc68340df813e303404f80df1b2e148c1a9800081bf027c60680df000210ac812809f198a0f9413740df8002027c06f812f003610ac0b38c1121c2302a0b3c09f1aee0004097842b02ce458c39987dd262104be09780df013e14c40c984630036018c25391530a1e109c35f8eb8825f037c04f8001056614c400d842b03a20f9426681a5025e21b4621412f88560fec026812f24da050c8b187311bfa1e8415d8d9483a310ac20081d1138e2f120e8c1a31aee006c21583fb009a40040eb8e7b204a458c39887331ff237f43d087dd03a22baa0ebc01b035e30420e8c0ad0b7611b206fc09f0002037c05982b281bf000404f842b0a62037c1f284cd034a40bc25381d1097205ec0f98cc483a310ac81281cba22633220d2c86d17a904be0e18349038d037e000809f016604bc017842b247a05dc0eb80df080d04be04f80010346100406681a5181e25945728ae1025d06960668001013e02cc21589af18e6303456e8ad90a1903fe02683fb03a103ce00d8c3a81a33c64673409f81a249c40d2809f01a2000430c80f303e2061c0f8842b01fe072c16240ff83e2117c044804301fd072e14381a1a1ba442a079c0d10c32027c00081a503e210ac0798ddd14520ccc3ee87bd037d03ce04f80d122a6186452683e700c64d0c41e934d000206940f8842b0396093c51490550d9238040db82f5076603cc6d18da9093e4b22079c02f085603cc94f924705ca18ec23d81a10696176428b9167091a33a20e5c0010c32027c06881a5005e29341f382f300c64d0c8a9845f269a07c421581cb068e05b408f91210b4617e41d993f90b4e25248b38921062e25120c3c457030d07c641e817b22a609c49a6842b226a118c044823d049604840f893dd1fee15048af8615058a115c91785b30b0211441c082ab09fe0cc429292e7047232ea198cf1919590b1667887511a6d07c69a6842b226a08f4090915304e2097423193dd0ac23fdc8af861503e2115c2c085d908da1f8c4148330847b118c1c88da5039635c469b822b1fe6149419f41cb81fa36920d2c0d124e206920dec573047903fe031883d078e2814213855901fd0406031845f107a2814080945901fd069604f80d100020694090842b0c16))))) (q (q (q (ReplayFast.packedGroup 6 0x19c0c3810d0dea012406540678046035c2148f9f24161954033810d000a027c024801b08020f445a8943f101504764268b4281af03c401180050dea043402480d6821b01245b8410380922ed2078c01b00922ed40248b3b002a0124068c0d1042217c455540d1806a1794091842905e23e7a024c0cf02060124012842b003603c437a8a2d04460342078c0cf01e1040e0678049004a006c1128da681a333fc9738cba8093034408180cf00920094215801b01e61bd40868c9914820b7480581f519750436215801b023a0492081c0d1019e0094081842b025a11b43f187db0f2a37f451a801b0b1231f4086857f18d504b6012801b024a013412f80ad0e7e1d840f5943d1b4d049600d839e820703c4012802f0856006c081846d22ce1f743ed84850ec237f40928a3507110496012804302d2049c07380bf146a006c9258c7c823b29040df4103804a10ac00d839f25820062078c04901e5034601780cf01a2040c07880490856006c8b3848d01e6045e37a8cec81e300942f685d9009210ac00d80f10a8e03cc12886f50b5a1a7c69c92e719e5040e06880cf009228b407940d181a2033c012801b085634cc292910b0fb61f943b98da71a66055c785817b1bc609748ee40f1805e10ac20487bf0fbe442c69940d1819e0124012842b0516018c22f801b01e628a490881b9084e20f424d817b01a2283405040cf804a10ac1fd85488093009402480a5044e033a069c02f0856034c23682dd0fb60a3495040d3851e0a5c39e8de8819f10ac772802f0e6237f439a872b019e440496f8de8819f006c64c4049804a01240698227005e10ac00d80ce81a710ac0918024819f43cc6ea40a58856048a024c0250516018c22f801b235500fe00d8dd4802b009459d8001004a027c00280230092029401f8b7100b210a401a83fb02ba468c9b287310e6e005471280cf08ba2eac86587a10ae62d4a067cbb9175e08045aa403f8002009404f8005004601240528b71000200d40248023013e00941fd821723461cc439987dd025a10a48f8849b007e033c0f48bb2819f000401280d3234500fe80b9365007e2eb2052cb3b019e2dc400d8035049a468c9b287310bb202945d7838316a902960528b50819f033c2148b710036085c5da91a30e6247c424d8063006a0fec9b2933b007f1f9c01f40cf87f6033c8d183ad0239033e00d8b7528060472024c023000a027c01280010092033c1fd80f103be2dc459d90fd234503c6214920b0caa012c0788b2f167a231408b40f187f600d450f87311bfa03c488681d081e32dd48e98b72819f012459d801b080200d45b8912b0e661f74067880b1769033e00d84290caa019c1e88f9e809301249f78b3a8093006c0248b2f03422cfa024c15522c6411439985470fba15ec168846a8047001404f802500021004011824b0d920fe45d980191c1208bc4794023804a00040118b3b00364fba011c005013e009400083fb0c32033c011812f085203c40248b2d167e2cf4135856d1f3e177480f40f1820601245968b3f167a09ac2ee8a50809328ec1cc8bb8804729345f3915304e24844081806308be022c2008459004603c421491f1024a01241ca412582d6049416d9181095a03a2078c03b25923a543ee854d0e66287c59e40cf8032000430c8025013e00140678bb5167611145a840cf849a1004045921108be018c0788167009200842149211176200ec0c982b5019d064e053846b271e127c5db4167949a0f842668e5910ea0762097c3fb00b22cfc9b78b3c825b28ec9f840d7a5ce2d8a00ac5dd0029032e5a880a516c63e445d54087a1de2eb201fcacf0f4100560eb8b52800b00540128005013e00040658217034a10041fd808701ae006c0e0812f007e006c0de8bb281af021c0d280d707f602ac0968da325e62e6471782ee825b093c1fd8337025a2ebc967856b032504b619b857921e24b3c3ec8009169e1d1c88640cb804a00140d2800107f6032c00d812f176604b429281bc825b001404f802500021004096412f96d648c45b940cb8002009404f8005002a021c0d28401019604b601f81ae81970fec05580cb16aa0cdca20817d08524e4c7e240cb87f643c42bc80090f9e1cfc8868b5081572d145ba8b6b04d615e47c6821e810f069483a839124e2021c29280ab037a2ee2055c52522620cdc2bc883d0ed61fbc8e8817b06c606c2043c10916e500560128005034a027c0008175002a02ac0d2808704f2006c0d284010196059c5d94087814e072c1fd808716662ce49da83370af24b3a043d1a30e6237e40438b991e6e2eba043cd112262368a00ac005004a027c00081e5034a05d44308401010e006c22c8587068622ac00a92af23461cdc71285250036428c9ac4015802a2dca043c175034a072c0f0812f025a021a097c1cb03c205d459d8525034a00d47ef812f249d07960008025000a07940f8801b2656508c04341f180362cbc51d8b7283cb072c99581e18a4a0784a118b3e83c30fec64f41cb965e2dd47f38b6a81af085c0e083fb01ae1b3c0e581d103c24dc40eb827683c32ebc5dc8b99148e290c02a41d78bba38bc5d641d196a6445c5aa41cb96e64dc45ba41c1834a433410b81af0d2246c20d7cb6b28824bca0c9c01b176a115c10b8b71032606bc2ec85f71f4a326a0d7c5b114de19fc39f87dd0ffa) (ReplayFast.packedGroup 6 0x1f604384330caa1e34025854700f9021e240805b144a289c1404083819e2892010c43300b6005400280010bd647c40109239147a2cec22a878d240a151c29b8e0b1f1e20742908baa8043016c0108b3a80b7016c0028001002a1624055406d89ae128a02dc015000a0004731805b00da0014641407d802a0014943800080db001400080150bd6386c00c802d1f9e01f2033d31f1b69016e02d8005000200542f580672422454c6da825d248215cc3ee874b0f063bba033c00500b6345c00a80050002006470d85eb07de09746f1817b0ae6001400080150bd64dd202dc31d002901260368894802b020c0338049002a017c04380c70036016c002800101962d545c2857d175e3b8c94140cb8036016c0028001008a4b945a880d1019649045bf40d1800a000411191bd24822eaa063c0490036017c00a8087000a00045a58ba1173a179404fd241029a1f6a043c11108b6006c002800116962e845bd85e5044626b41e491bd0ac2012c7ec91ea80cf017c00a8049010e084400d805b000a00040338b3f15f22e12033c01b000a000402d846f0fba1e0c033809e810f0444043409fa37a18b45a340498092020e00a8bb28093012400d8083002a021e0028b9e809300545d9801b000a000404f804880cf089c1118b3080b7001400085e51769012600d800500022cd45d080258cf2012200ac025010e019c00a80050002017c2198c9700b611745598281014a28d46fe87db2482374a02dc0050002009400a8067010e325c219878d05160a0c2fd8d6f050a016c12f8dd31bba22143414087800a000400a8067192e28d4063873e80cf0014000828b002a006c1418e1b040a232c12f825a80430114031845f011610cc5388020802b021c01283b1004a034404380050002019c05280d308661d4c2e580151871034604380050002019c06840d38516267412b8e1b040a262a068c28b0bf60324052837908de1f74063cc390e6640d2055c28b133a095c70d847c81070114041409f8516036a043c00500020a2c012801b01b5020e219907700c6117c045802080cf4b1c01240498bca035c0914025800a36ec0028001003648ac00c40238516386c20f40159ba6006406a9050800b012401280230156085c0418eff000a0054043802501562eac0118b71010610a40338bb508ba432c3f7937916c605bc3ed92810306027c1258049014e06740a591950b322562055c087004601240418025262e2dc402588c4810f020c0438a8b0091021e002809f004600540128b7125ce04845b140238092008c04180c7010e10a427780490046020c012933b00963572043c0ab0091005600a80870092009459d85eb004a00d49b28b70810f021c04180230092031e77f80250421021e043804908c2008c0128401015610a455989f90a5e129c32a91e3167603d403283a3147e047c75d83728157008c5458082809301240128bb2810f00940338bb4810701240128083004a027c043927116a1021e04380150046001404f802500ce01241fd8baf16ea2ee40908b670ae64dea043c025013e019c0028015010e49c40128b50810f2d549958063248a04840bd8f1916cd009601280490156021c03380c7085601348ef802f085617ac2f6830301a20a4c4da817b094e12e46ef40d1809a3a5c0568dfd0fb611ac69881a7286d02ae0128087009202ac063c42b014a23ba055c025010e10ac024806715162c242978a412442121420084a70156377407a8faf1646047c78b84cf02d2010c07380e9018e0c9418440ab9482488458e8b21187212340698898810f009404389510031029614585d90bda016a043c049004a0a2c9354067814a02ac03380a501a2021c2f2840105c24ddc08a40d180ce029404380ab0852033e32a8f9f0096158470b909f062102960248067051602cc0678b5080cf021c2ee80cf0046019c17d80a481570c3c04340a5819e16dc02483fb03a22d12043c049019e2eca033c02300ce027c0028121010e0f1c17b4087819e01241fd8b7316ca20f4031857925ce05ec21491f10caa126c043406780ce02ac0248015051602cc5968b3d014a2cbc2f28e23250102ae00a83fb006a02ac89b92188157012400a828b0166019c48f8b5280cf01240338024814b0124011806701a22cea041c28b0231019e4c7828b016602945e640498092006c081404981e202ac0418067009228b410b90dd155502ae055808300ce012407285e507f618c420083fb1b4604543358b4e81af10a415f87528157019c04180490516179405582171556424c3ed40ab80c6117c0788049003628a40dc883d0846109c0bd8429093611b43ee87db0f7a1f9c80580a116c1020e05580f101061bd403385e50092035c9728017004e1954214846d22ce1f743ed848d0ec237f408e8b568157020c07892e3004e005c37a80670bca012432a842908da459c3ee848d0f0618b45ac408380ce020c06b80aa81cb1794072846c815701242f2801b07f602ac94080e58fba462c06540d780ce482c22d8063094e109c2b084290bca11b486d87e28107019c0788049242214bc25380d708523e7c32a8561003e005c02580e50bca020c70b90db0e89020e5a48083168503960b4812701ca4a7c26940d780ce179423687dd0f06484414580490036032c10a925281972de48df8b4680cf03c400d80050046)) (q (ReplayFast.packedGroup 6 0x1546e98087263d017e02c800105160144063405980be0164033800105d6015464b806700aa000485f8e451ba5017e02c807300be0002039c07300ff019c00082eb00aa325a039c06700aa00049738429015600f402e90bf00fe374c08381831e81017e7b3805519d5016602a8d3100ce000417580cb00e60164214805500be13ec6e98f671ee233aa065c00101563d7c063c0551a6102ae02a8c3880e7015400080511a11019e02a80071b75015602a8a3b0156000403985eb000e42fc03380ab00aa469403940678e661f7403340ab818e01ca050c007190501ce003800100e609d42c94073800e01cc641409d800e35fa039c0551476001402a800700e6068c00c8033228a1ccc3ee8db521ea48dc6de845d28b501ce0038073000a000402e8055086e345c053808d000e000477e90a880e70154046800714f5016e125942880ab0274002805b00aa01cc0b980cf27564c7a04ec00500b60154067800100e601441758d071266315a039c0a100020bac00383f91c12033c039809d0196034409080ab18f5034606580ab1891032e68781211951027604e851f025102ae0c180aa813b037c62b407380020bac05080cf013a032c6548a8518922a24039409d813a0062067c0a11a5200041758c91000e06740be83be81973d9c000409d891a05941d0405580b6001c02a828b003208ec12b93a480ab303400082cf00b6473c00383f905d600141fd809d0bb217742f38c31279a30ec52d8a55179a29640658bed086e1174580829900aa060c4fc90cb093612ac2528c150fde43bc1f48697086216344fa84b7241a06a44aa40cb800a30c428b93cd00b6473c00383f90a6624da04ec05b000a0fec2658c3080b7001402d806100020cbc003809d018e147c80c8bf52449031e00080070516014468b405b800a018400082cf000e028406381731afa340498f832f0fb6016c63640c78142000401e800704ea031c2ec85dd0bce36f46da8af715f62bf468b8c831b7e015409a8d9c818f000413a80a1000e345c7d28c828157067446340a19ebe000204ec0071b6901860038c1e80b715cc5c040158cfe2bba003c00700023ddc003801b000209d40308c970002017421a80071d86126c22e805b00c2006c00a815d1a92020a00ac007002a01841cd4083a17e374a030c08300b600040cb8275000e006c11a900d0032315c0198573228a05748fb873919361c74030408380b600040cb8007003610d402e845d1d86403400c849b0066091c8a2938d0e721c742b980611a6a05746a4942c80c310d402e82ed1d86117402085f500c2020a049c17d2445020e1548ecd0031018635e84ab0105016e003801b00b649740308c38810720fc2824061800e000402d925d04ea017485f8299275e126c5f68bcd1862060c93280a1001a4fea02dc01500022304003801b1872000400a8275182a000485f8bed14aa29645e680731861008613a8060800f0004003811b0105001e003811b0001001e00a8021000a001c000805b1b3237640528d63263e3274043c7db03062bfa02dc00500420b5c002801501c200860028015000e008402d8d33000209d403480871caa121404993b3192608b4174409388ee3752043c15d00ba10d464e8dd908ee12147d3843f092e108202dc021000209d400a805b00fa315a041c015000e34c202dc021000209d4002801501da10d402e82ed00b6095472a8453090a01f4041937f0032324483e82e9048631ea041c15d26ca3c840198c6480fb079c00c405b8042000413a8005002a001c64b80191ba600cc16f85bc8043000402d8c3b0002016c00a8bed000a000402d801504ea001c61c8bcd000210d472a848520f230c452e8f4c802b40340004007802a00140038d33004208d40ae929325a61cc439b8e251baa080464c40218002016c61d40078002016c0028589000e4d04161899b0041016e21a878d1c7a4812003c005002a001c2c4805b0042145c51c8cf918aa43a47c2405b8442082c4cd4007802a00142ee92810fb614940108221041630c4003809c804300040c685471fa6017421a8a66802b358c0004005a17e0006000800500b62e7a000c07d0126020c000808700410006002800100420054120805b033e483c512825f009602b46ff8f8681071454041845d08662acc02d80ed05a2085c35d920f094e3e7c24c801708e61594220917481271454041845d08662acc4fc80050002008400a824100b617ac1458589258e47c43a99239042e2ec425584a50d9e032410485cb0b920f646f18ea10cbe0bf4386929b0cfe024c9568738810f0014000805b002a17ac136821d169d020e0558087018e020c03e80050002016c14580150b122ec43678078810710cc02d800500020054041819e818f021c21980ab00fa00840028001002a090402d85eb042e033c9698b44810f01f402d800500020a2c00a8589148a031c5ba819f010d031e0028001002a4b5c01040ab804202ac0aa801500420014000824101261ce438e87311dea474a055c05b000a000403e828b002a16249638087975e147403c407d800a000400a84c5004301f402d8021010e2ce45968005000224cc00a4087802a001400085eb010e002e219878d0a8e002a043c05b16a1002e12f800b1c1501f6010805b00fa2cb40028001002a3bfc02d802100fa2884292819f165d) (q (ReplayFast.packedGroup 6 0x47c835815109a6197c05586871c12111a147c48d1d0602ba146d3f30f750a260bb80c707f603040a881891fc63edc09d41ed8d7617d423085d503da09cc1f4865f1e950a1e32f84d4850b05f47a3427784da033a138c183271100f6086813f1476032c08683f90079073e0be837c807b00f409f405d86ca063201ec43713f22c040e78e0910fa0a6402e801d007a0e52137c67b232e1142136c5d90bd20322134c70701b5096e704810c827338ac6fe825f10a204e48e5425580a2027a126c0510229091e2b982fe8487398c6bf423d82d645ca11dc74d20d108e60ba8f43115908c60a585390fe20db2111c115059603e2049c17d05461db4049415982b2079210fd03f05ca19048fc421d829605f4546938a842f1f3c39f910c842b014408942138c5a0062107c62d010d07ae0f5820e842305ec0e4420f81b6401c081410181160402011c0690045080683b858283ff054c76441fd85e60be20fdcfb3037107e60338f8900c107ce0868a3b027d07c614188c283d7183404e4001800250520f4c0011ee9079e0008fd683cb000482741e18002404a0efc00113750766000933083af000458541d18002373a0e5c0011b9507060008b02837f000458241bd80022c320dcc0011b4106d60008c2c835f000461541a5800234920d0c001161d064e0008b36831b00045f44187800230ba0bbc00119b505ce0008aa0829b0004295413f8002372209ac001174d04c60008d5e825f00046e2412d80023742094c0011a4504960008cdc824700046c4411d800235ea08dc0011b1504660008c26822f000468f411580022e8a089c001173504460008dae821b00046d641058002344a081c00119a103f60008af481f3000466c40f38002337a078c00116bd03b60008bda81cb000467040e180022a0a06fc001194d036e0008cc081af00046d840d58002371a069c0011b0903460008d02819f00046c340cb80022e92063c0011b8502be0008d20815700046e640a580022c1a050c00116d9027e0008b8a813b00046a740878002356a033c0011a7901860008b7c80bf000467b4059800232ca02ac00117f5014e0008d60809f000455c403f80022aea012c001181100760008c28800f00046454005800201446814001803a015400d8025187600040028c9904ea014469980071b7a00fc8f28731217e10dc3f38dd523e2147c029403f803a015400d80251876001464c800104ea089c6ca4025803a015400d8001000a0cbc64c401d803a00fc012801d009e00d401f8001051601442f2800518ae3d9c85f8c4907e23242027c03f003a00140038025190500fe00e8001007e013c13a80511a0e42fc6888d8c809f00fc00e8005000e271c214804f00b20062027c005000242fc648804f003901660028001003a42fc648851700ba3bf4624822d10cd013e6888c56803b00741fd804f14fa0062029c49b2701013e02a8001009e00f48cd92e501fa35da027c00124fe00145e6401d800200741978060807f000400e8275013900760508005809e029400e8067000a000400c90510e621cdc6fe8ef7217e00fc28f8183015e0a540ae81b0800b007404f8053000a016402a80ab00ce006c08b806700be015400d801d00ce014c0028001010e031c72481ef030614941de82371e4a1dc43ca825f0535031e4018d4c810f007404f8053000a016403380550036333c00e80050306014c29281f8800b02ac002809f00ce007402a801b010e1bd4a298ce6810f014c002801d04be14940828da280a702ac00e8525000a027c043806700aa006c6c880531aee1bd43764053810e019c02a801b003a013c2ec8007000a03e46a28d910b1217bc418818315d61494592815f045646a47ac833714d209a437b81b1062a014a055c005013e021c033801d00aa006c0008c11186a3d9c02c8be0814b0154043806706e1021e04f801d010e01540028067003639146ea409f80ce015400d80071b79021e0008055233603cc033c04f003a17940338005013e021c1fd8e2f03ce34fa04fc005009e1794033801d00aa021c1fd8e2f1a7e302c04f86f5054e35da04fd4531985021e002804f0bca019c00e80071afa38bc03fc00d00e70044839406780fa000402a919b00ce0fec002804f003a38bc61840678002019c02a405f80aa006c6d3403f807e0152027cfa5003b007400080550036013c03e8f67217e06d2027c055000e006c00c81e71b79007600e804f00aa00045f6919b22ba017a027c0550036001c000804f233630ec00280550002001c027919b02263d6c0a1806107f62fcc61880190fde145c33591c3182a04fc5ee401d800a0074039807f010e1b4402f408780fe0fec02a801b1a0a33e453e8d2c80ff015400d80071a36027c68a4073800a0074000805523362fb200ec0a700aa001c000804f233610dc7b38f95003a0fec039807f010e30f4358857904d619b2043c0f300a901fe0008007009e07f409880552336006c2fb85331eb60a248c9817680e7001c000804f00aa466c618401d8002001c02784371f2a07f40ff8f6700aa466c053801b17f2308c60e85170af209ac0398c25003a1ac431582af055619b460988870d8a39941c3860305c501ce0008131000e013c02a801b0bee14cc14489ce80cf466c030405f87e6015602a807e80b31234a27405580be000485f8059014a) (ReplayFast.packedGroup 6 0x3bc2bc862d03f2018404e40cd801601f40d180ad81de033c131802f014e073c0ce81f08017033c056800b00ff02bc06780ef0ada098c03f400b81de250c2ef805126ee002c08940ad819e02b4077826300b201b42c78086815b03bc2b680cf04c6017c03fc07f021d01f609f810701de03d48cd80cd00fa09ac2bc80ad022602841fd810f82fa1f3c0b040ad8af209ac07a80cd00fa0134056873f0ec2043c37a812703ce496a093d3cf0209043e03e80af060e05da066c0cd020f029c017828301de09ac85f8001040a232a066d00701e901f607a806d80fa033c077852f00da03340dc816d0d920f8409081c3024a084402c40dd848a4d9a066c157005e14bc0668a291e5a05ec08480a8819b05dc036c06d00fa0b34297848d007203ac0dc8f97085203341f383d508b62acc9dd40cd80da14bc246803901d606e40a880c1019a068c27780dd038a041c06c87490e9a37e43f992b51f92376c2758185069e0d54345814d100a1fac27784a709421c844ec40dd80da14bc246803901d606e40a880c101de0fec0d184ef02f63be47e48fb50ec61d946fc87690e9a10f43f7861301ba15d4275862705a61a2c0a688050f5a153a075c151018205b41f081c3038e05ec083875e80fb00bc0e580eb00da0fec03e40eb85160144065407d869a3e22036c10d00fa01b400e80eb01ff1e7414440eb805e13bc07580f5027e401c0678f890e7e1e0c10940f580fa0072036c10d00da032a03ec02f00fa072a041c02f03a23e24131813521f6020a077c02f039503ae06a81a1033d039e00d81ca81c70fec30940c582c6120a054c1d102620cdc7848f4e8127177c40c4065834a0dd4094402d83ea00b4395877903b6287202ec227005240e491a8013201d00be00d813f00ca017401781c1033d01b6028819714ad01960328235018e06240f1806580ca0074017801b0125019602e8065005e0074333801b005e01b40dc80f503c21a44067826d0866328a036c05d00a200bc00d816d00da08240e9406d840a000413b896902a205da032c02f0592006c0e9801c80bb02bc03680650036017401780a9024605f40a384a71d960a8c092876d0a860db42209419025902a6054806504824a4c39c87310e3a097c2b98bd3043102a6032806d00ba00bc0be8ecb01b603fc2a191a71b2d0196057801b00ba00bc032809388663e7c90283850f190196053806d021e006c02e802f035e00940a5920f094e05f4032823101ce061c2a18441283101b605780eb00ba006c03681b9217e024c09a817d225a1cc46fc81fe812702340ba8f430372006c1248259114d01b6075802f00ba006c0ae806d03ae05f41518ecb0e7e1db40928433241e42fc2538f9f008e12542a1804b026a158420b8441015244b42a394190e721cc439b812d04ca07346fc8e250a4e50ac92d9359012606c406280c30d0a0c5419c406d80ba03ac017828b01c6049c296806d0d7617d41f190090e1e1a7434b80ef03da12a48e3412781fe02aa087d0bf00b903fe0ae85270d0e4b2c7ef87ef000637e4a1540eb803a00bc14580e300ba00bc2198461005e2acc14040e7832603b40b8810b112a228c744813680e3042c1e28f1080bb02bc063805d00e2060c00d80eb026a08d40f1407180ba00bc020843908ee1214209843f1c8e0a6202ec02f00ba350400e405d80ba080c057802f0866481424280690446350c39f8ef30a364e2a02ec02f086601740c980a1022a03c4902815b090a421c3f78df903b1017600d802f1602017422a8ac480bb0a6424d801b023206bc0c69265001a0172030c74717ad00f64548845117100be00d81f300e200bc073801d021a006c09f803d02d20144297801b00020fe41028e09133e259c26f806108161eec09c80ce81cf00f401780710a5e1184093828b0c3200740b4830d1c763cb48c081c708863b7c0c7819504e60ac418485670ba500be00d807101fe05bc017811104860852017c01b005e04fa05fc01b027d027e08a818925f500be01e816900860144093821d090a039c05f83fb013e0134017871f021d027e08a809f031204aa10ec061009a043c14690d8821f35740334061813e043c030416f80e203fc028801b004a06bc731819281ff006c01e8071024e00740218169249a44840dc86a9021204bc096818902ae0cdc345895f067a25f2038c10d003601c409f80af019e05f41fd812a81eb06e4519823f00cd01c6038801d027e03d40dc869107f2382407f85f5280103fe07a8e0907f206e42308341066e244a07ac121007901c600d807101ea34c407f8d2881eb01c4063813f215e4ea439f4071803600f405380f5051e01c40508135022a027c0c1838f037206740b7814b114501c601e85b7014e073c0ce8071025e04a409188030296146c0dc884f14d23d640b787ef036209c44ad938b241a0c541dc812d01921c0c37d848b12ba25844de864280e3073c1fd8071000a04ae2b9822904be3e6c7c9873f108101c606380710372078451b922680e3073c01e812b00860fec0b7851b0ae61f643b4814b043a01c409d428f827e00f40908289821206e207ac193023206340d783fb21a2060c3fe83b5121500f600d810d027e05dc1448461007a129c7d7828f0a5e03d4149900b0f82389424681511e3213ac0bd8687097202aa149c52f094e10a455986550382)))) (q (q (ReplayFast.packedGroup 6 0x1214003827500ce00cc0028495014e036a002c0cb000e09d4042800500cd02b61069338810b032c003801b05d6043404280210039029e068916c810b0214065800700360bac0868035092a05da042c0cb006a45b439a874d0e6e3894018848520d2449c0d38eca809f032c056804f000e09d40338035014e125404240a7865e001a042c085000d013e056804e810b0434175801b014d013e003827500ce0ef402c815b009e00fc1a381a3018205e402a88ad27aa001c13a80b50652088415683cb010a043421492da815b032c0038275068e02b406980e3011a094a071c007006a125408682eb00360a9c19781b481a7001c01a8495021a0baca02801d000e00d424a810d05d6501400d80d3000a057c80840d3800e00d424a810d01ce0baa056c0cb03460304056801c8183001c06080cd80420432060c1a30802027a056c0cb000e09d4056815f068e03040bc8253114d030601a8485000e015c65c8e75021a10a41b040ad845a08dc012409f821a027c0038177091a030484780cd0196406c3a7845f00c61d246fc8fc902f602f4056801b04f202ca056c42901590336246814b05d6006c96180d30369027e2db814b021a027c065800700260bac24292c3019a146c843817f0ff23be439d916301d9033604f80cb208e027c065810d029616dc0098485019a034e01c916301a33b2c8e08735034e08ea066c10d013e032c00382eb2586007204fc10d013e05dc6b5874f016310a4003920b018d027e058810c812315cc3be88fc80ff1624136403580fe001c0488013813e0074009807f013e00140aa9011039500160038275000a0474012811b02ba00d4116862e8027001c13a80cf013e0074029857900fe001c13a8051044e055406689830e721cc438e8e1500261e82066c105006a18ba058c48d02ed02b690580d4814f001c13a8051235e069406b81b5130600d43988df9000e09d402881a503fe3ecc79b817b04ba2a7406a409f800e09d404f80a705d615740dc80ad00ce46bc02940ad800e09d404f80ad0236029c175855d054e06e2056c09f0396029c316878b0af22f5a053c07f0219027e03f80070123006c175810c8107058c0f2407f800e010403f92291d3a10e42a384131ca210fc221809f010617542ec800704ea26742a380510122017c033813106fe0152048c00704ea267400e803301221ce440e82e7027d027e0038275133a027c00c803301221ce405380ce813f2674012809f00a9029e38e93910c5a074204fc1b5035e1a24706400b82b2002a041c05704ea09ec709407f8c9a001c34980410872104c21f88da80fb107400d813f0bd2033a005c14501d9001e00580068007287c00180332102021a039c6f5072101b675793e480c31d9c3b2871d0e6e1f0c8b7404d8bc60c2a01dc60d024900be1698018801b06e42998200801703d4077800d009a01b41fd800b145a0182005c073009a01b401d802f001a002c092807d091a04bc03f80eb0a2a418203fc06d009a0fec03080ee80e701b41fd804d001603bc090806080db00bc006806d14524a92036c00b001a0a2c077806d145a401c0f581b880db0134017800d01de0494088879d0c1a06e2026c02f001a002c036804d0262401c04e406d945204c2026c3fb00160034017804d037203bc02c806582ca4c1a026c6c9026100be00580ef0ada01340178401021206e4090806500b21e843dd825b1efd019602680ef0c261e2c4eb40618cd606e2026c3fb005f03bc00680ff00da029c04e8e6f03910036057800d01de018403e400d805e002c077800d01be03e40a5851b009a03c484d851100c218cc39f801100e6039422b824f00c90136017800d01be073c00580ef233614fc09281030ada2f5c3a387692856002413580b0801b073c077826b0af201347e487650e8602c40068284809b03bc13581cf1f921d943b4874300fe02c402680a080ff00bc00580ef233614fc09480e3020901ce092813504fe04ba017c00b005e04840dc402f805e057c057402f815e01fc084802f02fa0cdc0268fc4805f03bc2bc800b026a3a6c4608769005d0186030800d00e6018203fc0430016162437a919b14da06e40a1807f009a01f419b81cf1f8901fe07780a1066e05f403e826b013e00247e240658bee29ba017cbd70221002e017807d001600bc05680cf01de01f41268f891bea083a017c00b019e01fc0368e630499002e017800b09de03bc067829f0e861ffc0c492eb00f1002e07780cf053e033c077800b0dea043c0dc40618ada085c30980090ed250aa005c06500ce033406880610b1201f40698183001606e418980ee80cb01842c480cd001606e403280ef00be0d7403e808680cb002c0dc80ef23aa1c743a2810680c3002c0dc80cd019e019440a881b1bfa38940898061010604a2030c7fb01de098c2b686910776212406f81651ea237f4030411381de019440a8dfd1f1204d41dd80a080cb03bc017837500ca0d7403e812e819b03bc066826300a2002c0dc8113009a03c40368e690499044e077800b0372033470b810f8e7e1e0c2eb40cd801606e412a806d04d2034a030c7a109d2003427980b08017002c07780cf04c6033403080df00fa163c08b4061801603bc067826300c20494036858f025d01860b680cf04a2144c02880ef00c21cfc0fc81079c2e003453e40618f06) (q (ReplayFast.packedGroup 6 0xcc01b80ca806b000404b8d41021900a601980cb0052019c05d8eb6801f025c0864007801e00d4003407f801e01fa012c00f004902fe007899c80f3003c03c40bd801e09da05dc00f04d902e60078304816f003c064407d801e01f205ac27d000d02ce1d380068163003c2fe40ada58e001a054c00f0651028e07b8006813f1d4c003409da48a001a04dcee1000d026600782c1000d025e003800f016502567f780068123454c003408f836e001a045c0b9000d021e71b800680cb02f4003406388ca001a030c00f0245016e007818080af003c1fb404f801e033a024c057000d01160078204808702ec003403f816e001a01dc191000d008622f8006803f018c0034019801e0fd479f8238802f003c01092d08023095c007c0070022006473e817b1ea6007c00d800f002e06f451d82350076204407e81b9097e038200bc0070022006473e817b1ea6005c00f91570516186405c82750196003c014808d15e6047c01f8221008608f402880950e6237e476b8176808700fc00c801b001e023412c403f8032006c00780ad007e02fc00c403f800e006405c827504f20adc00380190bea1764008915701720a2c30c811f15e639f40bd8f53002e007c13a80cb001e00a40468811007606e411e805100ca039201dc153066e018409e4019800e00ec2bc800f011a00fc021805122a6097400c800704ea032c007802903a9010e0038011051618640b3403f800e06e48a9825d000e09d40658fb9001d00ee003915304ba09d4065800f005207ec0038011107a05ec1458619149a04cc1f3803b01e613340b582db016a03a201dc00f011a077c4084011815e00ec00d8011039500ee068809f001d00460088097000d004600880c7000e003c13a80cb005215e40a38086804f22cc04888948023001c007810d01a213bc13a80cb005239ec05880af002241140478ea70e721cc4314871d1bf206fc0e580190a9620f40bd8579045a3ec409e839704ce0cec243838b22d218040fb80c30edd00460a3800f8182003c2ec801d004e04fc00c803b024200440dc403b8a7e0434003854d0ae608bc2ce88151c560cd47d84027818204fc003801d001e1764145861904ea032c013803f002206e409083e102da49343ce8059002e027422f886d02a24d0c0fe8e370852047c0244027803a003c003822f269a019c2ec828b0c3200440dc8121049605b492680a3002e10fc7a9934303fa38dc7f7825d15c6168c9d388a706d61e0c0a88561104603e4072920101e500460ab82330025003e060801d0022003c92681b9027e009c7c5820b028608843488573066e241440f87f90b4219c42754027800e030400e8011001e49340dc813f04ea032c013803b000e06e434885730522117c7f988150fde037433280588077027408182450315009e060801d00220c34110800f249a06e409f80070d22055c71d843f066e3fcc3d387ef06de4fdc1db85150809003e00380110516186400b80450086003c1f0816d04960ae415e80a3087e02dc0bd8027037a049401d8110804f07bc12e8027007e016404e803ba7da145477c4027a74e1b343c38a910205003e00380171ea6010c0dc800f03a200ec098400f800e454c12e883d02f606e40218045004e0a442b9833704361e143c387790eca04f40a0814f001e01640818fd50a9a0772008c00701160044080804308be20f484181fd051618640318a63261228146f2927104ea081c2a085690c0a18443dc82e3068a114404d8099009e06e40f08f050335013e02d86a30719004600380a5051618642318ee1009e07f418480d1015206e4090824b07b614fc15e8321065a018c41e83c7216218143088011068a0a9442940a981a204240038129107a05240bd80a881a349c400340cd8836001a060c001003902d600384bd10e9027e046809e815b08b411a8130814f00a405640a1912a227c0d5889a813f001c09f90170395012615588af00922292048c1ad1159022e04580068113434c9f24087a6963f72042c4330ace136c08f828680e708d4032406b916624741bd893c80cf48440034025824600946cb802900fa01962b98ea880a305540f4404f83324d4201cc10b1e2100ce0198050806f01740e5402f849a00cc08a402d88c6001a009c337012100060008005145201cc0674001800a28a40578067009e01a41458337000e019c1a384570112081400088cf08be09ba002c01b0042019c0168177000a04340d2805f029e0fec01c8f4f05a608ac97687850e9a1de49cf806b090a004c050400582ee006c0108067000a027402983fb00c900160bb801b0042019c003860d000a035c08d83fb04ea16bc0654005806e0b4c1458051019607d4002853d0ee900b60d1809f0043001c0108067005e28a40429007019e115c0178fed0a8e41e4214801b00ce089400c802d0f0a084c0e5402f800e00848038067068e087c1028001119a00bc0bb4085809e0282033c067008a4b940dc4067837228b437a809f015d00d603182a0806709d400340118c2a485a002c22b2539000e02781b90196001c001855d05d60332001c0cb0006001485f8118800b000c0a58085036a032c01a8485210e423c3f780112065000e0a580cb006a121400280330006019c27340038fde1fe46fc873b0005019e042851b01aa40440434033a17e032a002c0cb006a) (ReplayFast.packedGroup 5 0x1c00286cf1386011a009c0131cca02c4981400b8046006c0038005009e1b3c01490b90a4e0f1400580190a6a22cc48e8179075201ac49f86d3017100660168171003222b41a38043004a0c7c19588a511520c6c45c4029800e008c0028011000e014403d40238012013c01481af015a00ac01a8023025100ae01480ad001206bc0b1801100ce04bc28c80c911e2023c45340298012013c343802b00c2090456480590ae600a2015c04f0bd20024003802b005e0634018808300e500be343804f0bd2056c2938003078a042c04481b280571a1c02785e90012019c064802b0a32215c028804c8057019c01781190056091a02ac05d0121014e367801b008d008e293807080230044367807d00b6008a026c04f035e04642f4806d1e010046008800180020022008c003009208840088067013a030c8fe80588023000c0278011003600cc08b81a5009a017a025c8fb0db61b8c36a88f711d61bfc47c403b810a00ec05a4047809e061c08c81b5009a0152021c0b300ad00960598042802f02cc1f580948013025c0868009002e02ba004c13f008e032406780bd004a018c04b810d009e000c70d807f000600ac0278009085201d43948e8b00ee382c2a3897b23f100260a5807f000600ac0279205090a014c394879100de0a74025800904ba0364032874902f637e409d4053800600ac03b9068808f000c065800301920344023804f0126072a023c003009e014c02385df04c200ac14e87910f261e0c3958f49218d03460018e1b009d033e00180cb821602f2064c291027d030e001818c801b019c0168895001a22b2040c0810c6a030a034c069026d0116034804481873f4406540818102032a060c439019500ce01980ca8083010406540498092032a042c063010900660d18018805300a402740238046013a05fc1a302b1014600380508043008407d40818092020203fc07f009d00be033802e817b001c0bb40ad800e0492054c00701f1024600380f280c3001c0764059800e037a023c00700b1010e1938056806b000c094401397ee0ecc021400d816602a2003c007012e043400680ad002500360068007004b025c056810c801b001c04b800d021a024405c86cf00f202dc2e58433013d00360038067001a004e05e813e801b00d400380c1001e12540238433082e151c05f803301960034772873923c204fa006c035000e030400780bf0066032c03081550026003401240c1806a0072003c035003a013c0609077021a006c00380c10133000c0574007804201a470d804526360244003822701321ce412e84bb09661e5414d889711b206b405740c1806a007400d80bb809e))) (q (ReplayFast.packedGroup 4 0x5c0058079016e016c1048021002a02f200fc00b00f2003c0248063016e0824043803f0082000c01980c102e60202004c00700120014008801f005a009a00fc009000e001400e801f009e002400d800300aa007c0018025014e031a012c01f0006013c1de81b90012004434f8e1b008a238453284dd019a2362008c00b0155002600580ab00160024016806300f10026008801f0346002400381708023002c0048027016e00ac00880250e061bec38080288057001c281801e8053002c00f804f0012000c1dc83c310c6225477388bd1176042c42180ad00c221641eb91370cc5004600f8003009e0ef400381a30022028c452806903ea197c191803c804f002c00f8003009e0ef400381a3076e026c296805102e2009c03480110646197c45288a905aa22e2012c01f076e02840d480268047006c004401f803e0086000801c803f008c05780bd0016019c00d80b700b60edc0128209002b14cc00f80a50866027c01d84850042005406240258036003a011c0bb015d006601b804e802700040c6401181460cb4034400b8d9e0044011800b00ce0064009804b00220064011801b0016009403386cf002623ec0148163114e23c40dd88eb0dae215a014c0910d6202a2009c01b00250096011800b00ce001c00280528033002c03380230036) (q (ReplayFast.packedGroup 2 0x19c0468011001305c400488ad000a026c0338007001a22541ef8068800b003c00d8007000a013c00a8003006601640d280c321723e0c39c871d0c5a017a00ac00f000e001400e800f00360062007c00b00f2008c00e8009001e007c05780bd018e146c01c400f801601e404580b7001e018c02d8209014a) (ReplayFast.packedGroup 1 0xb000e0014033800d001e000c0088001030e052c0044011819e003e006800500ce004a006c00500ce02640028067015e032c00380bf000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35181 : (runProg 6 (evenMask 217) (s35181,get4 s35181 0) p35181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h39 h46 h52 h72 h77 h82 h85 h99 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u46 (R u37 (R u13 Z2285 13) 37) 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s35181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1036 u82 82),Z5752,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1712,(R Z6956 u82 82),Z1712,Z1712⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z190 u72 72),Z4131,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1196 u85 85),(R Z6202 u104 104),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2109 121),Z7132,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u46 Z3166 46)⟩,⟨⟨(R u91 Z557 91),(R (R Z4826 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1389 91),(R Z6610 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2415,Z7424,Z2415,Z2415⟩,Z3304⟩,⟨⟨Z729,Z5144,Z729,Z729⟩,⟨Z1545,(R (R (R Z6802 u52 52) u82 82) u116 116),Z1545,Z1545⟩,⟨(R u101 Z2732 101),Z7649,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z5954,Z1095,Z1095⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6998,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z296 u72 72),(R (R Z4747 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1227 u8 8),(R Z6320 u104 104),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2195 u35 35) u44 44),Z7190,(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,Z3202⟩,⟨⟨(R u108 Z600 108),(R (R Z4855 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1422 91),(R (R Z6691 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2445,(R (R (R Z7464 u52 52) u104 104) u116 116),Z2445,Z2445⟩,Z3331⟩,⟨⟨(R Z774 u77 77),Z5399,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u27 Z1572 27),Z6846,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2778 u38 38),(R (R (R Z7708 u52 52) u104 104) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,Z6018,Z1111,Z1111⟩,⟨(R u101 Z1891 101),Z7035,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R Z4769 u8 8) u72 72),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z6387 u52 52) u82 82) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2262 108),(R Z7230 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3251⟩,⟨⟨(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R Z4890 u8 8) u72 72),(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R u13 (R Z644 u5 5) 13) u45 45)⟩,⟨(R Z1496 u77 77),Z6730,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u121 Z2525 121),(R (R (R Z7508 u52 52) u82 82) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3385⟩,⟨⟨Z826,Z5490,Z826,Z826⟩,⟨Z1622,Z6886,Z1622,Z1622⟩,⟨(R Z2827 u39 39),Z7766,(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3978 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1152 21),Z6100,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1998 101),(R Z7085 u82 82),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z3100 u116 116)⟩,⟨⟨Z492,(R (R Z4797 u8 8) u72 72),Z492,Z492⟩,⟨(R Z1355 u82 82),Z6481,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u46 Z2345 46),(R Z7271 u104 104),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3273⟩,⟨⟨Z688,Z5072,Z688,Z688⟩,⟨Z1513,Z6759,Z1513,Z1513⟩,⟨Z2594,(R (R Z7544 u82 82) u104 104),Z2594,Z2594⟩,Z3443⟩,⟨⟨(R u27 Z941 27),Z5648,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1646,Z6915,Z1646,Z1646⟩,⟨Z2867,(R (R Z7851 u52 52) u116 116),Z2867,Z2867⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1040 u116 116),Z5834,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1735 u38 38),(R Z6974 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4443,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1200 u85 85),(R (R Z6219 u52 52) u116 116),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u46 Z2124 46),(R Z7147 u104 104),(R u46 Z2124 46),(R u46 Z2124 46)⟩,Z3173⟩,⟨⟨Z570,(R (R Z4834 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1393 91),(R Z6618 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2424,Z7431,Z2424,Z2424⟩,Z3311⟩,⟨⟨(R u13 Z739 13),Z5320,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1549,Z6819,Z1549,Z1549⟩,⟨Z2753,(R Z7664 u104 104),Z2753,Z2753⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1099 21),Z5962,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1818,(R (R (R Z7012 u52 52) u104 104) u116 116),Z1818,Z1818⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4755 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1232,(R (R Z6336 u52 52) u116 116),Z1232,Z1232⟩,⟨(R u108 Z2203 108),(R (R Z7198 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3208 u110 110)⟩,⟨⟨Z605,(R (R Z4861 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1426 91),(R (R Z6696 u52 52) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2455,(R (R Z7479 u52 52) u116 116),Z2455,Z2455⟩,Z3352⟩,⟨⟨Z789,Z5413,Z789,Z789⟩,⟨(R u91 Z1586 91),(R Z6861 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2797,(R (R Z7729 u52 52) u116 116),Z2797,Z2797⟩,Z3603⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3861,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1115,Z6030,Z1115,Z1115⟩,⟨(R u101 Z1896 101),(R (R Z7049 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u65 Z441 65),(R (R Z4784 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6394 u82 82),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2267 108),Z7236,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3260⟩,⟨⟨(R u13 Z674 13),(R (R Z4900 u8 8) u72 72),(R u13 Z674 13),(R u13 Z674 13)⟩,⟨Z1501,Z6737,Z1501,Z1501⟩,⟨Z2547,(R (R (R Z7518 u52 52) u82 82) u116 116),Z2547,Z2547⟩,Z3412⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5505,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1629,Z6891,Z1629,Z1629⟩,⟨Z2837,(R (R (R Z7812 u52 52) u104 104) u116 116),Z2837,Z2837⟩,Z3654⟩⟩,⟨⟨⟨Z141,(R (R Z3987 u8 8) u72 72),Z141,Z141⟩,⟨(R u21 Z1162 21),Z6126,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2032 u38 38) u39 39),(R Z7092 u82 82),(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,(R u57 Z3118 57)⟩,⟨⟨Z508,(R (R Z4801 u8 8) u72 72),Z508,Z508⟩,⟨(R u27 Z1365 27),Z6486,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),Z7286,(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3278⟩,⟨⟨Z708,Z5084,Z708,Z708⟩,⟨Z1519,Z6781,Z1519,Z1519⟩,⟨(R Z2642 u116 116),(R Z7560 u82 82),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3449⟩,⟨⟨(R u91 Z971 91),Z5703,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1650,(R Z6938 u104 104),Z1650,Z1650⟩,Z2874,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1051 21),Z5850,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1759 u97 97),Z6980,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4667,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1206,Z6230,Z1206,Z1206⟩,⟨(R u108 Z2145 108),(R (R Z7163 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u46 Z3178 46)⟩,⟨⟨(R Z588 u44 44),(R (R Z4842 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1398 27),(R Z6624 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2432,Z7441,Z2432,Z2432⟩,Z3315⟩,⟨⟨Z758,Z5345,Z758,Z758⟩,⟨(R u27 Z1558 27),Z6826,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2758,Z7680,Z2758,Z2758⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1103 21),(R Z5974 u82 82),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z7027 u52 52) u116 116),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4759 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1242,(R Z6354 u82 82),Z1242,Z1242⟩,⟨(R u108 Z2253 108),(R Z7205 u82 82),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3219⟩,⟨⟨(R u108 Z609 108),(R (R Z4872 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1446,(R Z6717 u82 82),Z1446,Z1446⟩,⟨Z2471,(R (R Z7483 u52 52) u116 116),Z2471,Z2471⟩,Z3372⟩,⟨⟨(R Z801 u8 8),Z5441,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1596 91),Z6877,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2803,(R Z7746 u104 104),Z2803,Z2803⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,Z6062,Z1141,Z1141⟩,⟨(R u101 (R Z1904 u97 97) 101),Z7070,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z463,(R (R Z4788 u8 8) u72 72),Z463,Z463⟩,⟨Z1307,Z6473,Z1307,Z1307⟩,⟨(R u108 Z2273 108),(R Z7249 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3265⟩,⟨⟨(R u46 (R u13 Z678 13) 46),Z4937,(R u46 (R u13 Z678 13) 46),(R u46 (R u13 Z678 13) 46)⟩,⟨Z1505,(R (R Z6744 u52 52) u116 116),Z1505,Z1505⟩,⟨(R Z2565 u52 52),(R Z7526 u82 82),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3420⟩,⟨⟨Z887,Z5583,Z887,Z887⟩,⟨Z1635,Z6899,Z1635,Z1635⟩,⟨Z2853,(R Z7816 u104 104),Z2853,Z2853⟩,Z3663⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4002 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1180,(R (R Z6155 u52 52) u116 116),Z1180,Z1180⟩,⟨(R (R Z2037 u8 8) u38 38),Z7113,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4806 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),Z6526,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2389,Z7290,Z2389,Z2389⟩,Z3282⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z5093,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨Z1526,(R (R Z6789 u52 52) u116 116),Z1526,Z1526⟩,⟨(R u37 Z2708 37),(R Z7564 u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3473⟩,⟨⟨Z992,Z5736,Z992,Z992⟩,⟨Z1654,Z6944,Z1654,Z1654⟩,Z2887,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5870,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1763 u97 97),Z6990,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u121 Z2944 121)⟩,⟨⟨Z291,(R (R Z4737 u8 8) u72 72),Z291,Z291⟩,⟨Z1219,Z6303,Z1219,Z1219⟩,⟨(R Z2168 u110 110),(R (R Z7168 u52 52) u116 116),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3193⟩,⟨⟨Z593,(R (R Z4847 u8 8) u72 72),Z593,Z593⟩,⟨(R u27 Z1402 27),Z6678,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2438 46),Z7450,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3322⟩,⟨⟨Z770,Z5378,Z770,Z770⟩,⟨(R u27 Z1565 27),Z6837,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2768,Z7685,Z2768,Z2768⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,(R Z5998 u104 104),Z1107,Z1107⟩,⟨(R u108 Z1859 108),(R (R Z7031 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z349 u72 72),(R (R Z4765 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1251 u72 72),(R (R Z6370 u82 82) u104 104),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2257 108),(R Z7212 u82 82),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3240⟩,⟨⟨(R u13 Z621 13),(R (R Z4885 u8 8) u72 72),(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u21 (R u13 Z1461 13) 21),Z6726,(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨Z2511,Z7488,Z2511,Z2511⟩,Z3378⟩,⟨⟨Z813,Z5462,Z813,Z813⟩,⟨Z1614,Z6881,Z1614,Z1614⟩,⟨Z2808,Z7761,Z2808,Z2808⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z6087 u52 52) u116 116),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z1957 u104 104) u110 110),Z7079,(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z481,(R (R Z4792 u8 8) u72 72),Z481,Z481⟩,⟨Z1331,(R (R Z6477 u52 52) u116 116),Z1331,Z1331⟩,⟨(R u101 Z2316 101),(R Z7267 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3269⟩,⟨⟨Z682,Z5058,Z682,Z682⟩,⟨Z1509,(R Z6750 u82 82),Z1509,Z1509⟩,⟨(R (R Z2590 u82 82) u116 116),(R Z7530 u82 82),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3436⟩,⟨⟨Z904,Z5600,Z904,Z904⟩,⟨Z1642,Z6907,Z1642,Z1642⟩,⟨Z2859,Z7846,Z2859,Z2859⟩,Z3670⟩⟩,⟨⟨⟨Z183,(R (R Z4022 u8 8) u72 72),Z183,Z183⟩,⟨Z1184,(R Z6178 u82 82),Z1184,Z1184⟩,⟨(R u121 Z2096 121),Z7118,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4811 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),(R (R Z6554 u52 52) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z7406 u82 82),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3297⟩,⟨⟨(R Z723 u110 110),Z5115,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1541,(R Z6795 u82 82),Z1541,Z1541⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7640,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3491⟩,⟨⟨Z1006,Z5748,Z1006,Z1006⟩,⟨Z1658,(R Z6949 u82 82),Z1658,Z1658⟩,(R (R Z2906 u104 104) u116 116),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5785,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1726,(R Z6957 u82 82),Z1726,Z1726⟩,(R u121 Z2931 121)⟩,⟨⟨Z191,Z4343,Z191,Z191⟩,⟨(R Z1197 u85 85),(R Z6204 u104 104),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2112 u97 97),(R (R Z7133 u52 52) u116 116),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u46 Z3168 46)⟩,⟨⟨(R u91 Z558 91),(R (R Z4827 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1390 91),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2416,(R Z7426 u104 104),Z2416,Z2416⟩,Z3307⟩,⟨⟨Z733,Z5313,Z733,Z733⟩,⟨Z1546,(R Z6803 u82 82),Z1546,Z1546⟩,⟨(R u101 Z2734 101),Z7650,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3820,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1096 21),Z5956,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6999,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z297 u72 72),(R (R Z4751 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1228,(R (R Z6333 u52 52) u116 116),Z1228,Z1228⟩,⟨(R u108 Z2197 108),Z7191,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3205 u110 110)⟩,⟨⟨Z602,(R (R Z4856 u8 8) u72 72),Z602,Z602⟩,⟨(R u91 Z1423 91),(R (R Z6692 u52 52) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2449 46),(R Z7465 u104 104),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3337⟩,⟨⟨Z777,Z5401,Z777,Z777⟩,⟨(R u91 Z1580 91),(R Z6858 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2779 u38 38),(R (R Z7723 u52 52) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,Z6021,Z1112,Z1112⟩,⟨(R u101 Z1892 101),Z7041,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R (R Z4770 u8 8) u72 72),(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z6388 u52 52) u82 82) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2263 108),Z7233,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3257⟩,⟨⟨Z671,(R (R Z4892 u8 8) u72 72),Z671,Z671⟩,⟨(R (R Z1498 u77 77) u85 85),Z6731,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R u121 Z2529 121),(R Z7509 u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3386⟩,⟨⟨(R Z827 u72 72),Z5492,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1623,(R Z6887 u82 82),Z1623,Z1623⟩,⟨(R Z2829 u39 39),(R (R (R Z7808 u52 52) u104 104) u116 116),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3639⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z3979 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1158,Z6102,Z1158,Z1158⟩,⟨(R u101 Z1999 101),(R (R Z7087 u82 82) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z504,(R (R Z4798 u8 8) u72 72),Z504,Z504⟩,⟨(R Z1357 u82 82),Z6482,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u46 Z2348 46),(R (R Z7283 u52 52) u116 116),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3274⟩,⟨⟨(R u46 Z689 46),Z5079,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1515,(R (R Z6760 u52 52) u116 116),Z1515,Z1515⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R (R Z7557 u52 52) u82 82) u116 116),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3445⟩,⟨⟨(R u91 Z964 91),Z5649,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1647,(R Z6932 u82 82),Z1647,Z1647⟩,Z2868,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3774,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5847,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z1737 u38 38),Z6977,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4487,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1201,Z6222,Z1201,Z1201⟩,⟨(R u46 Z2134 46),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u46 Z3174 46)⟩,⟨⟨Z576,(R (R Z4836 u8 8) u72 72),Z576,Z576⟩,⟨Z1394,(R Z6619 u104 104),Z1394,Z1394⟩,⟨Z2429,Z7432,Z2429,Z2429⟩,Z3312⟩,⟨⟨Z742,Z5323,Z742,Z742⟩,⟨Z1550,(R Z6821 u104 104),Z1550,Z1550⟩,⟨Z2754,(R Z7665 u104 104),Z2754,Z2754⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1100 21),Z5964,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1831,(R Z7013 u104 104),Z1831,Z1831⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4756 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1234,Z6338,Z1234,Z1234⟩,⟨(R u108 (R u99 Z2205 99) 108),Z7199,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u108 Z606 108),(R (R Z4864 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1427 91),(R (R Z6698 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2460 u44 44),Z7480,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3353⟩,⟨⟨Z793,Z5414,Z793,Z793⟩,⟨(R u91 Z1590 91),(R (R Z6874 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2800,(R Z7743 u104 104),Z2800,Z2800⟩,Z3604⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨Z1135,(R Z6046 u82 82),Z1135,Z1135⟩,⟨(R u101 Z1897 101),Z7050,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z455 u77 77),(R (R Z4785 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6395 u82 82),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2268 108),Z7238,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3262⟩,⟨⟨(R u46 (R u13 Z675 13) 46),(R (R Z4901 u8 8) u72 72),(R u46 (R u13 Z675 13) 46),(R u46 (R u13 Z675 13) 46)⟩,⟨Z1502,Z6738,Z1502,Z1502⟩,⟨Z2551,(R Z7519 u82 82),Z2551,Z2551⟩,Z3413⟩,⟨⟨(R u1 Z840 1),Z5507,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1630,(R Z6893 u104 104),Z1630,Z1630⟩,⟨Z2839,(R (R (R Z7813 u52 52) u104 104) u116 116),Z2839,Z2839⟩,Z3656⟩⟩,⟨⟨⟨Z149,(R (R Z3990 u8 8) u72 72),Z149,Z149⟩,⟨(R u21 Z1164 21),Z6130,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R Z7093 u82 82),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u57 Z3123 57)⟩,⟨⟨Z509,(R (R Z4802 u8 8) u72 72),Z509,Z509⟩,⟨(R u27 Z1376 27),Z6487,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),(R (R Z7287 u52 52) u116 116),(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3279⟩,⟨⟨Z709,Z5086,Z709,Z709⟩,⟨Z1520,Z6782,Z1520,Z1520⟩,⟨Z2700,(R (R (R Z7561 u52 52) u82 82) u116 116),Z2700,Z2700⟩,Z3469⟩,⟨⟨(R u91 Z977 91),Z5732,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1651,Z6941,Z1651,Z1651⟩,Z2875,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1055 21),Z5851,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R Z1760 u97 97),Z6982,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4671,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1208,(R Z6294 u82 82),Z1208,Z1208⟩,⟨(R u108 Z2157 108),Z7165,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3180⟩,⟨⟨(R Z589 u44 44),(R (R Z4843 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1399 27),(R (R Z6673 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2433,(R Z7445 u104 104),Z2433,Z2433⟩,Z3316⟩,⟨⟨Z759,Z5366,Z759,Z759⟩,⟨(R u27 Z1559 27),Z6827,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2762,(R (R Z7682 u52 52) u116 116),Z2762,Z2762⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1104 21),Z5982,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z7028,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z343,(R (R Z4761 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1248 u72 72),(R Z6358 u82 82),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2254 108),(R (R Z7207 u82 82) u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3233⟩,⟨⟨(R u108 Z610 108),(R (R Z4874 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1447,Z6720,Z1447,Z1447⟩,⟨(R u108 Z2480 108),(R (R Z7484 u52 52) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3373⟩,⟨⟨(R Z803 u8 8),Z5443,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),(R (R Z6878 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2804,(R Z7747 u104 104),Z2804,Z2804⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z6070 u104 104),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1937 101),Z7071,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z475,(R (R Z4789 u8 8) u72 72),Z475,Z475⟩,⟨Z1324,Z6474,Z1324,Z1324⟩,⟨(R u108 Z2274 108),Z7252,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3266⟩,⟨⟨(R u13 Z679 13),Z5038,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1506,Z6745,Z1506,Z1506⟩,⟨Z2573,(R (R (R Z7527 u52 52) u82 82) u116 116),Z2573,Z2573⟩,Z3432⟩,⟨⟨Z894,Z5591,Z894,Z894⟩,⟨Z1636,Z6902,Z1636,Z1636⟩,⟨Z2855,(R (R Z7843 u52 52) u116 116),Z2855,Z2855⟩,Z3665⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4003 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1181,(R (R Z6156 u52 52) u116 116),Z1181,Z1181⟩,⟨(R u57 Z2067 57),(R (R Z7114 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z522 27),(R (R Z4807 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),(R Z6538 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2392,Z7292,Z2392,Z2392⟩,Z3283⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z5095,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1535,Z6790,Z1535,Z1535⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7565 u82 82),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3475⟩,⟨⟨Z995,Z5737,Z995,Z995⟩,⟨Z1655,Z6945,Z1655,Z1655⟩,Z2889,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5871,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u99 Z1799 99),(R Z6993 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u121 Z2945 121)⟩,⟨⟨Z292,(R (R Z4740 u8 8) u72 72),Z292,Z292⟩,⟨(R Z1222 u8 8),Z6308,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2170,(R (R Z7169 u52 52) u116 116),Z2170,Z2170⟩,Z3195⟩,⟨⟨(R u108 Z595 108),(R (R Z4849 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1403 27),Z6680,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2439 46),Z7451,(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3323⟩,⟨⟨(R Z771 u77 77),Z5383,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u27 Z1566 27),(R Z6840 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2774 u38 38),Z7686,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R Z6000 u104 104),Z1108,Z1108⟩,⟨(R u37 Z1883 37),(R (R Z7032 u52 52) u116 116),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z350 u72 72),(R (R Z4766 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1252 u72 72),(R (R Z6372 u82 82) u104 104),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2258 108),(R Z7213 u82 82),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3245⟩,⟨⟨(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R Z4886 u8 8) u72 72),(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R u13 (R Z640 u5 5) 13) u45 45)⟩,⟨(R u21 (R u13 Z1467 13) 21),(R (R Z6727 u52 52) u116 116),(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨(R u121 Z2516 121),(R Z7502 u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3380⟩,⟨⟨Z819,Z5474,Z819,Z819⟩,⟨Z1618,Z6882,Z1618,Z1618⟩,⟨Z2810,(R (R Z7763 u52 52) u116 116),Z2810,Z2810⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u82 82),(R (R Z6088 u52 52) u116 116),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z7080,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,(R u108 Z3090 108)⟩,⟨⟨Z482,(R (R Z4793 u8 8) u72 72),Z482,Z482⟩,⟨Z1345,(R (R Z6478 u52 52) u116 116),Z1345,Z1345⟩,⟨(R (R Z2325 u77 77) u110 110),(R (R (R Z7268 u52 52) u104 104) u116 116),(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,Z3270⟩,⟨⟨(R u46 Z684 46),Z5066,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1510,Z6752,Z1510,Z1510⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z7541 u82 82) u104 104),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3437⟩,⟨⟨Z906,Z5601,Z906,Z906⟩,⟨Z1643,(R Z6909 u104 104),Z1643,Z1643⟩,⟨Z2861,Z7847,Z2861,Z2861⟩,Z3689⟩⟩,⟨⟨⟨Z187,(R (R Z4023 u8 8) u72 72),Z187,Z187⟩,⟨Z1193,(R Z6180 u82 82),Z1193,Z1193⟩,⟨(R u121 Z2100 121),(R (R Z7124 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4812 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1385 91),(R (R Z6555 u52 52) u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2407 u39 39),(R (R (R Z7407 u52 52) u82 82) u116 116),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3298⟩,⟨⟨Z724,Z5125,Z724,Z724⟩,⟨Z1542,(R Z6796 u82 82),Z1542,Z1542⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7644 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3495⟩,⟨⟨(R Z1011 u52 52),Z5749,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6951 u82 82) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R Z2908 u104 104) u116 116),Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5805,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z1733 u38 38),Z6971,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z192 u72 72),Z4407,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1198 u85 85),(R (R Z6217 u52 52) u116 116),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2117,Z7134,Z2117,Z2117⟩,(R u46 Z3170 46)⟩,⟨⟨Z560,(R (R Z4828 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1391 91),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2420,Z7429,Z2420,Z2420⟩,Z3308⟩,⟨⟨(R u13 Z735 13),Z5314,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1547,(R Z6804 u82 82),Z1547,Z1547⟩,⟨(R u101 Z2738 101),(R Z7662 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3521⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3822,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u21 Z1097 21),Z5958,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z7000,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u57 Z2952 57)⟩,⟨⟨Z298,(R (R Z4752 u8 8) u72 72),Z298,Z298⟩,⟨Z1229,(R (R Z6334 u52 52) u116 116),Z1229,Z1229⟩,⟨(R u108 (R u99 Z2198 99) 108),Z7192,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,Z3206⟩,⟨⟨Z603,(R (R Z4857 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1424 91),(R (R Z6693 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2450 46),(R Z7466 u104 104),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3341⟩,⟨⟨Z783,Z5402,Z783,Z783⟩,⟨(R u91 Z1584 91),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2792,(R (R Z7727 u52 52) u116 116),Z2792,Z2792⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,Z6022,Z1113,Z1113⟩,⟨(R u101 Z1893 101),Z7043,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u13 (R u1 Z424 1) 13),(R (R Z4772 u8 8) u72 72),(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6390 u82 82),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2265 108),(R (R Z7234 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3258⟩,⟨⟨(R u13 Z672 13),(R (R Z4898 u8 8) u72 72),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R (R Z1499 u77 77) u85 85),Z6733,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R u121 Z2532 121),(R Z7510 u82 82),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3388⟩,⟨⟨(R Z828 u72 72),Z5495,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1626,Z6889,Z1626,Z1626⟩,⟨(R Z2830 u39 39),(R Z7809 u104 104),(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3641⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z3982 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u21 Z1160 21),Z6110,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z2000 101),(R Z7090 u82 82),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z3110 57)⟩,⟨⟨Z506,(R (R Z4799 u8 8) u72 72),Z506,Z506⟩,⟨(R Z1358 u82 82),Z6483,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),Z7284,(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3275⟩,⟨⟨(R u46 Z690 46),Z5081,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1517,Z6761,Z1517,Z1517⟩,⟨(R u99 Z2632 99),(R Z7558 u82 82),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3446⟩,⟨⟨(R u91 Z967 91),Z5656,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1648,Z6934,Z1648,Z1648⟩,Z2869,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1044 21),Z5848,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1749,(R (R Z6978 u52 52) u116 116),Z1749,Z1749⟩,(R u121 Z2936 121)⟩,⟨⟨Z247,Z4515,Z247,Z247⟩,⟨Z1202,Z6224,Z1202,Z1202⟩,⟨(R u46 Z2135 46),(R Z7149 u104 104),(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R u46 Z3175 46)⟩,⟨⟨Z582,(R (R Z4838 u8 8) u72 72),Z582,Z582⟩,⟨(R u27 Z1395 27),(R Z6620 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2430,Z7434,Z2430,Z2430⟩,Z3313⟩,⟨⟨Z755,Z5327,Z755,Z755⟩,⟨Z1551,Z6824,Z1551,Z1551⟩,⟨Z2755,(R (R Z7678 u52 52) u116 116),Z2755,Z2755⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1101 21),Z5970,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),(R Z7014 u104 104),(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4757 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1238,Z6340,Z1238,Z1238⟩,⟨(R u108 Z2250 108),Z7200,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3210 u110 110)⟩,⟨⟨(R u108 Z607 108),(R (R Z4867 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1428 91),Z6713,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2467 108),Z7481,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3355⟩,⟨⟨Z796,Z5431,Z796,Z796⟩,⟨(R u91 Z1591 91),Z6875,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2801,(R (R (R Z7744 u52 52) u104 104) u116 116),Z2801,Z2801⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1136,Z6054,Z1136,Z1136⟩,⟨(R u101 Z1901 101),Z7051,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z459,(R (R Z4786 u8 8) u72 72),Z459,Z459⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6462 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2271 108),(R (R Z7244 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3263⟩,⟨⟨(R u13 Z676 13),(R (R Z4902 u8 8) u72 72),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1503,(R Z6740 u104 104),Z1503,Z1503⟩,⟨Z2560,(R Z7520 u82 82),Z2560,Z2560⟩,Z3415⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5538,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1631,(R (R Z6897 u52 52) u116 116),Z1631,Z1631⟩,⟨Z2845,(R (R (R Z7814 u52 52) u104 104) u116 116),Z2845,Z2845⟩,Z3658⟩⟩,⟨⟨⟨Z161,(R (R Z3991 u8 8) u72 72),Z161,Z161⟩,⟨Z1167,(R Z6138 u104 104),Z1167,Z1167⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),Z7108,(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,(R u121 Z3132 121)⟩,⟨⟨Z510,(R (R Z4803 u8 8) u72 72),Z510,Z510⟩,⟨(R u27 Z1377 27),Z6494,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z7288 u52 52) u116 116),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3280⟩,⟨⟨Z711,Z5089,Z711,Z711⟩,⟨Z1521,(R Z6785 u104 104),Z1521,Z1521⟩,⟨(R u37 Z2703 37),(R (R (R Z7562 u52 52) u82 82) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3470⟩,⟨⟨(R u91 Z980 91),Z5734,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1652,(R (R Z6942 u52 52) u116 116),Z1652,Z1652⟩,Z2879,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3810,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1057 21),Z5852,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z1761 u97 97),(R (R Z6988 u52 52) u116 116),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4733 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1210,(R Z6296 u82 82),Z1210,Z1210⟩,⟨(R u108 Z2158 108),Z7166,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3186⟩,⟨⟨(R Z590 u44 44),(R (R Z4845 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1400 27),(R (R Z6674 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2435,Z7448,Z2435,Z2435⟩,Z3317⟩,⟨⟨Z760,Z5369,Z760,Z760⟩,⟨(R u27 Z1560 27),Z6829,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2764,(R (R Z7683 u52 52) u116 116),Z2764,Z2764⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1105 21),Z5986,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u99 Z1848 99),Z7029,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z347 u72 72),(R (R Z4762 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1249,(R Z6362 u82 82),Z1249,Z1249⟩,⟨(R u108 Z2255 108),(R Z7210 u82 82),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3234⟩,⟨⟨(R u108 Z611 108),(R (R Z4877 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u13 Z1450 13),Z6721,(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨(R (R Z2485 u104 104) u110 110),(R (R Z7485 u52 52) u116 116),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3375⟩,⟨⟨Z806,Z5452,Z806,Z806⟩,⟨(R u91 Z1598 91),(R (R Z6879 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2805,(R (R Z7759 u52 52) u116 116),Z2805,Z2805⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z6085 u52 52) u116 116),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1938 101),Z7077,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R Z3074 u52 52)⟩,⟨⟨Z478,(R (R Z4790 u8 8) u72 72),Z478,Z478⟩,⟨Z1329,Z6475,Z1329,Z1329⟩,⟨(R u108 Z2275 108),(R (R Z7253 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3267⟩,⟨⟨(R u46 (R u13 Z680 13) 46),Z5045,(R u46 (R u13 Z680 13) 46),(R u46 (R u13 Z680 13) 46)⟩,⟨Z1507,Z6746,Z1507,Z1507⟩,⟨Z2584,(R Z7528 u82 82),Z2584,Z2584⟩,Z3433⟩,⟨⟨Z896,Z5594,Z896,Z896⟩,⟨Z1640,Z6905,Z1640,Z1640⟩,⟨Z2856,(R (R Z7844 u52 52) u116 116),Z2856,Z2856⟩,Z3666⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4007 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1182,Z6158,Z1182,Z1182⟩,⟨(R Z2086 u45 45),Z7115,(R Z2086 u45 45),(R Z2086 u45 45)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4809 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1381 91),(R Z6540 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z7399 u82 82),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3284⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z5099,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1539,Z6791,Z1539,Z1539⟩,⟨(R u37 Z2712 37),Z7633,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3488⟩,⟨⟨Z1001,Z5741,Z1001,Z1001⟩,⟨Z1656,(R Z6947 u82 82),Z1656,Z1656⟩,Z2894,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5872,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u99 Z1801 99),Z6996,(R u99 Z1801 99),(R u99 Z1801 99)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z294 u72 72),(R (R Z4741 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1224 u8 8),Z6310,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2193 u44 44),Z7170,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3197⟩,⟨⟨Z596,(R (R Z4852 u8 8) u72 72),Z596,Z596⟩,⟨(R u27 Z1404 27),(R (R Z6689 u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2443,Z7452,Z2443,Z2443⟩,Z3326⟩,⟨⟨(R Z772 u77 77),Z5388,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u27 Z1570 27),Z6843,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2776 u38 38),(R (R Z7693 u52 52) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3839,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1109,(R (R Z6014 u52 52) u116 116),Z1109,Z1109⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u45 45),(R (R Z7033 u52 52) u116 116),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u45 45),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u45 45)⟩,(R u121 Z2980 121)⟩,⟨⟨Z352,(R (R Z4767 u8 8) u72 72),Z352,Z352⟩,⟨(R Z1253 u72 72),(R (R (R Z6385 u52 52) u82 82) u116 116),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2260 108),(R Z7214 u82 82),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3246⟩,⟨⟨(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R Z4887 u8 8) u72 72),(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R u13 (R Z642 u5 5) 13) u45 45)⟩,⟨(R (R Z1494 u77 77) u85 85),Z6728,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R u121 Z2519 121),(R (R Z7504 u82 82) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3382⟩,⟨⟨(R Z824 u72 72),Z5479,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1620,Z6883,Z1620,Z1620⟩,⟨Z2815,(R (R Z7764 u52 52) u116 116),Z2815,Z2815⟩,Z3633⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3883,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1148,Z6090,Z1148,Z1148⟩,⟨(R u101 (R u99 Z1996 99) 101),(R Z7083 u82 82),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u108 Z3094 108)⟩,⟨⟨Z484,(R (R Z4795 u8 8) u72 72),Z484,Z484⟩,⟨Z1349,(R (R Z6479 u52 52) u116 116),Z1349,Z1349⟩,⟨(R u46 Z2341 46),(R Z7269 u104 104),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3271⟩,⟨⟨(R u46 Z686 46),Z5070,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1511,Z6753,Z1511,Z1511⟩,⟨(R Z2592 u82 82),(R (R (R (R Z7542 u52 52) u82 82) u104 104) u116 116),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3439⟩,⟨⟨Z908,Z5625,Z908,Z908⟩,⟨Z1644,(R (R Z6913 u52 52) u116 116),Z1644,Z1644⟩,⟨Z2862,(R (R Z7849 u52 52) u116 116),Z2862,Z2862⟩,Z3690⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4026 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1194,Z6190,Z1194,Z1194⟩,⟨(R u121 Z2102 121),Z7126,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4815 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1387 91),(R (R Z6556 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2411,(R Z7408 u82 82),Z2411,Z2411⟩,Z3300⟩,⟨⟨(R u13 Z726 13),Z5136,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1543,(R (R Z6798 u82 82) u104 104),Z1543,Z1543⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7647,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3496⟩,⟨⟨Z1021,Z5750,Z1021,Z1021⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6954 u82 82),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z2910 u104 104) u116 116),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5813,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R Z1734 u38 38),Z6972,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z193 u72 72),Z4419,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1199,(R (R Z6218 u52 52) u116 116),Z1199,Z1199⟩,⟨(R u46 Z2122 46),Z7135,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u46 Z3172 46)⟩,⟨⟨Z565,(R (R Z4831 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1392 91),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2421,(R (R Z7430 u52 52) u116 116),Z2421,Z2421⟩,Z3309⟩,⟨⟨(R u13 Z738 13),Z5315,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1548,(R Z6805 u82 82),Z1548,Z1548⟩,⟨(R u101 Z2740 101),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3522⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R u21 Z1098 21),Z5960,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z7011 u104 104),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u57 Z2953 57)⟩,⟨⟨Z300,(R (R Z4753 u8 8) u72 72),Z300,Z300⟩,⟨Z1231,(R (R Z6335 u52 52) u116 116),Z1231,Z1231⟩,⟨(R u108 (R u99 Z2201 99) 108),(R Z7194 u104 104),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u108 Z604 108),(R (R Z4858 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1425 91),(R (R Z6694 u52 52) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2451 46),(R Z7467 u104 104),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3351⟩,⟨⟨Z784,Z5412,Z784,Z784⟩,⟨(R u91 Z1585 91),(R Z6860 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2794,(R (R Z7728 u52 52) u116 116),Z2794,Z2794⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z6023,Z1114,Z1114⟩,⟨(R u101 Z1895 101),(R Z7045 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z434 65),(R (R Z4778 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6392 u82 82),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2266 108),Z7235,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3259⟩,⟨⟨(R u13 Z673 13),(R (R Z4899 u8 8) u72 72),(R u13 Z673 13),(R u13 Z673 13)⟩,⟨Z1500,(R Z6734 u82 82),Z1500,Z1500⟩,⟨Z2541,(R Z7512 u82 82),Z2541,Z2541⟩,Z3390⟩,⟨⟨(R Z829 u72 72),Z5503,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1628,Z6890,Z1628,Z1628⟩,⟨(R Z2831 u39 39),(R Z7810 u104 104),(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3652⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z3983 u8 8) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u21 Z1161 21),(R Z6114 u82 82),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2028,(R (R (R Z7091 u52 52) u82 82) u116 116),Z2028,Z2028⟩,(R u57 Z3112 57)⟩,⟨⟨Z507,(R (R Z4800 u8 8) u72 72),Z507,Z507⟩,⟨(R u27 Z1363 27),Z6484,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),Z7285,(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3277⟩,⟨⟨(R u46 Z691 46),Z5082,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1518,Z6762,Z1518,Z1518⟩,⟨(R u99 Z2639 99),(R Z7559 u82 82),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3447⟩,⟨⟨(R u91 Z970 91),Z5691,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1649,Z6935,Z1649,Z1649⟩,Z2873,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1046 21),Z5849,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1751,Z6979,Z1751,Z1751⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4527,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1205,Z6226,Z1205,Z1205⟩,⟨(R u46 Z2136 46),(R Z7150 u104 104),(R u46 Z2136 46),(R u46 Z2136 46)⟩,(R u46 Z3177 46)⟩,⟨⟨(R Z587 u44 44),(R (R Z4839 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1397 27),(R Z6622 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2431,(R (R Z7440 u52 52) u116 116),Z2431,Z2431⟩,Z3314⟩,⟨⟨Z757,Z5328,Z757,Z757⟩,⟨(R u27 Z1554 27),(R (R Z6825 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2757,Z7679,Z2757,Z2757⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1102 21),Z5972,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),(R Z7015 u104 104),(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4758 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1240,Z6344,Z1240,Z1240⟩,⟨(R u108 Z2252 108),(R Z7203 u82 82),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3211⟩,⟨⟨Z608,(R (R Z4869 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1429 91),Z6716,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2468 108),Z7482,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3359⟩,⟨⟨(R Z799 u8 8),Z5432,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1592 91),Z6876,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2802,(R Z7745 u104 104),Z2802,Z2802⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1137,Z6058,Z1137,Z1137⟩,⟨(R u101 Z1902 101),Z7052,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z462,(R (R Z4787 u8 8) u72 72),Z462,Z462⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6464 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2272 108),Z7246,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3264⟩,⟨⟨(R u13 Z677 13),Z4906,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1504,Z6743,Z1504,Z1504⟩,⟨(R Z2563 u52 52),(R (R Z7523 u82 82) u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3417⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z5568,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1632,Z6898,Z1632,Z1632⟩,⟨Z2850,(R Z7815 u104 104),Z2850,Z2850⟩,Z3661⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3999 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1173,(R (R Z6154 u52 52) u116 116),Z1173,Z1173⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R Z7110 u104 104),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,(R u121 Z3136 121)⟩,⟨⟨Z511,(R (R Z4804 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1378 91),(R (R Z6518 u52 52) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2382,(R (R Z7289 u52 52) u116 116),Z2382,Z2382⟩,Z3281⟩,⟨⟨Z714,Z5090,Z714,Z714⟩,⟨Z1524,Z6788,Z1524,Z1524⟩,⟨(R u37 Z2706 37),(R (R (R Z7563 u52 52) u82 82) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3472⟩,⟨⟨Z989,Z5735,Z989,Z989⟩,⟨Z1653,Z6943,Z1653,Z1653⟩,(R Z2881 u52 52),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5869,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1762 u97 97),Z6989,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u121 Z2943 121)⟩,⟨⟨Z290,(R (R Z4735 u8 8) u72 72),Z290,Z290⟩,⟨Z1214,Z6301,Z1214,Z1214⟩,⟨(R u108 Z2159 108),(R (R Z7167 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3188⟩,⟨⟨(R Z591 u44 44),(R (R Z4846 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1401 27),(R (R Z6675 u52 52) u116 116),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2437 46),(R (R Z7449 u52 52) u116 116),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3321⟩,⟨⟨Z768,Z5375,Z768,Z768⟩,⟨(R u27 Z1564 27),(R (R Z6835 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2766,(R (R Z7684 u52 52) u116 116),Z2766,Z2766⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1106,Z5990,Z1106,Z1106⟩,⟨(R u108 (R u99 Z1853 99) 108),Z7030,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z348 u72 72),(R (R Z4764 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1250 u72 72),(R Z6364 u82 82),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2256 108),(R (R (R Z7211 u52 52) u82 82) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3239⟩,⟨⟨Z612,(R (R Z4883 u8 8) u72 72),Z612,Z612⟩,⟨(R u21 (R u13 Z1455 13) 21),(R Z6723 u104 104),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u57 Z2493 57),Z7486,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3376⟩,⟨⟨Z807,Z5457,Z807,Z807⟩,⟨Z1606,(R (R Z6880 u52 52) u116 116),Z1606,Z1606⟩,⟨Z2806,Z7760,Z2806,Z2806⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z6086 u52 52) u116 116),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1941 101),(R (R Z7078 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z480,(R (R Z4791 u8 8) u72 72),Z480,Z480⟩,⟨Z1330,Z6476,Z1330,Z1330⟩,⟨(R u101 Z2313 101),Z7255,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3268⟩,⟨⟨(R u46 (R u13 Z681 13) 46),Z5053,(R u46 (R u13 Z681 13) 46),(R u46 (R u13 Z681 13) 46)⟩,⟨Z1508,Z6749,Z1508,Z1508⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z7529 u82 82),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3434⟩,⟨⟨Z898,Z5596,Z898,Z898⟩,⟨Z1641,Z6906,Z1641,Z1641⟩,⟨Z2858,(R (R Z7845 u52 52) u116 116),Z2858,Z2858⟩,Z3668⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4010 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1183,Z6162,Z1183,Z1183⟩,⟨(R u121 Z2093 121),Z7116,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4810 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),(R (R Z6553 u52 52) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z7403 u82 82) u104 104),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3291⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z5100,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨Z1540,Z6792,Z1540,Z1540⟩,⟨(R u37 Z2714 37),(R (R Z7639 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3489⟩,⟨⟨Z1003,Z5747,Z1003,Z1003⟩,⟨Z1657,(R Z6948 u82 82),Z1657,Z1657⟩,Z2900,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z5939 u52 52) u116 116),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R (R Z6997 u52 52) u116 116),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z295 u72 72),(R (R Z4744 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1225 u8 8),(R Z6318 u104 104),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2194 u35 35) u44 44),(R Z7188 u82 82),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,Z3199⟩,⟨⟨(R u108 Z598 108),(R (R Z4853 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1421 91),(R (R Z6690 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2444,(R Z7463 u104 104),Z2444,Z2444⟩,Z3327⟩,⟨⟨(R Z773 u77 77),Z5397,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u27 Z1571 27),(R (R Z6844 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2777 u38 38),Z7695,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3841,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1110,(R (R Z6016 u52 52) u116 116),Z1110,Z1110⟩,⟨(R u101 Z1889 101),Z7034,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z406,(R (R Z4768 u8 8) u72 72),Z406,Z406⟩,⟨Z1254,(R (R (R Z6386 u52 52) u82 82) u116 116),Z1254,Z1254⟩,⟨(R u108 Z2261 108),Z7228,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3247⟩,⟨⟨(R (R u13 (R Z643 u5 5) 13) u45 45),(R (R Z4888 u8 8) u72 72),(R (R u13 (R Z643 u5 5) 13) u45 45),(R (R u13 (R Z643 u5 5) 13) u45 45)⟩,⟨(R Z1495 u85 85),Z6729,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2523 121),(R Z7507 u82 82),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3384⟩,⟨⟨(R Z825 u72 72),Z5488,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1621,Z6884,Z1621,Z1621⟩,⟨Z2821,(R (R Z7765 u52 52) u116 116),Z2821,Z2821⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3975 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1151 21),Z6092,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 (R u99 Z1997 99) 101),(R Z7084 u82 82),(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u108 Z3097 108)⟩,⟨⟨Z485,(R (R Z4796 u8 8) u72 72),Z485,Z485⟩,⟨(R Z1354 u82 82),(R (R Z6480 u52 52) u116 116),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u46 Z2342 46),(R Z7270 u104 104),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3272⟩,⟨⟨(R u46 Z687 46),Z5071,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1512,(R Z6756 u104 104),Z1512,Z1512⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7543 u82 82) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3441⟩,⟨⟨Z909,Z5636,Z909,Z909⟩,⟨Z1645,Z6914,Z1645,Z1645⟩,⟨Z2863,(R (R Z7850 u52 52) u116 116),Z2863,Z2863⟩,Z3691⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4035 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1195 u85 85),Z6194,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2106 121),(R Z7129 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3158⟩,⟨⟨(R u91 Z555 91),(R (R Z4822 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1388 91),Z6558,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2412,(R Z7409 u82 82),Z2412,Z2412⟩,Z3303⟩,⟨⟨(R u13 Z728 13),Z5141,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1544,(R Z6801 u82 82),Z1544,Z1544⟩,⟨(R u101 Z2729 101),(R (R Z7648 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3508⟩,⟨⟨Z1032,Z5751,Z1032,Z1032⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R (R Z6955 u52 52) u82 82) u116 116),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R (R Z2911 u104 104) u116 116),Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35181 ok35181)
