import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s46465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473719) (lf 57349) (lf 57349)) (node (lf 4362477615) (lf 810731505474502680) (lf 4362477615) (lf 4362477615)) (node (lf 16040845519) (lf 9371954905720602493000) (lf 16040845519) (lf 16040845519)) (node (lf 1080994218402152652) (lf 8117459179931387346952) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 113260302041222) (lf 3285391) (lf 113260302041222) (lf 113260302041222)) (node (lf 8120639529) (lf 138554572406908) (lf 8120639529) (lf 8120639529)) (node (lf 15101255833) (lf 806241099718197260) (lf 15101255833) (lf 15101255833)) (node (lf 16980582645) (lf 8191345237617185357836) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008792731) (lf 878288799225069596) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592303) (lf 1080980469271134236) (lf 4362592303) (lf 4362592303)) (node (lf 139103053652125) (lf 990890336124108848) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224719069) (lf 9445615768031868780592) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15369412771) (lf 131954483085370) (lf 15369412771) (lf 15369412771)) (node (lf 56630687899719) (lf 1117024660258488360) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676963) (lf 1153057307581481030) (lf 15906676963) (lf 15906676963)) (node (lf 141304224686305) (lf 9445723865418042146884) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 1080961229026295952) (lf 1008898685172187176) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698569875) (lf 9150621006130030886998) (lf 14698569875) (lf 14698569875)) (node (lf 140203907735727) (lf 8781713103371979554824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 8254873627) (lf 6641539521041959993372) (lf 8254873627) (lf 8254873627)) (node (lf 1117015867253227672) (lf 76973800554508) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2089207) (lf 8781442897289941483546) (lf 2089207) (lf 2089207))) (node (node (lf 4093878285) (lf 878307491057238046) (lf 4093878285) (lf 4093878285)) (node (lf 12819226783) (lf 9150620974244193681436) (lf 12819226783) (lf 12819226783)) (node (lf 105785658228184424664186910) (lf 103359462211635) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 70927023726687) (lf 8707863098672456384560) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15503515811) (lf 963880284506996808) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 8265006135112823734324) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 1071978769118249054) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 8707863110767084290118) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3260753) (lf 13356032135) (lf 13356032135)) (node (lf 1515701) (lf 864793392700719162) (lf 1515701) (lf 1515701)) (node (lf 14832804037) (lf 806221308240166920) (lf 14832804037) (lf 14832804037)) (node (lf 1153054011731837104) (lf 792710505600253964) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 116560313417880) (lf 107213659177000) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124085) (lf 7379481341585722294300) (lf 4094124085) (lf 4094124085)) (node (lf 14832853147) (lf 1071933685114978316) (lf 14832853147) (lf 14832853147)) (node (lf 8523833451) (lf 9445615755937240875034) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080595991) (lf 1026927928699289640) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171377) (lf 1080987066475216926) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843297) (lf 1153024870713393212) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 8707755018878469062716) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12416524425) (lf 1135023667417153620) (lf 12416524425) (lf 12416524425)) (node (lf 745551) (lf 9371846811632964010042) (lf 745551) (lf 745551)) (node (lf 1621361843396968520) (lf 7231817306008113594376) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3375385) (lf 8707863122861712195676) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900803498022609030) (lf 3277149) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1466535) (lf 1117002668415320136) (lf 1466535) (lf 1466535)) (node (lf 12618104422856248573974) (lf 135798813491208) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056371) (lf 8117450174931155845132) (lf 2056371) (lf 2056371))) (node (node (lf 1677910025) (lf 136352529252472) (lf 1677910025) (lf 1677910025)) (node (lf 139101174472891) (lf 8412580074508629049372) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839366271999406669852) (lf 1071955127940530202) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492541) (lf 8781713113267584204826) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4362313753) (lf 900827139937992756) (lf 4362313753) (lf 4362313753)) (node (lf 1728707) (lf 8265042157312772997160) (lf 1728707) (lf 1728707)) (node (lf 6913040483) (lf 1112519962998456388) (lf 6913040483) (lf 6913040483)) (node (lf 14167680482238421270592) (lf 9445795918614033694780) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1351139265865973772) (lf 1144037463741677664) (lf 1351139265865973772) (lf 1351139265865973772)) (node (lf 15906480325) (lf 9150593972437638709312) (lf 15906480325) (lf 15906480325)) (node (lf 16846282987) (lf 7231970428395444469768) (lf 16846282987) (lf 16846282987)) (lf 3506473)))) (node (node (node (node (lf 548871) (lf 3440955) (lf 548871) (lf 548871)) (node (lf 106114751783081) (lf 810733704497758236) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513262256791076936) (lf 9371972920119112007752) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1957999) (lf 990866690986868744) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 3391859) (lf 9731940489) (lf 9731940489)) (node (lf 12416622745) (lf 1144052853481914492) (lf 12416622745) (lf 12416622745)) (node (lf 15101239497) (lf 846775145632071692) (lf 15101239497) (lf 15101239497)) (node (lf 16980549861) (lf 8707863078881247084556) (lf 16980549861) (lf 16980549861))) (node (node (lf 837756402579759250) (lf 900827138327379996) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228341791) (lf 9150548916650155622428) (lf 4228341791) (lf 4228341791)) (node (lf 9298167940976811278492) (lf 1062947930162167856) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224522429) (lf 8707755012281399296048) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125356406538402) (lf 900827140743299136) (lf 125356406538402) (lf 125356406538402)) (node (lf 98531217785703672605851654) (lf 1080969475362652206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 129754385449040) (lf 15906676933) (lf 15906676933)) (node (lf 141303956250817) (lf 8781713136357328388164) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 2617319431) (lf 2617319431)) (node (lf 483379) (lf 900815592649981998) (lf 483379) (lf 483379)) (node (lf 64327672045637) (lf 1135039062526099552) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372026984762366017742) (lf 6936669403027247153164) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12147957907) (lf 3441021) (lf 12147957907) (lf 12147957907)) (node (lf 138001394393243) (lf 9150296715071022415900) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 990868891822161932) (lf 1794139) (lf 1794139)) (node (lf 8658034805) (lf 846761397710192666) (lf 8658034805) (lf 8658034805))) (node (node (lf 10537361549) (lf 1008913529518686238) (lf 10537361549) (lf 10537361549)) (node (lf 4362592305) (lf 9372062967922403770396) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195679) (lf 990895284127760444) (lf 123710025195679) (lf 123710025195679)) (node (lf 69826438225983) (lf 9445795912016963928112) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8486285992611741450374) (lf 131954817695811) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 9371810779537410097204) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365720617126) (lf 6493884492663606050824) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211529) (lf 9445795924111591833670) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152082650513412) (lf 3391829) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16443220149) (lf 1116994971833925690) (lf 16443220149) (lf 16443220149)) (node (lf 1745093) (lf 806241099449761800) (lf 1745093) (lf 1745093)) (node (lf 958547) (lf 8781442889593360089100) (lf 958547) (lf 958547))) (node (node (lf 5838725143) (lf 107214867136570) (lf 5838725143) (lf 5838725143)) (node (lf 4362575925) (lf 6862999529118679597084) (lf 4362575925) (lf 4362575925)) (node (lf 14698569883) (lf 1152998479011700748) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 8781541976481743814682) (lf 16980599003) (lf 16980599003))) (node (node (lf 10671579287) (lf 1135014319756378152) (lf 10671579287) (lf 10671579287)) (node (lf 869299194305118384) (lf 1080990365010149406) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 70925010329681) (lf 891820490371940420) (lf 70925010329681) (lf 70925010329681)) (node (lf 9408965512754617893054) (lf 999902477678149692) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 876603) (lf 1035945575126450262) (lf 876603) (lf 876603)) (node (lf 1695949) (lf 7822320312737077985344) (lf 1695949) (lf 1695949)) (node (lf 1925227) (lf 8191047997842755108872) (lf 1925227) (lf 1925227)) (node (lf 3162395) (lf 9445795936206219739228) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1155085) (lf 3211615) (lf 1155085) (lf 1155085)) (node (lf 2023615) (lf 1008923973939626070) (lf 2023615) (lf 2023615)) (node (lf 14967038151) (lf 999897532694511624) (lf 14967038151) (lf 14967038151)) (node (lf 9224480056518695862450) (lf 9445615748240659480588) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253527) (lf 878294296514854936) (lf 1253527) (lf 1253527)) (node (lf 106115557138589) (lf 9371810766343270563868) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709890978005) (lf 846773494955343920) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658419772) (lf 846773492338098224) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1297071879068287000) (lf 1035935128759353396) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 11953940565910847266882) (lf 9150485872852442087464) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15504023779) (lf 135802974240838) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002353) (lf 8191246189211708604484) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 7449485359) (lf 1135032463510175844) (lf 7449485359) (lf 7449485359)) (node (lf 15906480269) (lf 1117024661869101120) (lf 15906480269) (lf 15906480269)) (node (lf 8389501035) (lf 8191201120230085984264) (lf 8389501035) (lf 8389501035)) (lf 3359023)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 132504104607919) (lf 1026906486611935260) (lf 132504104607919) (lf 132504104607919)) (node (lf 184724396580936) (lf 1117024662405972040) (lf 184724396580936) (lf 184724396580936)) (node (lf 13503584176538450182222) (lf 1152996279988125704) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 96766755176584) (lf 3252619) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711688377) (lf 1080973871932833816) (lf 16711688377) (lf 16711688377)) (node (lf 14295834777) (lf 882782500765073420) (lf 14295834777) (lf 14295834777)) (node (lf 16443547829) (lf 9445795892225754628108) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983952621714) (lf 1026927927893983260) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8523341855) (lf 1080987066340999196) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701911) (lf 1153018270220443696) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104127525053) (lf 999895880608383024) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3154452519) (lf 1026927930309902400) (lf 3154452519) (lf 3154452519)) (node (lf 127008023060679) (lf 9150485876150976970798) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927779) (lf 999920075568562268) (lf 7449927779) (lf 7449927779)) (node (lf 9482770506747171700928) (lf 999907975236288582) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (node (lf 1466531) (lf 837768496401563700) (lf 1466531) (lf 1466531)) (node (lf 1531287650685304900) (lf 9372081019704308629600) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9372026984762097385646) (lf 8117261023746805940236) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12147990681) (lf 3408255) (lf 12147990681) (lf 12147990681)) (node (lf 9224227824150620029082) (lf 7822176177757792567324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869851) (lf 999876091076919308) (lf 6241869851) (lf 6241869851)) (node (lf 16712114361) (lf 8781496940485470027802) (lf 16712114361) (lf 16712114361))) (node (node (lf 121506572230797) (lf 1116999920575774750) (lf 121506572230797) (lf 121506572230797)) (node (lf 8657575997) (lf 7084360459103108497438) (lf 8657575997) (lf 8657575997)) (node (lf 140202699612319) (lf 999902479355985980) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358985967) (lf 8117450201319434911804) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 3825606697) (lf 1144024264971190339) (lf 3825606697) (lf 3825606697)) (node (lf 44535120437257) (lf 9298167918430513791028) (lf 44535120437257) (lf 44535120437257)) (node (lf 6913040425) (lf 630578719991365640) (lf 6913040425) (lf 6913040425)) (node (lf 3178765) (lf 1071977664975962192) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92918464454791) (lf 3408215) (lf 92918464454791) (lf 92918464454791)) (node (lf 516119) (lf 1116998270368809024) (lf 516119) (lf 516119)) (node (lf 16443482325) (lf 882803942382665736) (lf 16443482325) (lf 16443482325)) (node (lf 2007267) (lf 846753701128798220) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 116561319952468) (lf 14429659287) (lf 14429659287)) (node (lf 8389140541) (lf 9150395794262824747036) (lf 8389140541) (lf 8389140541)) (node (lf 68725718605909) (lf 882803943590625306) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114816699) (lf 1071941381092147226) (lf 17114816699) (lf 17114816699))) (node (node (lf 14966579351) (lf 900827139535339566) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231119024) (lf 9372080983420424912926) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510321745) (lf 990899676335603763) (lf 6510321745) (lf 6510321745)) (node (lf 70927023841345) (lf 8191345264005464424508) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 892977) (lf 1144031966183538774) (lf 892977) (lf 892977)) (node (lf 1695939) (lf 1080973874617188416) (lf 1695939) (lf 1695939)) (node (lf 8255299691) (lf 7231916385199915925512) (lf 8255299691) (lf 8255299691)) (lf 3326235))) (node (node (node (lf 112160656195725) (lf 3342687) (lf 112160656195725) (lf 112160656195725)) (node (lf 1515577) (lf 1135030261064368224) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1112518859460280328) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131093) (lf 8707754992490189996044) (lf 8121131093) (lf 8121131093))) (node (node (lf 1515673) (lf 954870333587488792) (lf 1515673) (lf 1515673)) (node (lf 864795044787683484) (lf 8486403079600620503068) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 123709890928845) (lf 1112496871911751728) (lf 123709890928845) (lf 123709890928845)) (node (lf 114852675792886373586534460) (lf 8781496952580097933360) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1297089473536032792) (lf 1144021519816441908) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 117111747322053) (lf 9298167911833444024360) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 1112511167039520838) (lf 15504007331) (lf 15504007331)) (node (lf 141304358969569) (lf 990899676335702084) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 12819243183) (lf 1135033563021803622) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 9372062987713613070400) (lf 6376005711) (lf 6376005711)) (node (lf 139104396091627) (lf 7305793433487435923464) (lf 139104396091627) (lf 139104396091627)) (lf 3375413)))) (node (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 132503030800529) (lf 1134992877669023772) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698586323) (lf 9372062992111659581512) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735787) (lf 9445723832432693313544) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10109185075051814371347) (lf 3449251) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 9150449853405299277976) (lf 1080990364607496216) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711950489) (lf 891789700019830796) (lf 16711950489) (lf 16711950489)) (node (lf 1040503) (lf 792718202181648410) (lf 1040503) (lf 1040503))) (node (node (lf 6241361947) (lf 1144021518205829148) (lf 6241361947) (lf 6241361947)) (node (lf 17114341567) (lf 1080989265364287516) (lf 17114341567) (lf 17114341567)) (node (lf 52232909938719) (lf 882808893070671932) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445872513899808129212) (lf 8191345257408394657840) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11745435815) (lf 1116999922857476160) (lf 11745435815) (lf 11745435815)) (node (lf 7896134315035445444742) (lf 8264979113515059462196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 1071977669606621276) (lf 6912794663) (lf 6912794663)) (node (lf 9482761497348356702400) (lf 8191345269503022563398) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1237127) (lf 3342667) (lf 1237127) (lf 1237127)) (node (lf 1387172460663054386) (lf 1008905282241953844) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1745107) (lf 1117024664419237990) (lf 1745107) (lf 1745107)) (node (lf 141303419363505) (lf 9445426597056309575692) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 98966516727954) (lf 3309953) (lf 98966516727954) (lf 98966516727954)) (node (lf 35738222026805) (lf 8486258964412544385052) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255135771) (lf 1062926485860220940) (lf 8255135771) (lf 8255135771)) (node (lf 8523849851) (lf 8117450182627737239578) (lf 8523849851) (lf 8523849851))) (node (node (lf 14832607389) (lf 878307491728326696) (lf 14832607389) (lf 14832607389)) (node (lf 96718788228421268288241712) (lf 1080969474288910366) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9371954918371161194654) (lf 1062952874139287612) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358887615) (lf 9445615774628938547260) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11879653543) (lf 1026937276360065108) (lf 11879653543) (lf 11879653543)) (node (lf 110514274869385) (lf 9298023806540972556346) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121000009) (lf 8781280757807751200776) (lf 8121000009) (lf 8121000009)) (node (lf 3293453) (lf 1153043558988234832) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110511187435657) (lf 3539287) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515687) (lf 1008916277358231624) (lf 1515687) (lf 1515687)) (node (lf 52232641372183) (lf 1112497968739041288) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 8781496932788888633356) (lf 2023651) (lf 2023651))) (node (node (lf 14429708439) (lf 125357412974692) (lf 14429708439) (lf 14429708439)) (node (lf 8389107741) (lf 9150422815860589019164) (lf 8389107741) (lf 8389107741)) (node (lf 53332555767837) (lf 135800021450778) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072701) (lf 8781641055673546145818) (lf 2072701) (lf 2072701))) (node (node (lf 6509813789) (lf 1135014320159031342) (lf 6509813789) (lf 6509813789)) (node (lf 680003) (lf 1080969474959999016) (lf 680003) (lf 680003)) (node (lf 141302345490653) (lf 1062957276212330564) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590881) (lf 8707863105269526151228) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 4094042125) (lf 131956429316192) (lf 4094042125) (lf 4094042125)) (node (lf 1925315) (lf 8265096213702441074752) (lf 1925315) (lf 1925315)) (node (lf 16040960235) (lf 8191147077034557440008) (lf 16040960235) (lf 16040960235)) (lf 3277089))) (node (node (node (lf 11745239175) (lf 3195245) (lf 11745239175) (lf 11745239175)) (node (lf 8120639541) (lf 131956831551590) (lf 8120639541) (lf 8120639541)) (node (lf 16711868629) (lf 693631311851765772) (lf 16711868629) (lf 16711868629)) (node (lf 8389566517) (lf 999876089399083020) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404368998033204142098) (lf 131954482806808) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1135011022429913244) (lf 9371846795140289593372) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 139103322218653) (lf 1112497971423395888) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 8117450194722365145136) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1368227) (lf 963877535123947578) (lf 1368227) (lf 1368227)) (node (lf 1026932878649893058) (lf 9150611973642008690728) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852630117) (lf 1112518863621029958) (lf 7852630117) (lf 7852630117)) (node (lf 141304358772929) (lf 1153029265336959044) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 16040583343) (lf 139654084452478) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 9371909869724328706120) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091597) (lf 8707745983091911983112) (lf 139104396091597) (lf 139104396091597)) (lf 3522869))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 155653) (lf 155653)) (node (lf 35737416622121) (lf 900803498022076440) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827023) (lf 8486529204579442917448) (lf 1827023) (lf 1827023)) (node (lf 1135039063399416012) (lf 8707754990291166740488) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 113261375783046) (lf 3309935) (lf 113261375783046) (lf 113261375783046)) (node (lf 8120639513) (lf 139654084034686) (lf 8120639513) (lf 8120639513)) (node (lf 16711868617) (lf 792710508217499660) (lf 16711868617) (lf 16711868617)) (node (lf 16712114405) (lf 8707854071681992327180) (lf 16712114405) (lf 16712114405))) (node (node (lf 120407194837147) (lf 878300893853155356) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592287) (lf 9150539909450900865052) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976811344076) (lf 1112510066051481648) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719037) (lf 891809488611885104) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15369412777) (lf 1116999922454822970) (lf 15369412777) (lf 15369412777)) (node (lf 56630687883271) (lf 9298275998224501112872) (lf 56630687883271) (lf 56630687883271)) (node (lf 15369789637) (lf 120958292295760) (lf 15369789637) (lf 15369789637)) (node (lf 141304224686273) (lf 8707863109667572662340) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 1080969475564880016) (lf 1035920282936459304) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8043744303020015894674) (lf 9371972933313251541088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773485287) (lf 9445795890026731372552) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161207443) (lf 3375485) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 7895918118056491204636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117010369560772760) (lf 135799081926668) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2023655) (lf 9445525683944693301274) (lf 2023655) (lf 2023655))) (node (node (lf 6241361933) (lf 900827138461597726) (lf 6241361933) (lf 6241361933)) (node (lf 17114325167) (lf 1117024659453181980) (lf 17114325167) (lf 17114325167)) (node (lf 105785658228184424664121374) (lf 103366106153020) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023726655) (lf 8781650074967428808752) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 11745419399) (lf 1008916280780783688) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 8412580087702768582708) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846534) (lf 1071986465699643500) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3547567) (lf 8781650087062056714310) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3293521) (lf 1122313) (lf 1122313)) (node (lf 16443187381) (lf 900822189719748666) (lf 16443187381) (lf 16443187381)) (node (lf 16443482325) (lf 1112466082901360648) (lf 16443482325) (lf 16443482325)) (node (lf 140753663541424) (lf 8117360102938608271372) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1237015) (lf 107214061830190) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 8264925057125391384604) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967070931) (lf 1112519959240359948) (lf 14967070931) (lf 14967070931)) (node (lf 8523833403) (lf 891797393983979546) (lf 8523833403) (lf 8523833403))) (node (node (lf 4228112411) (lf 1035935127954047016) (lf 4228112411) (lf 4228112411)) (node (lf 141300197728441) (lf 9150593953745941037086) (lf 141300197728441) (lf 141300197728441)) (node (lf 53332690051153) (lf 1153024867290767420) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099734106302) (lf 8781541995173441486908) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 828759099802173576) (lf 1144030866671910996) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 876623) (lf 1080987068354265146) (lf 876623) (lf 876623)) (node (lf 1621351947657871400) (lf 7305604282303086018568) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3408153) (lf 8781650099156684619868) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900812294115631238) (lf 3293533) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1466519) (lf 1135017066924834888) (lf 1466519) (lf 1466519)) (node (lf 14967038163) (lf 990866690986631176) (lf 14967038163) (lf 14967038163)) (node (lf 1859795) (lf 8191237151226128269324) (lf 1859795) (lf 1859795))) (node (node (lf 3825410057) (lf 138551552508028) (lf 3825410057) (lf 3825410057)) (node (lf 103916399665309) (lf 8486367050803601473564) (lf 103916399665309) (lf 103916399665309)) (node (lf 12839492374438441861148) (lf 1112519960179884058) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889361469) (lf 9445795899922336022554) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6509797401) (lf 954870335466537012) (lf 6509797401) (lf 6509797401)) (node (lf 1859779) (lf 8412616109902717845544) (lf 1859779) (lf 1859779)) (node (lf 7181475939) (lf 1153029268759904324) (lf 7181475939) (lf 7181475939)) (node (lf 14167680482238152835136) (lf 9445804925813288452156) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 1433647) (lf 1035953271707844708) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 9298167925027583557696) (lf 13758931085) (lf 13758931085)) (node (lf 1126030764565946594) (lf 7305757404690416893960) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3522857)))) (node (node (node (node (lf 548883) (lf 3522875) (lf 548883) (lf 548883)) (node (lf 97318524493969) (lf 864776900026302492) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513262256791076936) (lf 1080990367828721736) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 69826438324327) (lf 999873890375827464) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456909) (lf 3424627) (lf 11879456909) (lf 11879456909)) (node (lf 16711622837) (lf 1080949682676662296) (lf 16711622837) (lf 16711622837)) (node (lf 16711950549) (lf 1112492471449255948) (lf 16711950549) (lf 16711950549)) (node (lf 16980549845) (lf 8781650055176219508748) (lf 16980549845) (lf 16980549845))) (node (node (lf 981871590655615122) (lf 954870333855924252) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341883) (lf 9371909845535072895004) (lf 8523341883) (lf 8523341883)) (node (lf 9298154428528259072156) (lf 1062946277069520944) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104664527069) (lf 8781541988576371720240) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15302295714) (lf 954870336271843392) (lf 15302295714) (lf 15302295714)) (node (lf 98531217821732469624815622) (lf 8265042160611307880494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 135805524607056) (lf 16443547845) (lf 16443547845)) (node (lf 141303956119745) (lf 9445795923012080205892) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 417811) (lf 1008901983707070510) (lf 417811) (lf 417811)) (node (lf 12544308438262509879364) (lf 1144046261780856928) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9372026984762366017710) (lf 7231817308207136849932) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12147990675) (lf 3539325) (lf 12147990675) (lf 12147990675)) (node (lf 138001528610971) (lf 9371657643955939688476) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376104027) (lf 1112510063635562508) (lf 6376104027) (lf 6376104027)) (node (lf 8658034745) (lf 8117414153830718210074) (lf 8658034745) (lf 8658034745))) (node (node (lf 12684861595) (lf 1026927928028200990) (lf 12684861595) (lf 12684861595)) (node (lf 8657575999) (lf 8264898036627138740254) (lf 8657575999) (lf 8657575999)) (node (lf 140202833862871) (lf 1112510066856788028) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457138711704186634747966) (lf 9445804919216218685488) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1384489) (lf 131954818703432) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 8265042163909842763828) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 6936606350433440595976) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227913) (lf 9445804931310846591046) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205152083657170950) (lf 3490133) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 2007221) (lf 900825488254632000) (lf 2007221) (lf 2007221)) (node (lf 2007253) (lf 1112485874110955528) (lf 2007253) (lf 2007253)) (node (lf 1007699) (lf 9445525676248111906828) (lf 1007699) (lf 1007699))) (node (node (lf 10268893331) (lf 107215269789760) (lf 10268893331) (lf 10268893331)) (node (lf 35738221977629) (lf 7084360458003596869660) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846119067) (lf 1153057303689166860) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 990876586591518746) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606218076311) (lf 1144021519011135528) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445602264933595545776) (lf 1117024659587399710) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510338129) (lf 1112497972765573188) (lf 6510338129) (lf 6510338129)) (node (lf 2105473) (lf 1062952873400860732) (lf 2105473) (lf 2105473))) (node (node (lf 1342130966965370914) (lf 131955758227542) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1679555) (lf 7896107289032050409536) (lf 1679555) (lf 1679555)) (node (lf 7449976939) (lf 8707556831907562078216) (lf 7449976939) (lf 7449976939)) (node (lf 3195163) (lf 8781713150650979549278) (lf 3195163) (lf 3195163)))) (node (node (node (lf 147336437276676) (lf 3277151) (lf 147336437276676) (lf 147336437276676)) (node (lf 1368215) (lf 1026943870007279712) (lf 1368215) (lf 1368215)) (node (lf 14967038103) (lf 1062924286098300936) (lf 14967038103) (lf 14967038103)) (node (lf 2007157) (lf 891789697402585100) (lf 2007157) (lf 2007157))) (node (node (lf 10268893321) (lf 878300893584719896) (lf 10268893321) (lf 10268893321)) (node (lf 139101174472885) (lf 7822320292945868685340) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709890977949) (lf 1112492473865175088) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 8117414165925346115632) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1297089471254331416) (lf 131954483036212) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 11953868501719538221060) (lf 9298059825442386935848) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772459235) (lf 990900781685899334) (lf 15772459235) (lf 15772459235)) (node (lf 141304359002337) (lf 8707755023276515573828) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11142328850567662002214) (lf 1144039662764933220) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1062970472097415308) (lf 1135039060378615872) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389501029) (lf 8707709954294892953608) (lf 8389501029) (lf 8389501029)) (lf 3440943)))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 132503030849681) (lf 1035913685866692636) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839167571) (lf 1135039060915486792) (lf 5839167571) (lf 5839167571)) (node (lf 13503516619794991923246) (lf 8191345235418162102280) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (node (lf 12416524441) (lf 9371846792941266337816) (lf 12416524441) (lf 12416524441)) (node (lf 16711852185) (lf 1112496869495832588) (lf 16711852185) (lf 16711852185)) (node (lf 16443416757) (lf 6936768489915630878746) (lf 16443416757) (lf 16443416757))) (node (node (lf 1286173) (lf 131954482839580) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 9150593952646429409308) (lf 12953575611) (lf 12953575611)) (node (lf 53332690001951) (lf 1153019922709741616) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131228) (lf 1062946276331094064) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6912548903) (lf 1035935129564659776) (lf 6912548903) (lf 6912548903)) (node (lf 127007083520135) (lf 9371846805035894243374) (lf 127007083520135) (lf 127007083520135)) (node (lf 6913024071) (lf 999920071542030428) (lf 6913024071) (lf 6913024071)) (node (lf 9482770506747171569856) (lf 1062958370958999622) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 10134560903) (lf 10134560903)) (node (lf 1466515) (lf 864790094165835828) (lf 1466515) (lf 1466515)) (node (lf 1531287651155091524) (lf 1080990369707769956) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 9372022478413690945710) (lf 8191048000041778364428) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14295474329) (lf 3441023) (lf 14295474329) (lf 14295474329)) (node (lf 1126003273486450842) (lf 7895963154052764991516) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8255168603) (lf 1112511163147206668) (lf 8255168603) (lf 8255168603)) (node (lf 17249018041) (lf 9445579727140221845530) (lf 17249018041) (lf 17249018041))) (node (node (lf 121508719730843) (lf 1135014319085289502) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362543153) (lf 7379508364282998194206) (lf 4362543153) (lf 4362543153)) (node (lf 140202699579551) (lf 1112511166368432188) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985951) (lf 8191237177614407335996) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 3288670217) (lf 1144024269602144328) (lf 3288670217) (lf 3288670217)) (node (lf 4899512329) (lf 1144046258828066868) (lf 4899512329) (lf 4899512329)) (node (lf 8121016393) (lf 8117197971152999383048) (lf 8121016393) (lf 8121016393)) (node (lf 3195149) (lf 1153042459476590672) (lf 3195149) (lf 3195149)))) (node (node (node (lf 92919001325703) (lf 3424599) (lf 92919001325703) (lf 92919001325703)) (node (lf 93696104730989123072213014) (lf 1135012668878323776) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443416773) (lf 882780301741817864) (lf 16443416773) (lf 16443416773)) (node (lf 2007251) (lf 8117414146134136815628) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 117660831580246) (lf 10671546515) (lf 10671546515)) (node (lf 4094074909) (lf 7084387479601361141788) (lf 4094074909) (lf 4094074909)) (node (lf 51133398294557) (lf 891811142845382682) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 1153006175592775706) (lf 16846250171) (lf 16846250171))) (node (node (lf 14966841503) (lf 1008913530592428078) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620096901296) (lf 7379481348182792060968) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8657838173) (lf 990899682174271556) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808609) (lf 8707854098070271393852) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 499725) (lf 1026943873429831776) (lf 499725) (lf 499725)) (node (lf 1794255) (lf 9150485886046581620800) (lf 1794255) (lf 1794255)) (node (lf 909419) (lf 7305703361494888349704) (lf 909419) (lf 909419)) (lf 3178785))) (node (node (node (lf 13691388045) (lf 3514795) (lf 13691388045) (lf 13691388045)) (node (lf 4362543157) (lf 1144037460319125600) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 1071955126732570632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 8781541968785162420236) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393353) (lf 1008913529116033048) (lf 12416393353) (lf 12416393353)) (node (lf 1135012671898730676) (lf 1080973872201269276) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 139103322218709) (lf 891809487940640816) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768237) (lf 9445579739234849751088) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1335331) (lf 878307492936286266) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 9371954888128416448552) (lf 125907840344261) (lf 125907840344261)) (node (lf 8634112179769926238370) (lf 1062958370958917683) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358969537) (lf 999906875724660804) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 131404458762415) (lf 1144040762276560998) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747535) (lf 9372081002112122585152) (lf 7449747535) (lf 7449747535)) (node (lf 139104127639781) (lf 882780299124572168) (lf 139104127639781) (lf 139104127639781)) (lf 3391797)))) (node (node (node (node (lf 1597603) (lf 3195205) (lf 1597603) (lf 1597603)) (node (lf 132504104607889) (lf 810734804009386014) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 9372081006510169096264) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735783) (lf 8707863076682223829000) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237139) (lf 3506553) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 1117024659184746520) (lf 1531963) (lf 1531963)) (node (lf 16711753881) (lf 1112497969007476748) (lf 16711753881) (lf 16711753881)) (node (lf 974951) (lf 8117360110635189665818) (lf 974951) (lf 974951))) (node (node (lf 33537051025421) (lf 878297595452440606) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 9150611967044938924060) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418591) (lf 882808889044140092) (lf 69825364418591) (lf 69825364418591)) (node (lf 9335178535360133824700) (lf 8707854091473201627184) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11342766215) (lf 1135014321366990912) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 9150422829054728552500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 1153042462899437660) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162371) (lf 8707854103567829532742) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3178833) (lf 1368199) (lf 1368199)) (node (lf 1387172460931489842) (lf 131953476108340) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 121510330785989) (lf 1135043461646352504) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303419347121) (lf 6936768482219049484300) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 116558702772370) (lf 107212585435160) (lf 116558702772370) (lf 116558702772370)) (node (lf 4362575931) (lf 1080956280014962716) (lf 4362575931) (lf 4362575931)) (node (lf 14967087323) (lf 1112518859728715788) (lf 14967087323) (lf 14967087323)) (node (lf 8389615723) (lf 8191237158922709663770) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719730829) (lf 900827139132686376) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115691421873) (lf 1080973872335487006) (lf 106115691421873) (lf 106115691421873)) (node (lf 9371954918371161129118) (lf 1112518862949941308) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204578824415) (lf 891816085681651772) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11342766217) (lf 1035944475614822484) (lf 11342766217) (lf 11342766217)) (node (lf 13490512009) (lf 8486403096093294919738) (lf 13490512009) (lf 13490512009)) (node (lf 8120999977) (lf 9445363544462503018504) (lf 8120999977) (lf 8120999977)) (node (lf 3326221) (lf 1071986461069115472) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110512261177481) (lf 3178845) (lf 110512261177481) (lf 110512261177481)) (node (lf 1515671) (lf 1026930675867746376) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248672326) (lf 74772159815688) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023603) (lf 9445579719443640451084) (lf 2023603) (lf 2023603))) (node (node (lf 14429642887) (lf 126456924602470) (lf 14429642887) (lf 14429642887)) (node (lf 95509714830349899919687708) (lf 7379562406379015110684) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 68725987057693) (lf 990890334647713818) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889607261) (lf 9445723842328297963546) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 4362330137) (lf 1144021519413788718) (lf 4362330137) (lf 4362330137)) (node (lf 811075) (lf 9150449844055423057960) (lf 811075) (lf 811075)) (node (lf 17248821471) (lf 1112518863486812228) (lf 17248821471) (lf 17248821471)) (node (lf 70926889590849) (lf 8781650081564498575420) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 7315365937) (lf 1117015865977405536) (lf 7315365937) (lf 7315365937)) (node (lf 1925339) (lf 1080980471687053376) (lf 1925339) (lf 1925339)) (node (lf 15906726115) (lf 8707655911099364409352) (lf 15906726115) (lf 15906726115)) (lf 3326241))) (node (node (node (lf 11745353873) (lf 3309933) (lf 11745353873) (lf 11745353873)) (node (lf 4362543145) (lf 1117019161089736806) (lf 4362543145) (lf 4362543145)) (node (lf 14430150809) (lf 806229005090111500) (lf 14430150809) (lf 14430150809)) (node (lf 7852564565) (lf 1062926485121794060) (lf 7852564565) (lf 7852564565))) (node (node (lf 10404369013426501156891) (lf 1116999920173121560) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1135012671898681500) (lf 8265096193911231774748) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 139103053717709) (lf 98418102501424) (lf 139103053717709) (lf 139103053717709)) (node (lf 139105067180221) (lf 8191237171017337569328) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1859747) (lf 1008913531397734458) (lf 1859747) (lf 1859747)) (node (lf 1026937276696404162) (lf 1080990365681238056) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315693637) (lf 1071965574978715718) (lf 7315693637) (lf 7315693637)) (node (lf 141304224751857) (lf 8191345268403510935620) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1071961176731410598) (lf 1135043458626453624) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966972615) (lf 1080987069293789256) (lf 14966972615) (lf 14966972615)) (node (lf 139104127590605) (lf 8781532959386884407304) (lf 139104127590605) (lf 139104127590605)) (lf 3359031))))) (node (node (node (node (node (lf 548869) (lf 3522871) (lf 548869) (lf 548869)) (node (lf 4362477609) (lf 131951597060120) (lf 4362477609) (lf 4362477609)) (node (lf 1958095) (lf 1080989268317077576) (lf 1958095) (lf 1958095)) (node (lf 1135037413930598604) (lf 8781541966586139164680) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 113261375897744) (lf 3482023) (lf 113261375897744) (lf 113261375897744)) (node (lf 12953526453) (lf 1135043455203901560) (lf 12953526453) (lf 12953526453)) (node (lf 14430052505) (lf 1112485874379390988) (lf 14430052505) (lf 14430052505)) (node (lf 16712114389) (lf 8781641047976964751372) (lf 16712114389) (lf 16712114389))) (node (node (lf 102815008776339) (lf 878304192388087836) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523358271) (lf 8265105201110486532124) (lf 8523358271) (lf 8523358271)) (node (lf 8265136760400524181660) (lf 999897535378866224) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224653533) (lf 8117459201921619902512) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12080971938) (lf 1135014320964337722) (lf 12080971938) (lf 12080971938)) (node (lf 98531217821735768226848834) (lf 9372080988917983051816) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 134706081079493) (lf 122057803939920) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224555201) (lf 8781650085962545086532) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 1080969475564830864) (lf 131952670801960) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1744981) (lf 1080990369439334496) (lf 1744981) (lf 1744981)) (node (lf 131407411994799) (lf 9445804897225986129928) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 8264852999531353325596) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867253129368) (lf 990868890009886732) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2023639) (lf 7231970438291049119770) (lf 2023639) (lf 2023639))) (node (node (lf 6241624093) (lf 954870333990141982) (lf 6241624093) (lf 6241624093)) (node (lf 17114325151) (lf 1135039057962696732) (lf 17114325151) (lf 17114325151)) (node (lf 105785658228184424395685918) (lf 103362079621180) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023595583) (lf 9445732861622180626480) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 15503581351) (lf 1026930679290298440) (lf 15503581351) (lf 15503581351)) (node (lf 4899528773) (lf 9150449850652492824628) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720846502) (lf 1112519965682810988) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3383707) (lf 9445732873716808532038) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926082057) (lf 3342673) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443187381) (lf 1008908580776837178) (lf 16443187381) (lf 16443187381)) (node (lf 1810645) (lf 806229004821676040) (lf 1810645) (lf 1810645)) (node (lf 140753663525040) (lf 8191147079233580695564) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 2080579607) (lf 107214464483380) (lf 2080579607) (lf 2080579607)) (node (lf 4094124061) (lf 8412499009715336232988) (lf 4094124061) (lf 4094124061)) (node (lf 16846151899) (lf 1152998479011143692) (lf 16846151899) (lf 16846151899)) (node (lf 17114833147) (lf 8117459189826991996954) (lf 17114833147) (lf 17114833147))) (node (node (lf 6375596059) (lf 131954482937896) (lf 6375596059) (lf 6375596059)) (node (lf 141300197728433) (lf 9371954882630858309662) (lf 141300197728433) (lf 141300197728433)) (node (lf 70925010329693) (lf 1153057306910392380) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099733975230) (lf 9445624781828193304636) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 483375) (lf 1008923977362178134) (lf 483375) (lf 483375)) (node (lf 876635) (lf 9298167921729048674362) (lf 876635) (lf 876635)) (node (lf 1621361843396739112) (lf 693629114774667272) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3490073) (lf 9445732885811436437596) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900812294652502150) (lf 3342685) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1564839) (lf 1144024266179592264) (lf 1564839) (lf 1564839)) (node (lf 14430134471) (lf 990890333439754248) (lf 14430134471) (lf 14430134471)) (node (lf 1859763) (lf 8707745985290935238668) (lf 1859763) (lf 1859763))) (node (node (lf 1261038683667218440) (lf 139651064135806) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139100906021045) (lf 1080969474154692636) (lf 139100906021045) (lf 139100906021045)) (node (lf 12839492372788973043740) (lf 846773490995847216) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727329366109) (lf 7231970450385677025328) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6510092317) (lf 963877534721294388) (lf 6510092317) (lf 6510092317)) (node (lf 1613893) (lf 8486403086197690269736) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 1153057307447263300) (lf 7181492323) (lf 7181492323)) (node (lf 14167680481138641207360) (lf 891820483728162884) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 3288719399) (lf 131956697751652) (lf 3288719399) (lf 3288719399)) (node (lf 15906611405) (lf 9371954901322555981888) (lf 15906611405) (lf 15906611405)) (node (lf 1941613) (lf 846751502105542664) (lf 1941613) (lf 1941613)) (lf 3195179)))) (node (node (node (node (lf 548899) (lf 3195197) (lf 548899) (lf 548899)) (node (lf 132503030849705) (lf 900805697045331996) (lf 132503030849705) (lf 132503030849705)) (node (lf 184723389923400) (lf 9150620998433449492552) (lf 184723389923400) (lf 184723389923400)) (node (lf 69826438324271) (lf 1062924286098538504) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11879456905) (lf 3506547) (lf 11879456905) (lf 11879456905)) (node (lf 12953526441) (lf 1080956279746527256) (lf 12953526441) (lf 12953526441)) (node (lf 15101239449) (lf 882782497342382092) (lf 15101239449) (lf 15101239449)) (node (lf 16980549813) (lf 9445732841830971326476) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983952629915) (lf 963877533110681628) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228243487) (lf 8412724189696705167388) (lf 4228243487) (lf 4228243487)) (node (lf 9298167940976408625308) (lf 1112518862144634928) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139104664527037) (lf 9445624775231123537968) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15302295720) (lf 963877535526600768) (lf 15302295720) (lf 15302295720)) (node (lf 127007486189767) (lf 8486403089496225153070) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008066820260036) (lf 130853897093200) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141303419248833) (lf 9445804930211334963268) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (node (lf 1482931) (lf 131953073455150) (lf 1482931) (lf 1482931)) (node (lf 1531274456545771588) (lf 9298276029010826690656) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 8855513644349823500462) (lf 7305604284502109274124) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295474323) (lf 3359103) (lf 14295474323) (lf 14295474323)) (node (lf 855787295844221082) (lf 6862945485923151052828) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241869907) (lf 999876089398845452) (lf 6241869907) (lf 6241869907)) (node (lf 13872528070710259515448) (lf 8191201130125690634266) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14832345243) (lf 1035935127282958366) (lf 14832345243) (lf 14832345243)) (node (lf 4362575921) (lf 1080956280149180446) (lf 4362575921) (lf 4362575921)) (node (lf 123710025162911) (lf 999902477677985843) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634616894) (lf 7305793462074738245692) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3288670247) (lf 1117002671837872200) (lf 3288670247) (lf 3288670247)) (node (lf 4899528713) (lf 9371846808334429126708) (lf 4899528713) (lf 4899528713)) (node (lf 8121016421) (lf 7231754255613330292744) (lf 8121016421) (lf 8121016421)) (node (lf 3260681) (lf 999920069864292432) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205152083657170948) (lf 3539285) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 516153) (lf 1008911879311720512) (lf 516153) (lf 516153)) (node (lf 134705007206597) (lf 846775145363636232) (lf 134705007206597) (lf 134705007206597)) (node (lf 111830139851395718072385586) (lf 7231970430594467725324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671562903) (lf 109960827043907) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311925) (lf 8264952078723155656732) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956933029675162) (lf 806241100657721370) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816747) (lf 999883785980477466) (lf 17114816747) (lf 17114816747))) (node (node (lf 12819095707) (lf 878300895061114926) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231151800) (lf 1135039058096914462) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8657838175) (lf 107764152664132) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841401) (lf 1071960072789819452) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 499761) (lf 1117010368419266646) (lf 499761) (lf 499761)) (node (lf 1794253) (lf 8265042170506912530496) (lf 1794253) (lf 1794253)) (node (lf 893035) (lf 8781343808202534502408) (lf 893035) (lf 893035)) (node (lf 3244315) (lf 9445795937305731367006) (lf 3244315) (lf 3244315)))) (node (node (node (lf 112710479126669) (lf 3293535) (lf 112710479126669) (lf 112710479126669)) (node (lf 2023591) (lf 131956428898400) (lf 2023591) (lf 2023591)) (node (lf 14430036119) (lf 1062947927477813256) (lf 14430036119) (lf 14430036119)) (node (lf 8389599349) (lf 8117459182130410602508) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393353) (lf 878307490654584856) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472861) (lf 8265042150715703230492) (lf 139101174472861) (lf 139101174472861)) (node (lf 121510733455517) (lf 882803945067020336) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672121417788) (lf 8191201142220318539824) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1297089473536049180) (lf 1116999922052169780) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 11953940559313576148996) (lf 9371846801737359360040) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369789603) (lf 1112510067527876678) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002305) (lf 8781541999571487998020) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11879702695) (lf 131956831969382) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 1144046259633373248) (lf 1695823) (lf 1695823)) (node (lf 1639378441399517284) (lf 8781496930589865377800) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3457327)))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 106114751733905) (lf 131951865495580) (lf 106114751733905) (lf 106114751733905)) (node (lf 6107603027) (lf 1144046260170244168) (lf 6107603027) (lf 6107603027)) (node (lf 13503584176538449985582) (lf 8707854069482969071624) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (node (lf 16711622825) (lf 8486457120597125791768) (lf 16711622825) (lf 16711622825)) (node (lf 16711950537) (lf 891789696731340812) (lf 16711950537) (lf 16711950537)) (node (lf 9298276040562678857908) (lf 7231916395095520575514) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1946378253) (lf 1116999920441557020) (lf 1946378253) (lf 1946378253)) (node (lf 12953575599) (lf 9371954881531346681884) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701855) (lf 1153018270221000752) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131196) (lf 1071953475720052784) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6912598055) (lf 131954280783936) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 1080987067548958766) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927751) (lf 1112511168515915868) (lf 7449927751) (lf 7449927751)) (node (lf 9482770506746634698944) (lf 1071965570347958342) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 900818891184865332) (lf 1482805) (lf 1482805)) (node (lf 14832804051) (lf 9150621013826612281444) (lf 14832804051) (lf 14832804051)) (node (lf 141303419363565) (lf 8707556834106585333772) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295670937) (lf 3506559) (lf 14295670937) (lf 14295670937)) (node (lf 1126004372998078618) (lf 8264898035527627112476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376087579) (lf 1062926485121556492) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284664) (lf 7305793443383040573466) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684861581) (lf 1144021518340046878) (lf 12684861581) (lf 12684861581)) (node (lf 8657575993) (lf 8264979101420431556638) (lf 8657575993) (lf 8657575993)) (node (lf 9371954918371161194702) (lf 1062952873400696883) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985919) (lf 8707746011679214305340) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 3825541129) (lf 963886881576763476) (lf 3825541129) (lf 3825541129)) (node (lf 5436416009) (lf 8265006138411358617658) (lf 5436416009) (lf 5436416009)) (node (lf 8121016361) (lf 8190984947447971807240) (lf 8121016361) (lf 8121016361)) (node (lf 3244301) (lf 1062971565098647632) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110511187370119) (lf 3473751) (lf 110511187370119) (lf 110511187370119)) (node (lf 1515699) (lf 1144019868133081152) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 1112496869227397128) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 8191201122429109239820) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 123154966773827) (lf 14429642899) (lf 14429642899)) (node (lf 8389107765) (lf 7379535384781250838556) (lf 8389107765) (lf 8389107765)) (node (lf 68725718605853) (lf 1112497969947000858) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 8191345245313766752282) (lf 16846119099) (lf 16846119099))) (node (node (lf 999903581552459926) (lf 131954482987054) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 9297996775047603634216) (lf 565315) (lf 565315)) (node (lf 8657838161) (lf 999906881429028932) (lf 8657838161) (lf 8657838161)) (node (lf 70927023808577) (lf 8781641074365243818044) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 892989) (lf 1035951072684589152) (lf 892989) (lf 892989)) (node (lf 1925327) (lf 9298059838636526469184) (lf 1925327) (lf 1925327)) (node (lf 876643) (lf 792708306576998408) (lf 876643) (lf 876643)) (lf 3211553))) (node (node (node (lf 13691486349) (lf 3228003) (lf 13691486349) (lf 13691486349)) (node (lf 3825639465) (lf 131956697333860) (lf 3825639465) (lf 3825639465)) (node (lf 15101255893) (lf 1071931486091722760) (lf 15101255893) (lf 15101255893)) (node (lf 8389566565) (lf 9445624755439914237964) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 1026927927625547800) (lf 1269787) (lf 1269787)) (node (lf 9298023808194401697948) (lf 9150485866255372320796) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123709890928797) (lf 891811144321777712) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768221) (lf 7305793455477668479024) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 319523) (lf 900827140340645946) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 8486529186987256873000) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 1062958375723958342) (lf 1876069) (lf 1876069)) (node (lf 141304358904033) (lf 1062957271447371844) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 16040468655) (lf 136355549569144) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 9150539933640156676168) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091621) (lf 8117450172732132589576) (lf 139104396091621) (lf 139104396091621)) (lf 3424565)))) (node (node (node (node (lf 106663500726406) (lf 3227973) (lf 106663500726406) (lf 106663500726406)) (node (lf 864788446912512144) (lf 900806796556959774) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14698602707) (lf 1080987070099095636) (lf 14698602707) (lf 14698602707)) (node (lf 132507192058031) (lf 8781650052977196253192) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269907) (lf 3539321) (lf 1269907) (lf 1269907)) (node (lf 4094124059) (lf 1144046256949018648) (lf 4094124059) (lf 4094124059)) (node (lf 1117015867253227720) (lf 76971183071244) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 974935) (lf 8191147086930162090010) (lf 974935) (lf 974935))) (node (node (lf 51129237069837) (lf 878300893987373086) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325087) (lf 9298185919634883772444) (lf 12819325087) (lf 12819325087)) (node (lf 105785658228184424664186958) (lf 1112496872717058108) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872510601273245884) (lf 8781641067768174051376) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15503532199) (lf 1144021520621748288) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 9297996781644673400884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143526567) (lf 1153057309057876060) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 8781641079862801956934) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 3211601) (lf 1630343) (lf 1630343)) (node (lf 12685090997) (lf 1116991673299042356) (lf 12685090997) (lf 12685090997)) (node (lf 14832804051) (lf 1144050660901109880) (lf 14832804051) (lf 14832804051)) (node (lf 140753663541484) (lf 7231916387398939181068) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 116560313385106) (lf 107212853870620) (lf 116560313385106) (lf 116560313385106)) (node (lf 35738222026781) (lf 9150341751067296202780) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853203) (lf 1071933684510515212) (lf 14832853203) (lf 14832853203)) (node (lf 8389615707) (lf 8707745992987516633114) (lf 8389615707) (lf 8389615707))) (node (node (lf 990895282651873420) (lf 954870334661230632) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197744829) (lf 9371846796239801221150) (lf 141300197744829) (lf 141300197744829)) (node (lf 9371954918370892693662) (lf 1071960077420576828) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140204578824383) (lf 8117459208518689669180) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12416589993) (lf 131955624009812) (lf 12416589993) (lf 12416589993)) (node (lf 13490495625) (lf 1080973874214535226) (lf 13490495625) (lf 13490495625)) (node (lf 6778593321) (lf 6493947543058389352456) (lf 6778593321) (lf 6778593321)) (node (lf 3391763) (lf 1153051255569743952) (lf 3391763) (lf 3391763)))) (node (node (node (lf 110512261243017) (lf 3195229) (lf 110512261243017) (lf 110512261243017)) (node (lf 2023609) (lf 1035937875122503752) (lf 2023609) (lf 2023609)) (node (lf 12618104422856248672278) (lf 98415418146824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056419) (lf 7305793435686459179020) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 16107307075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115557187765) (lf 7822284264148849655836) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725718556701) (lf 999897533902471194) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558125) (lf 8707863086577828479002) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6509813785) (lf 878304193998700596) (lf 6509813785) (lf 6509813785)) (node (lf 1614019) (lf 9371810772940340330536) (lf 1614019) (lf 1614019)) (node (lf 17248821469) (lf 1071964470836232243) (lf 17248821469) (lf 17248821469)) (node (lf 70926889394241) (lf 9445732868219250393148) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 7315267597) (lf 1135030264486920288) (lf 7315267597) (lf 7315267597)) (node (lf 1053962173398220994) (lf 8412724209487914467392) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16846266603) (lf 8781442887394336833544) (lf 16846266603) (lf 16846266603)) (lf 3408169))) (node (node (node (lf 13892837521) (lf 3211631) (lf 13892837521) (lf 13892837521)) (node (lf 4362543129) (lf 1135033559599251558) (lf 4362543129) (lf 4362543129)) (node (lf 15101255881) (lf 1112473779751305228) (lf 15101255881) (lf 15101255881)) (node (lf 7852564533) (lf 1071933684510752780) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404369013426366930962) (lf 1135014318682636312) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564735) (lf 8412670146501176623132) (lf 1564735) (lf 1564735)) (node (lf 121510330736797) (lf 135801497845808) (lf 121510330736797) (lf 121510330736797)) (node (lf 139105067049149) (lf 8707746005082144538672) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12148088995) (lf 1026927929907249210) (lf 12148088995) (lf 12148088995)) (node (lf 1026937276964839618) (lf 9150620980841263448104) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7852564549) (lf 1112519963132674118) (lf 7852564549) (lf 7852564549)) (node (lf 141304224751841) (lf 8707854102468317904964) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1450033) (lf 1144050657881211000) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 9150593976835685220424) (lf 16040714439) (lf 16040714439)) (node (lf 9298240007368016167116) (lf 9445615746041636225032) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408183))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 1369129474381430824) (lf 756690508969213980) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 53331750412361) (lf 9150611991234194735176) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399366860) (lf 9445624753240890982408) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 113261375897734) (lf 3359091) (lf 113261375897734) (lf 113261375897734)) (node (lf 12416622761) (lf 1144050654458658936) (lf 12416622761) (lf 12416622761)) (node (lf 16711868569) (lf 846753699786547212) (lf 16711868569) (lf 16711868569)) (node (lf 16712114357) (lf 9445723834631716569100) (lf 16712114357) (lf 16712114357))) (node (node (lf 120407194820755) (lf 878307490923020316) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228341807) (lf 8412679153700431380508) (lf 4228341807) (lf 4228341807)) (node (lf 9298167940976811344028) (lf 1062946276330856496) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224653501) (lf 8191246178216592326704) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15302197410) (lf 1144021520219095098) (lf 15302197410) (lf 15302197410)) (node (lf 98530627489893313900199942) (lf 9150422825756193669166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443613413) (lf 135804584968272) (lf 16443613413) (lf 16443613413)) (node (lf 141303956250849) (lf 9445732872617296904260) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1543577607) (lf 1543577607)) (node (lf 434227) (lf 1116985076229275688) (lf 434227) (lf 434227)) (node (lf 51132995625029) (lf 1117024664016584800) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773452463) (lf 6493947545257412608012) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537345171) (lf 3416479) (lf 10537345171) (lf 10537345171)) (node (lf 138001528627387) (lf 8412426952121298173980) (lf 138001528627387) (lf 138001528627387)) (node (lf 1117015867118911640) (lf 990890333708189708) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2039929) (lf 7305757414586021543962) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 963877533244899358) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 9298275991627431346204) (lf 1581121) (lf 1581121)) (node (lf 123710025195735) (lf 135802303152188) (lf 123710025195735) (lf 123710025195735)) (node (lf 69827243663455) (lf 8781713125362212110384) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 15503515783) (lf 1035937878545055816) (lf 15503515783) (lf 15503515783)) (node (lf 40136939708425) (lf 9298023803242437673012) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108012517094375590) (lf 5682227753418909384712) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3178761) (lf 8781713137456840015942) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205143286557491204) (lf 3375445) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1548469) (lf 1026922979286351930) (lf 1548469) (lf 1548469)) (node (lf 16443416773) (lf 1112473779482869768) (lf 16443416773) (lf 16443416773)) (node (lf 1007733) (lf 8707655913298387664908) (lf 1007733) (lf 1007733))) (node (node (lf 5838675991) (lf 102264245608506) (lf 5838675991) (lf 5838675991)) (node (lf 8389107771) (lf 9150368772665060474908) (lf 8389107771) (lf 8389107771)) (node (lf 14967070875) (lf 1153019920293822476) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 8707755000186771390490) (lf 16980599019) (lf 16980599019))) (node (node (lf 6375858207) (lf 1116999921246863400) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695665) (lf 1080989265498505246) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338141) (lf 891820483057057843) (lf 6510338141) (lf 6510338141)) (node (lf 9445881518900173848766) (lf 990895278289190972) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 876591) (lf 1026938375871692886) (lf 876591) (lf 876591)) (node (lf 1486246157188972610) (lf 9298194943326812946490) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1621361843262521384) (lf 8117261021547782684680) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3522841) (lf 8781713149551467921500) (lf 3522841) (lf 3522841)))) (node (node (node (lf 900812294652559497) (lf 3162463) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1564823) (lf 131955623592020) (lf 1564823) (lf 1564823)) (node (lf 14430134423) (lf 990866692798906376) (lf 14430134423) (lf 14430134423)) (node (lf 1728691) (lf 8781532961585907662860) (lf 1728691) (lf 1728691))) (node (node (lf 10268893321) (lf 878287699444989976) (lf 10268893321) (lf 10268893321)) (node (lf 139100906021021) (lf 9150449837458353291292) (lf 139100906021021) (lf 139100906021021)) (node (lf 12839492374438441811996) (lf 846775148047990832) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68726792364093) (lf 7305757426680649449520) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6510092313) (lf 1008913530995081268) (lf 6510092313) (lf 6510092313)) (node (lf 55531042054213) (lf 1080973873006575656) (lf 55531042054213) (lf 55531042054213)) (node (lf 106993846205060452603936802) (lf 108863664291910) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304359002361) (lf 8117459212916736180292) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 4228259887) (lf 1117018065000661092) (lf 4228259887) (lf 4228259887)) (node (lf 14832738445) (lf 1080989267780206656) (lf 14832738445) (lf 14832738445)) (node (lf 68726792478821) (lf 8117414143935113560072) (lf 68726792478821) (lf 68726792478821)) (lf 3440941)))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106114751783057) (lf 1008892088102420508) (lf 106114751783057) (lf 106114751783057)) (node (lf 184724396580942) (lf 9371981927318366765128) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438291503) (lf 1071931485487497224) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 97316510998665) (lf 3539315) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953526425) (lf 9150395792063801491480) (lf 12953526425) (lf 12953526425)) (node (lf 16711852233) (lf 882803942651101196) (lf 16711852233) (lf 16711852233)) (node (lf 16443547861) (lf 8781713105571002810380) (lf 16443547861) (lf 16443547861))) (node (node (lf 981886983818403986) (lf 1008913529384468508) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341871) (lf 8486511165991677591580) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1112519961656279088) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 990888681219424304) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1368103) (lf 1008913531800387648) (lf 1368103) (lf 1368103)) (node (lf 113812943986823) (lf 1080973873409228846) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892455) (lf 135805658841168) (lf 1892455) (lf 1892455)) (node (lf 9482770506747171700960) (lf 990900775847329862) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 4765048839) (lf 4765048839)) (node (lf 1532083) (lf 1116988374764159022) (lf 1532083) (lf 1532083)) (node (lf 1531287651155091538) (lf 9372063005305799114848) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 9372026984762365821102) (lf 693631313797922828) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14295670931) (lf 3383707) (lf 14295670931) (lf 14295670931)) (node (lf 1126004373065261234) (lf 7379454319987958022172) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8255152219) (lf 999897532962947084) (lf 8255152219) (lf 8255152219)) (node (lf 17249018101) (lf 8707709964190497603610) (lf 17249018101) (lf 17249018101))) (node (node (lf 103914386186381) (lf 131954482855966) (lf 103914386186381) (lf 103914386186381)) (node (lf 70922862567473) (lf 8264925058224903012382) (lf 70922862567473) (lf 70922862567473)) (node (lf 140202833862815) (lf 999902483382517820) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457101795695841518534718) (lf 882808886426894396) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2751782921) (lf 1135017070347386952) (lf 2751782921) (lf 2751782921)) (node (lf 5436416069) (lf 1080980470881746996) (lf 5436416069) (lf 5436416069)) (node (lf 6913040457) (lf 7305541231908302716936) (lf 6913040457) (lf 6913040457)) (node (lf 3326217) (lf 1062970465587003472) (lf 3326217) (lf 3326217)))) (node (node (node (lf 84122371432583) (lf 3359063) (lf 84122371432583) (lf 84122371432583)) (node (lf 466967) (lf 131954281414720) (lf 466967) (lf 466967)) (node (lf 14832804037) (lf 882780298319126536) (lf 14832804037) (lf 14832804037)) (node (lf 2056437) (lf 7305757406889440149516) (lf 2056437) (lf 2056437))) (node (node (lf 10268893319) (lf 109964250185800) (lf 10268893319) (lf 10268893319)) (node (lf 4362575901) (lf 1080962877084827676) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 846775146571595802) (lf 1810525) (lf 1810525)) (node (lf 17114816731) (lf 1062934181703188506) (lf 17114816731) (lf 17114816731))) (node (node (lf 14966579355) (lf 878307492130979886) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231151792) (lf 1144046257351671838) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 70925010313297) (lf 135802840023108) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841377) (lf 1153024867290447932) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 401421) (lf 1135024766928781398) (lf 401421) (lf 401421)) (node (lf 1925325) (lf 8486403099391829803072) (lf 1925325) (lf 1925325)) (node (lf 7449960547) (lf 6936768480020026228744) (lf 7449960547) (lf 7449960547)) (node (lf 3277083) (lf 9445804944504986124382) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10470162573) (lf 3318163) (lf 10470162573) (lf 10470162573)) (node (lf 9076653869361316282518) (lf 1117015862554853472) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 122609976631495) (lf 1062924286836965384) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131109) (lf 8191246158425383026700) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253513) (lf 900827138058944536) (lf 1253513) (lf 1253513)) (node (lf 139100905971869) (lf 8412616103305648078876) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103053766813) (lf 882802291974373424) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852565098911132447113276) (lf 8707709976285125509168) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1297089473536049176) (lf 1135014320561684532) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 11953940565910645915652) (lf 1080987067146305576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772475619) (lf 999907980940656710) (lf 15772475619) (lf 15772475619)) (node (lf 141304358969585) (lf 9445624786226239815748) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 131403519221927) (lf 1117019164512288870) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465223) (lf 9298276011418640646208) (lf 5436465223) (lf 5436465223)) (node (lf 132507057873125) (lf 9445579717244617195528) (lf 132507057873125) (lf 132507057873125)) (lf 3309873)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 132504104607913) (lf 1116978479159509020) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430150867) (lf 9298276015816687157320) (lf 14430150867) (lf 14430150867)) (node (lf 13503584176538181550126) (lf 8781641045777941495816) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5570256915) (lf 3424633) (lf 5570256915) (lf 5570256915)) (node (lf 16711622809) (lf 1080987066072563736) (lf 16711622809) (lf 16711622809)) (node (lf 15101141145) (lf 891811141905858572) (lf 15101141145) (lf 15101141145)) (node (lf 991351) (lf 7305703371390492999706) (lf 991351) (lf 991351))) (node (node (lf 4093878299) (lf 1135014318951071772) (lf 4093878299) (lf 4093878299)) (node (lf 12953575583) (lf 8486529180390187106332) (lf 12953575583) (lf 12953575583)) (node (lf 69825364451415) (lf 1153057306105086000) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445872513900345000124) (lf 1153018270220681264) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11342766243) (lf 131954483134528) (lf 11342766243) (lf 11342766243)) (node (lf 8486466157489772093634) (lf 7084387492795500675124) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449927719) (lf 1062970470351863900) (lf 7449927719) (lf 7449927719)) (node (lf 9482770504547611443392) (lf 1153030364848586822) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 13355786375) (lf 13355786375)) (node (lf 11363716799950966136882) (lf 954862086713409588) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295916741) (lf 1117024664285020260) (lf 14295916741) (lf 14295916741)) (node (lf 132507192107185) (lf 8781343810401557757964) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295670941) (lf 3539327) (lf 14295670941) (lf 14295670941)) (node (lf 1548349) (lf 8412471988117571960860) (lf 1548349) (lf 1548349)) (node (lf 6107586587) (lf 1062947927746248716) (lf 6107586587) (lf 6107586587)) (node (lf 2056315) (lf 882790194729222170) (lf 2056315) (lf 2056315))) (node (node (lf 14832345229) (lf 878300894658461736) (lf 14832345229) (lf 14832345229)) (node (lf 8657575985) (lf 9371783745845017919518) (lf 8657575985) (lf 8657575985)) (node (lf 8265145767599913156766) (lf 1062952878165819452) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358887647) (lf 8781532987974186729532) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10920724719606218145800) (lf 1008922877850550356) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512069) (lf 1080969476167958586) (lf 13490512069) (lf 13490512069)) (node (lf 6912811049) (lf 8707493781512778776584) (lf 6912811049) (lf 6912811049)) (node (lf 3260685) (lf 1071978764487606352) (lf 3260685) (lf 3260685)))) (node (node (node (lf 92919001391241) (lf 3490135) (lf 92919001391241) (lf 92919001391241)) (node (lf 1564857) (lf 954873081829687368) (lf 1564857) (lf 1564857)) (node (lf 52232641470535) (lf 891811141637423112) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056439) (lf 8707709956493916209164) (lf 2056439) (lf 2056439))) (node (node (lf 10671546503) (lf 123158389719136) (lf 10671546503) (lf 10671546503)) (node (lf 68723570810909) (lf 8486340029205837201436) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057749) (lf 98416626106394) (lf 68725987057749) (lf 68725987057749)) (node (lf 9372081034554964132026) (lf 8707854079378573721626) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2080612377) (lf 1116999921649516590) (lf 2080612377) (lf 2080612377)) (node (lf 581699) (lf 8265006128515753967656) (lf 581699) (lf 581699)) (node (lf 15101321437) (lf 1112511166905303108) (lf 15101321437) (lf 15101321437)) (node (lf 70927023611969) (lf 9445723861019995635772) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 892941) (lf 131956428505155) (lf 892941) (lf 892941)) (node (lf 1794243) (lf 9371846814931498893376) (lf 1794243) (lf 1794243)) (node (lf 1007723) (lf 8117360100739585015816) (lf 1007723) (lf 1007723)) (lf 3244321))) (node (node (node (lf 10671497351) (lf 3309929) (lf 10671497351) (lf 10671497351)) (node (lf 3825639449) (lf 1144039659342381156) (lf 3825639449) (lf 3825639449)) (node (lf 14430150857) (lf 1112519958971924488) (lf 14430150857) (lf 14430150857)) (node (lf 8389566549) (lf 990868890010124300) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437673631771) (lf 1035935126880305176) (lf 32437673631771) (lf 32437673631771)) (node (lf 1135012671898730652) (lf 9298059818845317169180) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103322218701) (lf 891809491229130800) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224768189) (lf 882802289357127728) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 811043) (lf 954870335869190202) (lf 811043) (lf 811043)) (node (lf 954875284611965122) (lf 1080989266169593896) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6778806341) (lf 1062958371697426502) (lf 6778806341) (lf 6778806341)) (node (lf 141304358904001) (lf 1071964470836330564) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 16040452263) (lf 138554572824700) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 9371900862525073948744) (lf 7449731143) (lf 7449731143)) (node (lf 132507057823949) (lf 8191237149027105013768) (lf 132507057823949) (lf 132507057823949)) (lf 3506485)))) (node (node (node (node (lf 872488965) (lf 3260741) (lf 872488965) (lf 872488965)) (node (lf 1080969475564880040) (lf 900812294115098664) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430134419) (lf 1080987070233313366) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735759) (lf 9445732839631948070920) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1728659) (lf 3187075) (lf 1728659) (lf 1728659)) (node (lf 4228341787) (lf 6198817663272125448220) (lf 4228341787) (lf 4228341787)) (node (lf 1008923978503880856) (lf 98415686582284) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2040055) (lf 8707655920994969059354) (lf 2040055) (lf 2040055))) (node (node (lf 51131384569883) (lf 878304192522305566) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325179) (lf 1080990364875931676) (lf 17114325179) (lf 17114325179)) (node (lf 105784551419033653416149022) (lf 891816092325429308) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2089087) (lf 9445723854422925869104) (lf 2089087) (lf 2089087))) (node (node (lf 11745419427) (lf 954873085252239432) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 7379562419573154644020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 1062971569863491678) (lf 127008828350631) (lf 127008828350631)) (node (lf 3416479) (lf 9445723866517553774662) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 13355901063) (lf 13355901063)) (node (lf 12685090997) (lf 1144013271063314484) (lf 12685090997) (lf 12685090997)) (node (lf 14295916741) (lf 1144052859924365436) (lf 14295916741) (lf 14295916741)) (node (lf 132507124990128) (lf 7305703363693911605260) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 116560313417874) (lf 107212988088350) (lf 116560313417874) (lf 116560313417874)) (node (lf 68723839311931) (lf 9297915703657241051164) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846135515) (lf 1071955127001006092) (lf 16846135515) (lf 16846135515)) (node (lf 8389615675) (lf 8781532969282489057306) (lf 8389615675) (lf 8389615675))) (node (node (lf 1302559) (lf 1008913530189774888) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 8486511167091189219358) (lf 141300197744817) (lf 141300197744817)) (node (lf 9371950412022486253726) (lf 1153024867290284083) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140203773386943) (lf 8191246184813662093372) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879653513) (lf 1117009268907638868) (lf 11879653513) (lf 11879653513)) (node (lf 110514207752328) (lf 9298059835337991585850) (lf 110514207752328) (lf 110514207752328)) (node (lf 8120770601) (lf 6936669400828223897608) (lf 8120770601) (lf 8120770601)) (node (lf 3490067) (lf 1153052355081388112) (lf 3490067) (lf 3490067)))) (node (node (node (lf 756688309946753158) (lf 3244381) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1564851) (lf 131954818285640) (lf 1564851) (lf 1564851)) (node (lf 12618104419007622332438) (lf 74774777298952) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056403) (lf 882782498147827724) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 16107724944) (lf 1253401) (lf 1253401)) (node (lf 106115557187741) (lf 8265006121918684200988) (lf 106115557187741) (lf 106115557187741)) (node (lf 12839492374438441861204) (lf 1062947928685772826) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889492573) (lf 8781650062872800903194) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6510092319) (lf 878307492533633076) (lf 6510092319) (lf 6510092319)) (node (lf 1630403) (lf 7822320299542938452008) (lf 1630403) (lf 1630403)) (node (lf 140752589668572) (lf 1071964475467087940) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926620958785) (lf 8781713131959281877052) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 7315365901) (lf 1144037459110920259) (lf 7315365901) (lf 7315365901)) (node (lf 14832738501) (lf 1080987068756918336) (lf 14832738501) (lf 14832738501)) (node (lf 16040943843) (lf 9445525674049088651272) (lf 16040943843) (lf 16040943843)) (lf 3457321))) (node (node (node (lf 95668115996806) (lf 3260783) (lf 95668115996806) (lf 95668115996806)) (node (lf 8120705081) (lf 136355549151352) (lf 8120705081) (lf 8120705081)) (node (lf 16711950551) (lf 792710503654096908) (lf 16711950551) (lf 16711950551)) (node (lf 7852433461) (lf 1152998479011381260) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421711769747) (lf 1144021517937393688) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592315) (lf 8486457122796149047324) (lf 4362592315) (lf 4362592315)) (node (lf 139103053717661) (lf 990888681219186736) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719085) (lf 8781532981377116962864) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15369314467) (lf 1035935129162006586) (lf 15369314467) (lf 15369314467)) (node (lf 1630279) (lf 9371981909726180720680) (lf 1630279) (lf 1630279)) (node (lf 130307497681093) (lf 1153030368271532102) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224751809) (lf 8781641078763290329156) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3288719401) (lf 1144052856904466556) (lf 3288719401) (lf 3288719401)) (node (lf 1695943) (lf 9298167929425630068808) (lf 1695943) (lf 1695943)) (node (lf 1135039063399416036) (lf 891787498379329544) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p46465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe6e1cd83f30a820f341e4870307be0f9c7338737151711a429a4703873611a41cd8541079a0f2c1e485350e6e1c0c1db803d07311c0e1f990c089f70e6c1f983c10a8213ea37bc6f70e0619a2457c0370772407227dc3cd07960f2423485370a6a04fc39b803d029e40941cf83bb076e37ec1a98ebf003e045403587b1113e1f2407c809300390e6e1cd84fa8fd3112405d45018796101e119823100390e6e1f783f1080e0fcc2a883df07c615041e583c91f8636546c88f99076e00f41cc839b08ca11b42cd85a109fa14047f087e90c72186c04880ef115e112425348af879e0f343bd86b30d5e09bc334831d0dad1fa61ef8d911b2a3f0c6c983e30e960f3c1e4862f171e1cc439c866904de19ac357844704e2304425386ad01e60a3c14988930122384c5e88b67115e07f418081af0fd207aa280c1f500f607e430e809104de2cec079815d152113f6041861d14bd13ee86183ef07e20fcc7c28f69218e0f9c27d83c9007a021c0fa8f8309fa398a27dc3f1218e0f9c73183f31f0a430c7c184fb0c7213f60ee8efa89f70f241f883ef1ed200f48628083218e0fcc7c283cf0c5a18bc2cd85a10e621ce401e8d551aae150427d83cb07920e64232846d0cd209bc38086af08861e6414784a689f70f9c7318d551aae15041e683cb07760e4404884fd0a020554865870109f619a405284228a03150406681491d760454545816715ca1dcc22284a089fb0f341e584fd0a02432c06680d30942108c866c6af0cd1432e13790270d661e62862c3f1218e0f9c73183f321a23e12861c3f107c20f9486290d3219a0f842038541079e0f341e490c3219618d439b8a5f0a7601ec31750d387ca0f842a885551f0143361f283e107e2433486250d183ea433e0e78efa8fdf21bc3f750cd87ca0f841f783cf0792430c86586350e6e18a41c885511ecd432e1f783f308d23db2864c7370f1d431e1f890c58aa23dea861c3e507c20fcc2a083cd079214d439b90c18aa23dfa85fc84510ca102c1e084e0a133008c84c50bd87d201d285dc3df089e0dda85cc551082121ee437887a8a7b0f8c03a45398a7a0f4c29c50b787aa0f6c29b461f8c3e18641ee50458d420c7c82247458d421d1285ac3bd06f542ce14a81c2855b08bc156483990720f1a858c81b107942be3dd880f10890ab618e82aca15b0c641a547ab91221eaa43cc8a110f142ae408907aa1531a1435a50a786321ddc1a850a584b20d42851c1231d350a8e11482a2915b22bc45650a184ce0d4240dc8a11035427e3d8806aa13b3fc43d85099a13201aa84dc4450a0942661b590978f76203c411509590ce227c41d4815902a205c455509381de01823fac8990fe9201e45788068fe706742d3479f8f3e1fcc83d50918192104c22f508f8d4214ac3a2826708e540fe34f903ea11b11a429b508b848e062a844c4350cd1421e34485f50e25421632f8716a1071a7c14a903ea1030c8c31650658d12419283fc26504ae070a83ec28d0632085c1a546b58d3e0a5435a506f8d3e1ad23fcd06f030d08de1138859046e1e8e3d187f8a0f7089c11b50798d421b143a050778cba163283ac89520e7229c424489b91360392838c53f0abd41263519048a0df17d438c4885882610ba3efc8850fbd41b611786d1056941ae40988979132225a834c6890e2d226e3d0889aa0cf1b1438a50658bea1c52831d0471129418622280bea0bf1ecc45087d4a0bb1a242fa858d0cba1c4a82dc68d0d8a1c5a82cc7a31029415e2b4858ca0ab017c1df50538d3e1a0c82482590d69414634f868705161ad2827c8a70f85413624d80bc910f123c05e47a58f4a221c32647c1909e1f02825d0470f8541262b485a690232044823c8a70fe5411636887448ff71e943fd8252a087122c05e4ff584a63fd43e04ffb9ff63fb2820c1a50c3a16a281fc6810d6940f6330826ea0771b14334503985d202f23e2c0dd04dd1e863d087c49fc708bc7f15037845e1a843688668a06b3bf436f8ef8a06703bc0324fe38da23f8a427c8af109d40c63628742a05f05e40d44b5d8982042a38ec22f055e195c13747198e3a193c38c4b5b845e0ab21a9c6a3034215c42d2434f86a6095c1a74b5796ba2d5c3a98b5a98772fa461d8751187940b604e810aa0571a3c2c650298526070a813c347067e09ba812c469073121de809857b1042170c3cec79d10ed408e1f48072903b224440e502184ca0d2a230c69d08c1407e1f3813700e11fae0f582530fd622643ff501d86be0e6a80dc3e300e51fb644287eca03306742d45017834a15a42d250158102020c031806101b20c841498fe4a0030eb4800501386aa15ec010836ca0230a141a6500f8f6e40364408860a0171a2433450098bb20f72803c4c30cd1401612587168fcb22843f25003898e0f72800c02b00913ffe14783509ffb11747fdc64d10a23fe64538888904b227c4124ff784a61fc47fac8af0ff53fce0df80629fd70c943628fea9fe3227c3e44fef89ae19dc3754fed882611727f5c6a10a5e1dac3a24fe9814e00727f3c4010c613f96351819d04dd3f8e18f82b49fc310140434fdf82fe00727eec3e306f13f6e0d285aa9fb330e42d88b809faf16bc6084ba384f209fc5d14fd5833a1692610c69b0d3a30825c3c2ff06022e1a7e9c03f073d3f4613982b906712a3e139827d151d) (q (ReplayFast.packedGroup 6 0x405245cc6572295229e1f7918a914b0fbc8c348a187de461243bc3b310ed227e202914e9133100487f48918d3a4242447c3fb20490dae1aa836a86df0d541b7436986aa0da21b6c35506d9116e34e845a88bb1a7422e488d8d3a3fb2356c6970d59117e34e845e8e5b1a64396472f8d321cba395c6990e550e161ab838487170d5c1c5438986ae0e22445c5ad1fad08ee113823a8473089c11c438786ae0e1a444c2ff1fa121d611790f690e7205c88248318806455a40bc3ef209d202e40b880a8fc7205c3f147c7902e1f1a407c89910611efe44c87be8fa3203c3e848039142200a04cc8730131215e4398856909721cc425486f914e22223cdc8a70f35219e45388a4906f21bc45c45679122159a414c89110511ffe44f87fe801f227c0074835913e219a326c88f0c9920ce446864c9063222c326456790ea159a1e3c835078d20be41983c6900720c41e34801906e0f1a3ffc82f078d094e40182528ffb200412947bf8ffe094a3dec7fd04a502663df80988f371ef404c400f8f36003a85ac35d21691fce35187f2a0631a8481850418d46410283ec77720f9405e3519016a0331a8c80c50138766404a1cfc35f073d0e5e1af83969fa70d7c7e947418d421d02547c27f151d0ad611782b4856708bc15947498d421d223a1c6a10e85108e1b0842286ef0d741bb47478d421d1a2d3c6a30b4d3f6e3518fda8b571a8c2d545a38d46168a7eac6a31fa9169635185a48b531a8c2d4439d86be0e721ccc35f073115ce1b1857286eb0d741ba437d86ba0df2239c6a508e545ee1ae91a49f1b10148bd465b8cb63e328d5c77b2105308634b8c209fbb0d747ee4881884a1412435c88110d546a62d081a8a34f206c3d451a587be11342c5837ca3470ff41ee5173897e45ca8d0c1ab233f15d40c350bb86be0edc85d519d87663cba871c3df21c542361fd908ca33707b4817519983da09ba441c86f1105465e1ef912786ba449a8cac7210c29464e202919183ea18b28c7c3df06ba11041de8376806b00cc01a826ea31b0e8c01191890819462e00f918a8f5f203c3d7518ba30a462641e87b300d5461e1d4840ca30b0eac206518386ba42ea8c0c3c122ff1b9c27144fb805613ea8bec55b0f2d3fe6129864d1ff21ff28bdc03b03ee020a8bcc28f017145de0a4826ea2eb04a405c5173897a19a28b8c019014a445281cd0390cd1441688283f507ee3eda894c121225120161298817100945be14e8a44a1f31e5487c87968f9722843e5516d802e02f28b5c28d0691455e263814f22ad45a68b38e290232394a8b3c11502463aaa8b2c7a90f6722843d9516386c20f721bcc35d06f1458679886df1e71457e00f9134a2bb007c89ed13d00d5456e4c7899d0ea62662430c8611102207a8acc6e31649455e0859155802202025c7cb8f1d02047c7194b8f8236049c76a4b858d9e1d125c1c01f171d2dc65c18b710ea62e128a9c57503114546018805ea29f1ce40fc862e856308bc18e82b0a29b048408b81251c61452e32e85e10b4e18ca8a4ca55149a1d4c52851478aa6138a8a2c22f0561450e334911306c60f728a0c3a100c144fe12c81faa27b1ecc45087a9226944ee20b8668a1af435c1f781cd03a23d2a84dc557213544e60e080ed00bd44de35385750b8d44d60d99000911322243265133825244c604e80bea25f045c0928ecaa25b0044088512b80260612894c1171c5d449e227837ca24b1384890c85d1079431e0a790c686f70d741bd404d87be4482025c04d0002012a890c35d2242140a891c7b70fb205c2890c44d0876445288fc7950f1e0a441a447c98f92227c40c48539132214a88ec19903f50abe11782aea23700c40448082a1c31cdc87051198062022403151178aba14223edc80f0fb544561ee91138bc2177c3345111865a05b2887c013030d44361428348a2170d741de8378a2130624883c24104dd44168278f9507f23e42827c3f307e23e8a424d04f1091440e00c83dca203037c05d50ff8e7e14ea87ec6510cba1c6a87dc7370c5d43e6340871aa1ef1b2c15750f587ba43ce1b18668901b228440650f1851e0d22877c54509c543b612080bca1d703b413750e98f060d3a873c42501791eee40787baa1cb037c05c50e3888214123ecc8810fb12176450885ca1c3156c29d50df897614ea86ec08521b7021c86cc0310121435e0e681d11e81435601880890101434e09284e2a1a30ed420850cb813a2d72863c09d098e042a862c6a50d4214fa861c3cd0792430635286a10a693e3613086650b4936560e08064971f01ac3d887b3113e22843e487a901f2001c024439b971e3e341cd803d07960f246ca439b9f1a0f7c2a8839b07e23f162aa8fc49f1b15547c6503988861ac42504f8d8aa22e3c1cd83f107e60f042a083cd07960f247c08d631aca3e347c383e7007a39a423490250a6e14d41cf83bb027e05440a9814f0e76166c2d08dfd04de3b0400f811500d61ec422280f1113e12843e486b101f219a404984229b2b0edc8124b8f8aa20e6c1f78b8f0aaa3dba5c7c39b07de0f7c2aa8f9e89f7007c024439ba1860e6c27d8551171d364e81c80ba971f0f7c1f183ef1f36075c73644fb8736430c1f78541079a15447b383e709f63cb43848b3a8f9f22043e74b3b888a04e428344fb9cba077c7b5439b89f60e6a381c6390c5d) (ReplayFast.packedGroup 6 0x3d2423681790a8e49f404e813f029a05ac13780df21d9003e25c919d1e5e3794728801f024601ac3da87ab0056011c07084fb03560d5440e836d0aea0dac213814301ea1ec44128d210b620e2c0c3885102e61e6c00751a1903a404a8cec0991ca248040eb8f4a941b060400e41439ca2379400f84b9024601ac3da881d0f56026493692011e5e050c009803d1e760e9c27d91a106d9050e04c926d24023cbc6f283b3013249b49008f2f0972133c09e8ea91ca2379400f812300d61edc80687d90f6a20743d587b1104a3fc41b58a0d12121094048919d1e92223c79d802b09f6011c0d781b501c2050a8cec547028a49ec0b58093220112e625c8de501323d1c8c1919c8973379404c84b8a49b095c0aa44b9a49a3cec01e83ff073211b41af8f471ca2348c69384b90226045475484c1088a027481680bb003a0534078817904dd12e67a391831e5e493425c8f3aa4f7051425a80f8a49b0eb492652698aba140a926cf4723063cbc7a38e511a46349c9268ea9098249a40898445013a40b405d810f017e05340a480f1049609bc01d8179003a0d841b183cb0cd21b2c285526980560d5c00f909900d610943da87ab008e037c92e524d9ca23d1c08a801f00d61ed440e836d0aea1eac3d88825005649148af91851e963ba47a683e523dd02667288de5003e348c69383a1249a048c03587b5103a49a4797835521320db4212857524f63cec1af803d01323aa404e801d02f249f40a68149250309bc93fc0f121d949f60bc803d07fe3f5c043809103ea07c41058353031a0e7c120846d04dd02666f283a1249a133c728801f024601ac3d887b50f5649a4797835521321094213881d06da15d493d8f3b0132001c01e83ff1fe212c407c813f028a3f5c0438f49012207d410582fd88d2061c1a9839e813300f4728801f1a4634846928d27008e012406f80e101c606ac0d7818d030e090400b817302f202ec007813d01ea026412982fd04de05248ec527ba49a3794934845d86fe0efa1c5c38907160fd422e50dd83f2437293cc405010149de01c803b04dd49a6728801f024601ac3da87ab0f6220941d083b71e7600ac8af8ee9230a3d349348f4b248f0f849235271879a132c264926fa35a0df28bbc14d22ed050e06f8e510246133c6908d251d5204f425880bb0022024c07c813f028605140ae88051e92138442c8403111a021c91d81f51e9949361d08e511bca3d1c9378f3b076e3cbc25c8113022a3aa4260809d205a1114087814d24d23d2c1f2924c897339441aa803d07fe3d1c00f9099248a01ac7a587b10f6a3fc43d5881d06da15d42bb857d24e2001c25c84a9097613047a48ea9028a03e225ccf4707ca10941ff835f07ba12e4754812d23f30274925902c89733d1c6908d25096e03e409f81451e92155c8fc44b7896e12e493ac42f24e7212c419527187ca0d7c6918d27009206ac0d98ee923de061c0c6817b06a6092c1cf917308ca48dc1ee526fa4da0dfc7a3920b077d49b69348f4aa4d7104c22e842f20e62142934c1d71ca1499e8cb858322f645cc1ef835d088a100c2ab83dd0a061b1c8d69265813e494a931d0150a7d49860098188a4bf03c4074826ea4830d7c920525d825a413a92dc0e704dd4966020826ea4af027492ac44501de02ea929c463084549461f2870b08a2142a927c5d92005493643a850aa497142c0879249863a21d2923c58923dd4916011857b247348e40355243853e0a847fc52418bb2468a91fc09d017205f400e523d81721a4c05d523b87ee16541c25239a12e0db291bc5dd246b176c334522387ca488a919c60307ba1b6425484e4a463004c02f522fa2e619a42ee83dca45b16e455e522b8aea0db2914c80310d1489e1ae83e107b948962e98802a447180430287050c854886824862ca43f1194211521d83560122900c3e12401486e2329219813e108a90bc017030d48461f285870b02484290ac4c90cd1458e38586f922e6458c3345213830e005c05d5211a2e6142428286f92111483e18d8874a41b01ac3da87ab008d482e2c49196a41304fc903c40521a9481638285fca4070f841dc92018b120de28ffc58906f947f63cc87970d8a1d228fdc31f0da21d228fcc469216d47de2b485a4a3eb1d9c38b518587ee46128f9c3c907aa18028f8c44906f947be2ec86370c0147b63e783c6a3d706cc1d98049234e0daa8f4c09301f9479e2ee85db23cb10dc2238668a3c712c407e51e1895613828efc82323bb1eec03551db904a20628ecc46d01b9475e4128388a3ab0f842c286050d160df28e9c1cf1dd1472622491c8a3a31a2c38b51cf8c0a13fc1be51cd8e6e14d28e5c26f01af034c06b801ca24f0f9c89350038802400a8e4c3bd06ed471e01b801ca38b11a41cb51c38b9a200a8e0d1a706d946fe1d3836aa37b216c27051bb884a0dda8dcc3e300e146de0f882aea36b12ac41c51b387fe00f40f18086a36305e400e51af896203ea8d6c5830b1619a28d2c8830c25461e7f884b1230e03e23dfc7bf1165462e7f884b101fa461e00587fea30b16541c4482b8c26220c4155157837e017a8a7c01f00d5452e2e687fea20b07d404250ff87fa0e6287bc4050109205640a86eaa1230ffc01e8086a09f027405d50258a764056368831f055d3fb600b80b89faf0ffc01e808089fb101427e4fd18062))) (q (ReplayFast.packedGroup 6 0x102a989c46b01b9473620091cca603047425884e0a46b181c30086c724693d1e2ee85db089a10ec3344d23877e3d1c691930d1b9d348e691800f26024c347735311a30e20ea980c3ef06ae4c342c48eef0b9a228441e880300ea04dc0949300a61f12c4985530d8116406a985c7ff10754c262a8840aa60f46142e592cca60b1ebc422479b8f361ef2981c7370a7146968d28388a6033a4c2588eea9e8f0efc224837d1e8e0e8498085891cad4c06224837d001e4c042c48deaa6030df4980837d0056007c45388a50226045441f87ab008e037c05d809d0b123aba980c5891e814bfe3828502a5fb21d408852fb8b120df48f38600a5f320a441f52f78bb218dc0fa84051f1a488430052e5a242139a969c4030a6d3d1e1df800f08920df4224835d0742075c6458c891c9e36ac1ab83ef0b9a00ac452858b107a20ec4018825095246141c38f4708aa10141ee92d1a432444a95fc4b1100546962d890009e8f075c72c4d9581da3652754c08900e1003e0078f4707d23d2c968800f1d5245060898d249fa7206c1b54f498bb218ba7a3c00f1d52044c03a4f3b87a601f48164f2f892e438a774c09b04dd3aa67548f4b001e348485e4ea9a5a23484692800e900346944004de5a3da03f2693d24301f93496045806e9a470f8c8f84d21801e348c79d8d21257e3792690c00f026e3d1c0948ea922823cbc79d837f1a4e3d246908d251fa63d2c811808b1dd20ecc01092bb0852109c25881450a8e06cc969804b009203840718007005249ec3e68ff10f9620743e9885b10d20db40b684e30aee0ca440288590c9a117c35c8520a5a712c43d487ad0f96206c42e87d901f60db4271816d054215dc19b80989fa7003c969800f025245047978f3b07fe00f46938fd701060c840aa80d925ca3f4a8a0c00f07c64a2c79dc00f22823d2c1f48f3b1bca4bd60448072a5ab1b643024f4d8d96451279dd1411e964b547a68f3aa5e7037c05e5141801e4bd46f28089006204dc7a392d51a4e3d2479d83f506ae04a475481450a8e12c42e688390fa203e400180ef22824bca97ac00f026e3d1c96a8d271e923cec0948ea90a8e00841d392f387ea0d5c25885cd0ffe206442d836d0bd6138a96acf2f25aa3d2c00792f187c611248ff52a3889202f2932c0ef22a1349e6938d2324ca003c960840321aa054488d8089006201cc1e592a325df44e413752ed8382017a96dc3e323914a8e018819f03323fa48a85265801e04a496d835f007a04dc7a38ea9096237949328f2f080611a41cf92e51e960fa4951888f07420084039808b1dd24bb4410881910461fbc7f887af0092012c00380f9027e056c04381e3040d4bb600783e906be37940108d231a4e0db41b58575084a4b9c00b817b02f20d4c92085d9098a130c30286690d1a0634975d02901794b9e00e80ab03154b9680988191fe2003c969803d06be003c09b8f4702523aa42588fd7010604fc07c8093003a07441a981f51dd14b8618387eaa5b749947978de51e764b6c7a58f4d801e0fa409b8f4706aa04a475484b125ca4b9c3d4885d25d23d342ec86010c0a18d497052e987ee4892973c00f07d20e9c015802125460122972c00f07d20e9c01580210aea0db441192a325c71ebc02452e18db2451c7a752db9e76074477485cd001e022c9328f2f1bca0e9c0158021026e3d1c1aa840302523aa425890131032208c3ff87af07ee011c0248f4d01be06ac0fa92db010602dc89552dfa3324b760a88080a5b7003c04592651e5e37941d3802b004204dc7a38355080604a475484b11a46349c40c88230ffe1ebc1fb80491e9a06ac8828f8d03ea08740a9815104de020c142801101794b662b48668a4cb003c1f1835d0806348c693844906fa4b547a5858525ae0f749329236a5af13142619292a5ab003c969901b001d4b4e04592d183a23ba2967d2bb000646f2966c829105d4b2e40d9012a59311b41cc52c780420dac0238425220102663d28098a19318e486452c58aee038c0d79242a13712ec09b909aa37713841d091baa517112494552c3a1aa0c8488d52c18806054c86a5249821e492408552bf81124af61dd8fd0a5774acc1b54fd187fe00dc80e8fd107314ae601b835f0776223a95bc635069d4ad61f3813100e14ace43084b8a56309ac0fd52af88d216941cf52ad8a3e4aae41a885aa5531424282868b0d8e19a2953c4bb07ba4a9625d84690aae0e7c3118534a547003c0d98ee92543022c039529f8da20c7c3a1529d863a043a94dc403029e435294cc8670dd14a5e0478072a52b132c26492938afe1614334510581164412948c56b0bc24792947d00d078d4a363d3882523094a2e1db8376a513155c281528781e6496a87ac6f9246e43d28dec4b124f6151c7f891bca50b00740be80bca5070fe43ff519981024664041527d927616ec4d6526d83ee07e413751d3887a48da728c0ef24d9003e0078e5101de474c936c031011a455a8f0c5570a0946760a8815304dd46661909198a1db0dec0328183018112e62a391e0871704b404e810e82e70f7408786d3055d050e3d9914e8133228c374400f9bca46747978099007a3cec1d3800e813346747978de50766467479781431ca2379400f84b9024601ac3db87d90f6a207404c8d231a4e0dac1b684250aea02740078f3b06be0ffc4478399003a) (q (ReplayFast.packedGroup 6 0x3e0c75e8bcb066215340a28adf154a500e18b940895bb1c3c38086890d161c2c34687ad0ec20f7c56e8f351eea2f2c198855515be0d3c10a818c95bb1c3c38086890d161c2c34687ad0ec21a0406083e7079a0f2406f80ef2806504456e87d50fae1ecc3d5937d1b6e39ec2aa83b1161a504c0254add8662037c0b881690a9a155409f8fb5265e40b429d848515ba0c64a0454138b762c4aa08c331022e04846db8e7b1c6a15541d8902d218e04fc744816f07e21f64a05c8410815500e6f5800f1cae0ec4a01940aa81f0534157540b8aaa4df43d99407907a104256ec33115ba045c0908e34a3470c5c0aa825b06991d86346868b09f21d840604f4b866e3bba508c83d14212b6e1af91a294230ebc205476189ee13e43d6868d0e161a2c34487010e1e1a0450894070ec23cd46fc8331092e3dd47a58bcb15b53d2e1a7821504364ea256dc3b515b52f2e09081171cca44cc75e4761892e1d822b0c5611ff12f2608a937c8ec31a0438787010d121c2c34687ad0db21a2c50880df0a82133c2ab84810ec20cc40078deb1eb206341d883f10356102c982804a8ec3037c3b08f4b1c1a3ed40108bc917961f5c3d58047074e3e4c5cfc03d173d2f2e0b78171028a048476791331cf52f26012802b173e3e4a3b0c0df0ec237ac7ac83b107e2102c41f87ab27be00940158f41173f0ffc1cc476181be19aca0583af0822210c42288370fb61d840b78171173e0d3c5e58bc90a365036064926a973f086c1698b9ea8170ebc5e8834f042a4ea256ecadb15ba0d9c5705409851e0d32a03c49706e950162408398a80704548988eae9423015c0c64a07942e28442dd8a06a207440c0875401876e0dd29ffc3b108214ff61d8840aa7f7418c11c53f987be0df23d6c7ad0d1a1a240c653f5817a3b8e00b81888f5b1c04345870b0d1a1c3c3d686810d123b8a7e6c3ef23193b8e7718e231f9a4fd29fbc3af08194fd60df8e911ec24fce0ec8f289f9b04dc0604ee3a32e3e2c0108ee30f521ecc7e64ee383563b8c06084f9094d3b8e01083a100923b8c7e6c0c1022604dc0358e909dc71ec47f8802b1f52001c060811309f204b4771927b1f9a11a425047ad8e1e1c2c380868d0d161a2407793f30f5a465c7c547ad9ec21eb49fa81211d214fd608b91331dc51eb606f8e2327ea1eb43ec87a90f6600847b0806b1d223ef404583e701be3ca409b832d02e215042a5850509763f329fac1ab0766012a9f9c70b0e0203bc71186890d161c3c7b081ab01be4fcc1d0804b0f521ecc8cb8f8b0042407c748812100d54fce9f98f8b07be0dd29f9cfbd1c46037c0d583b100961ea43d9901f1d2204849be53f18e221c3c2c653ef827203029f6c6710d594fae279868b0e254fa629793e7864a1d1a9f2c3e7027601d2167c2cf05a60b145cb5061845a08cc83053e39e5a076c77a53e18a2649aa065c0cf019600729efc3b10042011a9eec3af076a31429edc22d046602fa9ecd3bb277a37ca9ebc7090a0d4f560898506a7a71f3c42053d18f6620f420653cf8af60ebc1b653cd8c6a4d429e5c3af2473008c91c40d581aa00729e4c59b073d4f1e1ed83d3278b1a8c3508632a7871ae49ac86eb10ce22c29e0c7a30c994efe288888ca77b0ecc1d68f64a7770ebc1d483b51be14eb6858840ca7534eb49d453b98f4622aa9dbc5b5163d4ed640388a2a7670fbc20653b18d461a8431453af807e40728f5c02123d53ba606080bb045a3ba29d6d3ad170216f461b53ad8b7e16e45bb53ab806a01929d4cb67180a16ec60853a788e60e4425353a586be00f444753a38b960fcc3ff47038e6e1c0a292c13f08aa14929d0c11d096203e29cfd00f09c14e7625583f11005143623c83988a0f141c1e6850ca7370c840fd539989764e5e23491cca72b1b2c158539380464c5a9c8c06100c60664943538f8e42148a9c6c3b91fa121861b5886109c14e2e1f48070a71342bc207538787464c229c2c0ed047e02e29c1c02b070d4e06858836aa6ff04749bec02300d54dee2028082a52f0fa494b5379880a446a825c23920960392303d051030917fe2ff83cf0c0d4dde30e9375834a16929b9c4c702194dc600e8407033e09ba9b7c6c70d920f729b6c3b724014dae2fb83730b194da6187872aa6cf004c0c553658746102a9b1c35d07be0f729b0c6c3054545161899144a6bf19dc26e86eaa6bb0ba41a6535b807a0ffc04153598d721caa9abc67704fa4c9e166907a980f1da419186212061300e30d874696d319c43aa93270d590ac608082b096c7300c5b48b650b5a2d8a601cc070b7616d46014c07981a16c4603535587e2102484a851ca6a720fc20653518bb2180a9a7c6c50e8943be25590eea69b12ec20083dca6974614000806aa69318dc202862ca68f0fcc206530786ae4c1a9a2c54308113f9e39b8fe6a68700ac8c29341a5f2228299fc12323124c2299ec55d25fd4cee36c8502a673172436c8602a66f0f5499ad0b70a6a0c943a1529da53a40b2999c02b00420d543d48827107a011c1c3840b01c2152c0b1806b21321ed4935881d0cf60db2998c505014a11f4211532f89764b4a996c3db0c014cae2608504a65300e48135327a0d60ce2992c55923994c8e09b8074a64310d42219236a63f04a4816531d812602f298dd319215e4c2298cc01f262f048c0355315a60a) (ReplayFast.packedGroup 6 0x4a3437181451f16156c7c1543387b218ca8f4c14d013a05ca447c88f0c822b0e0b4855d0c89223e0b48efd0c8215047be87ad107a211442e87cb0fb6223ca1b8f352866091c08c941502d6024c872488f80ea0f342a0813f28d6223c79a902d048e3af425884e309c21b6421282f9017e0a6c8f4488f827e15048168ebd096205142718f830dc6156c7c5464182d23bf432080750ffb04d40e68f348f5b3dd485c88a1284a0e843fe46418f5a3dd41e483cd07ce01b47be8551111e51ac55281691dfa40b475e81451f0614ec5618621180e19043bb8adf065a512a561cefd158607fc0f48201156a3e2456f88990e6e0a341a8546b823240b475e488f8f5a3dd41f38f7d0aa201b40b48efd027e01ec03b946b073622841d0888f1ed551ae41e884510ba1f6ca1b8f3528660464561820102d950ce75e94330956091c04e91330172109406f84df02de1b6419382fa8f5b01bc3d68169039a3bf2a34c6f50cd1223e1af8f75284a223c7c1530580560eac982546787fe00f47eb8399027e519622a851ea60b4c14450546387ce426aa30c09126b5516609f9414a51b044c88887ad826a3cd20b4c1691eea51640b483a1251a35646ad83ff007a0e6423687ad011a019c0799198a85300f4421942911060f1430851c587f64712a2dc4690ec11eb63d68168a8b30ea47b5514183ea022c9ad4169a8b23cd48a081691cca3dd4a2d8129026e3af47be84b12172154441e883b10ba138c3718f8b0c723e241f9945f853a174c8c5545d81be05c2a2dc1691a4a3992a1cc4b12871448689084e2a8b305a47329457826a34928a0c16922823992898c3d9003905a67ba928d28ae086c0468df9226205a43d983f3107a3e2420886390aaa3e2aa2bcf75251a515c41e87b3226249946fc5457881a4ecc1f994559ed63e24a29c1f526b5514698584088ffb3dac9d28f8282d335646ad840d263620f47be87b3229e044c09081151e6a3af4123809d0982043c0c282fb017e0aa40bd816921111f7e3fe87df036d4dee0fa937aa89f13cc05f544d9cca074c79a544b9e6a091c17d5131803e01ac0899319024204547be8f351d7a11141239130a8930a5c81f4bd38eae2f4aa23c01306a64072a21c883288551161fb932ea887174c308482b87ee20ac9975441806e4072a1fc5690b454c169828048a51b083410c81ab1eea06fc6fc928d1cca50f49ad8f6aa87b0eac450930509f54a36039806f07920f9c04180851efa009401e813f1ed60eac450883d107e1f2c3d58049000604a4a0a8ebca00300ac1d6928d200150ee0e78e64a8730a7408f80fca86f04948885435848e0612a19cebd1f0650c609590c6a85f06ec0bc8184a85b026c07380bc959f174c567542b8b0e160433445c58d4e41442e285c1035615d40c6542987fe210c41d8883106a148c28e813f08aa021c1cf81e30b1e185aa13c71f0c2d50962a1942387e2103a1cdc40d07361042a10c3f307e23e12999c3ef26654cb61e6932c861308a41848804a83f101401e859b20395076010941b907a20ec41f881b104a1eac8d2836ca8330fcc207510389960aa488154178b0e16048b953ad875e4eb49e754158962046407c517f824a151c255917ea82700841d8836aa823446c9619390a7ff008c1b5533d87ca0f6c2f8850aa65f00ac1c4488182262202995c01f227b048c89e53159fee4d5a92cc12323bb138c8ee8864a28b0d7c1db888e9e9742740354d2186be223a5ecc7070bfd192625d843387ca4cf2216c4330c9210b25e5c0c911192ece26b867708652ea613c86ac974b00fc92c4b9b87c60dda598c13126552b8e13581c295bb053c0884acf8e421842566c55508211eb66fc83b51ee91d8625d83fb0a690b4e98a804682d31eb438582d3159a05a42aa8ace82d31a2438587ad159a05a42aa91971ee905a6387870b0f5a1d841698acd15ba044c011937d0f6a1edc3d587d915c6037c198854d0aaa05a47da813f01de383499784691f262b9e01583a7008d2b8e346868b0d122b4256ec1130aaa3482566c70f0d121a2c385868d0f5a1d841698701159a2b468b6818a959b04b409b8add15a2037c5668ae30662044c573912326f92b9e0898e891c6a05c43ea87d70f961eac93d8007011a2b3c9ef8db695c70d3c1988bd917ba0d9c5e68ae180b2024256ec0df159a04dc8cb8e6515ba076477e4add82262b3419881710faa1ecc035801f1bf206fc0c64ad181be2b34089833102e21f543ec87b310824df4567841107420ec41d181371ce236dc1af8037111d2b3e09b8e7a959b044c8cb81371e6a395c9be87b70f661f6441e81711e9602346f593ff1a410b4e3b087ad0d1a1c2c34586890e021c3c26780c115ba141425d84c1232e2f2c1698f591d5e1534566811500ea395a169c68d0c9e2b3c56882d306622e848a282c517312b4634686810c9e2b441698ae102ca2e92570d145058a2e6a568c68d0ebe1d4c1698ad1069e502410d831917652b465d4934f064a05645984acf8d1a1a045668ae115a21d7c5658afb159d2b8619886810d122b843278ae315ce45141608ad895c71d4c2dd85ad28222ba45728ae30c3641e2a08c34f0436085455d4ae196361d7c5708b1915f7086c1a74acd8d1a1a2c34486810cd62c4c5868afb159a09e41b38aed090a2c14209842f109a1e8c11c4bcb9e6a)))) (q (q (ReplayFast.packedGroup 6 0x2a22a69d4cd081951de1f29476a9a30e948c254cda1620db2a5dc12d24ad52be3888630a71f0ebc1b690b1268d4b561d79346a53713442f652098956147a2f1c6d30bc528462e9854306aa4e7450850cba12a148a840c545271d413e348858c845708ac11491e29fab42043144f6390320db27b0c35f1ebb0274a23801c9eaf15a47ea4f4f8f624e4a7a2c54f081d22069ff888126f93ce61aa90989de715442704eb3825a432a72dc02b27bd37be1f783ab265d35161f287110c6205546a0c4bb251118c626081330a1502360468f4e81334a1c032408d8132396c0468ef30c620e841d78f39240207747b0408d8c620e848278def1a8202341d48fd11e8934fe2ca8a788c63026472d8d3f1eae1544318883d2976026472d81231a8a35043d9885d27263ce41f091ff0b121094229843f09ce350e91b92d49a7f18c441e87b3209e37bca6880991cb6413c6f7802300d6044c08a92571d6518c669f8ef3295e413c3188dee9a7f02640e78e5a81333d3ca6b904f1bde02641f7929a8133534c04c901f1ead0266a6c883d1076206c3e5885d29ae413c6f78551299a3d7475984b1023213842718677104a535c1d0904f1bde34fc6a18355084e02641dd836d1e8a00040019185282a48247b154d9a9ae0e8420654d7a9a6413c6f794d58062424aa69d04f011237baa68d18f1e71531641e87aca5370eec7a24f5da09e37bc6a28d41011200c494d8f5d298a435488d9391074204a403883e7001e3d5c2a583f10956413c6f7808923723ce41aa807107d23d8400785cd28a1533e41e8408a99b0ef479c54c5a09e37bc044929b1eba0f241ff840500e2003c7a28f6302620d5c7ab84ab284a4ba441e54aba38620f29a2c0a9003944561f89344a09f445479c802107da396c00783b1209e0db491c881d0226048c08a883f1eae3acca5684c1205a053c7ae504fa09e52aaa57d3471ec5413e88a8f39001e0ec41f68e5b209e15d4010883d107e1ecc40d87ab00d6504c9ef80490226109406f81ab242552ae88a8f39001e0ec4a568f5d0af63d849d990b91e8a3d5c01e844507ca42da827d1151e72003c1d883ed1cb6008469f8d43004a001c013802900563d141ff94c5295e012c06f80e3209e1ec43da87b31fe2207441e94130cf652aca568f5d08d20e7c2bd85771ec2532475993471ec6533425484bb01fa3d5c2139242a99b34fc6a1924107ca3d5c2138d278962349aa64c09d029e131c29f8111010e0c8c36886270e8552ae089811502c652aa827d1151e720fb472d802100d64c6408981151eae3acc222904ea95f1ea43d587b3107e01ac08981151d66431ca5754c580563d1401291151e72003c1d894c50f6a1ecc40e883d28261044212854b0aa23d747ab90b707ca15ec7b054c5835600ac7a28575222a3ce41f68e5b004235146a0806b2632044c08a8f571d66130404e810f205a05240c6831d220f528488354ab9d6652ac20554c18956138a879c36121e5426e2d8932e87db3d3ca628f5707ce5304a628f5707ce445479c83ed27fa20f440d9413084a492c75994c92135492e1f38137013a1304925931ea993445479c83ed27fa531441e881b28260ec4010836d0cf620ec41a83551a7e350c25a81451006147c953c5230ac6104c3609274a16f0d7c1ff84bb0aae11a41ee90b70a6a140c952815320610fb6a628f5707ce0fb41f883ef07e63d747a28f63007a0d7c95354c58aa2531408981191d665324a55c3f129555326a628113222a3ce49fe883d1036404c85e8f60a98b445479c83b10042104441e883b10ba206c1b68575298a5322a65c025258d026627187ff0bce158c35d8098a993445479c835520263d841f490bd02523acc25887ff298f138c2e492d4a98b445479c83b100420db42ba83c107e6138c7b186d920263d841f485d90c09530e045937aa97304a48635115a22a52c47b094b90116074477954c18a96426e84d8f5ca97f0ed452f5115a03652e2274c35d087613a488a54bd807a4512a5dc1d71ec152e6a588f6103ae396aa5bc35709560fd43ff54b58c5a18ac19285e1296714bc3a25307875a4c1aa58c58907c247c2a57cf5d295b152c208540b89c20fc4806940aa957431c7ae51ff87c247faa54c3b906ed2cc61f38b30a94f11045cd54a5813a0442971d2e31045528e1d691848c6300c4046937a8c5718c41ea862a9bcb0a742e98de48213027408454a186be01048d8549f88d614daa4ec6bf0dd519f633e907aa2d345348b4549b8a262f2aa4cc4d91109410e24c9042a92f124c05c54958ce641ea5d4c6731751524e1918746a9231d44a47c6b90e59523618d862ea91719e483d5489876648e2a43c8671129521628594838aea10941b754818d861cb2a3fc63726a151f62ba9238a8f70c5c1a6547986362d6aa3bc7110c0520be40e882ea8eb235c00e50ad85221dcc856539186424e42a39c71f08aa14d2a38c6830d691ff6149826e8c83022480f41698c8237e40b48efd039e399404487fd00dd51be11e81c1030951a63809468a8db1c3c334546b812a031407c544b807a0072320c1691dfa1904a1d528d88da16841374ac3825201c2447c3b508191eb62a8840e8c831eb43208ebc8f5b04a44474641911e190409a8f350f5a2b0c7be47ad82d23bf444781130c82150425887ad107a211442e87db09c6) (q (ReplayFast.packedGroup 6 0x79e194820683cb07940f387bca2a703b4120813927de4e14212801722a60da2afdc5cd2a9557e62288668abef04ac08754ed80f64bbc89c94ecabdf033413755e5848202e217ac1d121ba38fc1f78fd105ea078caf295ef1c91579671f81f92bc957d6aa6883aabcb17342bd83ef19020d54452883d10f2206c40185ed06d2134421295e51c850bd6afa82f51c9157d62ca95f387de22949d6883b0002475a17ac5cd0af60fbc640803106aa3f84452883d10f2206c40185ed06d2075436c84d1084a38ec72195e5048e04e418b831d05e957c6073809b01b957be2e585950c26220c4219528abdb051488855eb91065652af4d1771d65579e8318ba8a1bb0ffc1af957d21ba0eeca0854eda9da0552af1c42506d1437686e8e471fa24ae4af155e583aa38ec1238139285a0304a1790eaabc715ec1af957d06aa39141f894ad0b9a20f441d954b273a206c7138e4306d257862129106abbf053c04e811121225284aeec31b03f54bbe018815100f64bba801c14f218e3acca52812b07d60abc2f09002a27300c403d913922ed43760e883ff00623f441dd92b90732407474484550b1e0fc42a594ad108620ec44188352b3e38d486e8e8f2b2b174caca50dd87fe00c41dd901d0b420e64236835f2afa437403281c11fca45dcae955db8a661e4aad0c1c12b4146ce09f91b2abb3005c0c255d7848e4fba888c117222157560a995d383f24242ae8c3370ec9441e0968eb3013a02fc0a4814d220d573eae69091062e0c943c955cd86460c543c94fd19fa25734ab595cf18c20e9c6b455cf87620e8c62c556b87fe55aaae6cfd10d461a941d08031073a57261d783a51ad14556201814f22aa0442ac1c3af2b0556e625895b89fa33f441d795c918ba0e9c6b395cb86be00f420355c98062101c1af95c7874a359aae2c53f090214eaae1c1e90c2957062ae8506ab7f091c09a82f8ab7b091c17955bb82520274123807500de02e41e680f1263e01dcad8524b888a4f9492555b982321382adbc0c10172109404991bcab6b00441f3813116ba01dc038559789964c7a380d5970aba1bd43809089166156ce222924aab6302741e583cd003a4c7c0bc9176ab5f07e40a98fe0ab5b0cdc2a6816cab5752dc42d917eab5312c43d693a31075569e98887acab4b028408855a38982142a86ec0f3250e45dc86e55a184820612acfc145096a147aacec3090c99566e04e812b0171043609884c10219566623a850aab2f0f9c09895858aba5612a52c4c729494aa695483dca7373f5c9cd935aab2b07a43094fd19fa20ffc1d783a51e0607447c94fd19fa20e841d795832822563e1d283b31bfd560e1d28e6aa82300c404494109fa30e84ac783af07663f44ac1558fab1e0ebc1d99583ab0607446ea559381265052ac8c1290211563e1d780892b1b39ec0e88e40ab170ecc6d85589ab0a14143879172ab0f56143809172ab0b1424283844322e5560e1d78e0cab0304840b651e9898247a21c5c4c1071555fe2a9833102d955f60188406844707c40428317044555ee1168231031555e60de824103194876012921d221d459e034914d22cd55dea52813ca5bb00e496e557589620474271512d829e44b47f0557383a637b2ab8c35f077e233aab7c3cd07b6180a8ccc03b233155b60f88084aad71a8c352803d073d55a61f285ff267a1812ab3c1130242459c8638f509b9312c42558dc8aacb0fcc1f88fc2aac70fcc1f78e049c3f150c2a78e1eaac31c442ff555f8a5e14cc250555d80720544235809b01d20372aadc6a3073d48be1f2922eaab3048c25c555787ca17f41ed8502a9bb0f24a6e555587e61022aa9c3ef2aa300aca0e554f8c76100c0fa85d921f55336a6694acaa9b0fc4aa5c4b50ffd55261238ad1031a037c0d5804aaa8f54846e25545831a4d9caa1c2192a830834041553f8766382aa9ece0b1c1e4a0e25585d32505426e3da87ab0f6220941fa909b09f554ee01594d0aa7306f4a825537896212ac7665535896a051407d553389c6139c1e08367081554c6116822f05f154be119822f021d54b606980cd01713f162a58fc4aa5702040a49198aa530e8c206552787464ecaa92c5550119548e1d79308aa4302740958247017d48562659214aa3f053c75954238a96508aa8ec3f30f59546e1b59519a1621042a8bc71107ca11143185515879a0f6c302551387423482a88c83d28494e262a583f12711543e0ec800ea3d33acc09691e8aa1b4e24035550b88ca19a2a84c01b0309541e2018086aa0b08f40c6550387920f543025501862621d2a7fc03d1fae53f6a7b839ea9f7034c21154f9886a142aa7bc6a501b209baa7ac2f302020beaa79c707269d53c6142947aa9df0ec498d519587f24652a76c0e722a153ae0e9800ea9d3008c45283a32999539e96a94e5907a1ecc9c954e386da42c488a54e1a15e1eb2a64c4032991517e08f945ea09709dc8254b6984fe2da2a4cc67f29312b3e1fc8acea70f0fbc9c35343876a4d0a8dec11923794abe1fd92aea54b0fec95253bd876a4ef29aec28526b94d260fa93488acf0d6c2b3549584f25252a48c305292152061859480a7930ff49e4536186164d82929c4c324a544162029104a6470f9c99154df87c60df2a6ec3d50c051f263e4836ca9b7091c0c654d98a821422a6bc575271d2a265438a550eb6) (ReplayFast.packedGroup 6 0x18fc7388a25145a06649cd5003a83a2282771c0c31b6e02447e884051c8e400c0fc96031f1a10140108cb71dc63f5c0408e71002600e4450930504de20f40d5823d103648ac0c44ee380423b8c0a795211d1210942a5951a9dc7091c09f80211c6a3b8c741855121720464a8d883d108a10943e587db282a4bce0b592c381264bca771c247004232dc09c952d04de055425d8ee3103a20fc208854125853b8e09c824706d60db421285752bae02fc1498ee2a587104445085551ce24e5c74850038042020c9ad80131ce22284982883d0356206cafe40c38186400c961808927de34340ea8ceaa587074404493ef039a34ea801c0c31976074464240c38186400c7208f1325863c54b028f112c0e078c1fc85cb01120d5480f8f0f095620042ca960d07fe3c0ab02c031011233ecb05941181de017a961d207011200c49619605019a034c02f9411017204d4b07c1d5001d4b0e20292c301123e3467d80312c164a1c02f560da5624b0c89f960cac0f0224b03911aabcb1c7c31940ed81da5792967c4b52452567a86ecff12829400e0e89002a1ab120c3c9500381863f4473d8d8901124af47c9808920063eec31f85952c1e4992801c0891b1200c41b28405240e3e3496190030382582caff91771f6a034c7679411203e50b4a968faf0ccf109408992ce81873f4486e80c321aa199ab0cc4b1274558360448031258658340fd812904c256c403852b184ce4ac2b02c089080a4de49038f8d2c0a5832b0ac3370aaa05bab08c22d0462062286ac1d12c22585407790d4ac2b0fbc1f88f06a1ab0744b0886412c2a20f440d80890af60da421296172c0e4352b0bc233045a02f2b0ac409295a4a162a88f18a1ab435496180310112017caff80d32509584607780310112584402f561380065052b08c0890062439cb05560da586055486a4667818643747e88666ac0b022401891390252140403850d787e60fbc7d346678cce207441f90d7295a22947d050d78cce581486b8d092c1545f639b917ca1af207441f840d21720fbc86b93e51f355816201911b2582022401883652232400c0fb863f2c09199e333808921aa581e1e480728ccf199cb038f08ac17022420192c125ba57fab03c089039a4fbc7a046678cce581c79385950c7e0224b058f210a9652b441d882529a200041b6960d2c1f406453c560d811200c488c805f092e126c5b785bb184d582e684808908064b0496e95ff24c9581e31f83ef011254a452f88450fb65814932901914f200c404488df080e04fc0e081bb22ee16547708fcb0a9644449f78f5eac0b00c404488df080e0d9420192c125ba446caff805f2006289424d81a514fe46f62da8a788ccf02240188365080a3e3496186671a12400caff80d302a205247908e9f203e3c6ca08942d084a0dac00191bca82305f400e9153879601ca333d153080a504496180891f1a00c402183652006070402e9605029245dc11686670caa19942038d9f08e6163446c88c511a622ec2be84592095581609f815501a658140019607039a01bc09a8eaeac131f2ca0a5607914a20f43e5941500de01cc08983e724f63f02b02c36b084a4a1603983cb2509454e20292c301123e3401892dd22a5504604480312822233c203515386ca454a9f7c13500dd454e80195ff21cf1404039500380be4a1c11682310caa19942c6818885eb567c71a40c385ea391c7e880c31d1e4d1c421888321ba39c41f787bf8b2a5652360c26502a9030e17a86c103f207dc0f184050c12391c86e8e7107de32d465c8cb700623f44452883d108620ec3e587ef104a20d4873808122a60f142eb90031d12152cb0293ef035657fc10380c32be20ca419b8455070a14742cc87bf0e554fbe7388e470a96229441d883507de32dc9f7826f01ce57c403284552b3e11dcb00ce352a42580a9f7ce71114a20f442e93ef048203b4b008e831c6a027405e80b9084a044c2705605866606c41035003806239c420281f703f202048a983c5196e400caae95fea00732dc1b2955d04de0904b008e352a12400ab00ce47039a395c1238e71114a20f442e93ef01da3a0c2a8811909c210948b69434a2a7229441e881b07de0d5440184a91c8e32dcb028e35039a12c48a98e571d06015caff8139048e5802b02d02d0256580e0e68e56a2a732dc0e684b11cae3a0c8a98139048e09bc0739601813602e2873ccb700620d5409f807b250e017c0e095ff22ee05440e68e351d12395caa584b5039203ec12381132a591b060188fe1027e101430482f51c8e437473883ef196a32e40218fd1114a20f441d88451036209441a87db2c020f142e490e71d12152c28f852308ae116438f86c10c5e18cc322858f0e960e24000836d0aee15f4407883311661e84395824d065203940b750e780623f8409f8cb702a2054c0a78e3521ce57fe0e081bb04dd439e73888a5107a1f2c42e83ef196e57fc137824101da4fbc7418551282a0464270809321cd580617a90dd1ce2229441d80311fc20fbc65b83552c0207040dd91771c6a552c8ce8e88ac030bd486e8e71114a00c47f083ef1fa220ec65b8e7100620d543ff95ff2c023a24a5b954b1d0638d49f795e8ac0332dc0a88153029e09bc71a93ef09623a0aaffc83b104a20f440d8179205e163c1c480012bfb467c1b653ef848203b4222916d2b41))) (q (q (ReplayFast.packedGroup 6 0x91cb26cfed2869592eb0294631f5e52e4767955d0042592c40c881f10463fc480687af2c9a59227fec429084e3ff2b26c4b10232362c6c48135048e591403a84250796139427086d90aa656fc17d8fbd05360d0c19e80fd04de024c01d91b0ac9758b4b24c1cd001d59161238135018202fc06f8017009658d60d59434ac5b0db4b16836aac0b37540e88e0cab1b02747ef53f586321d1a965c0470092037c0d593f4a30310e4b024e5b888a575a637d58d03cf030c7e88e5b03ce58d4637964507e64604b2492cb1e3959261f983f128c63c8ab22d63503ce31bcb1f918186aa37741f985cb23023764a56883b2a9636f4a56883d10ba3124625924b1bae45fcadd8dcea3034604a318dd6a3030fcc1aa8551081220ecb0c94b91b7931be0f3963518de4604b22963f07e23c64965d2cb2c8f20f485c564583ce58d48c093e52c8a0fc40ea8eecac8b31bcb1f9634a72f12ac8e1518198de58d40f39181007a11a49cb92cb107a10442a085550aa23c7c8e683cd03aa01d409a8eeaa30331bcb1a81e72301501e40c9012a3035914b1f83ef1e0a15448c09406ac4303c49fa518187de1544010885d1036504c1b684250aea58848c08ee6ac8b4f94b1f83ef03aa3b9ab1fc021275931beb1a81e72c8a58fc6ec83f118de52b2b1fc03d272e375c01e840508d20e7c2c7857b1892312c85c883d1086206c3ce963f06d2170c12080f1084a06ac8b68184ac8b079cb1a8dd307de54a46e983ef18dd590636982b298df0d5441e883b0b9a31bc6ec939d2a96375c9258dbc98df0d548e184a928c6375c2588c6f1b7958d60f396352c81590e0a284b50a45590679393471bb63c9c9a18f0907fe00f41f9802106aa20f441d881b28260db4212857526463c6cb108eef2c824a0c790564186be3c9c234839f06a60074a2f809d1d3d58d60f396351bb558eeaa993fcac6b4c8c78d90b92c6a3c2401e80211a12343441e87cb1036504c1b684250aea588477781252c7658fc79096371d3e04a4ad8d5b100e958fe01e84052baa11a4aae826f2c7b16841cf563b848203c45685639822e58de14e9534ac6b554cb1a93871e3558d6aa994ad28c63c82b19c3f1275958be04e8154ac0b027c9294c6b826e14120f3cc6b03ce55ac0e890cd1af157f60bd857283cf07440f355df86be57f2866c3ef2c09079e63581e7264643349a390b91f8d4336b17883d1036504c21288450fb620ecaef90cd039a0d547a992831eb143367af8fcb1f8e0cb42a595ed024a433477055dfac5e20f4b1981cd07e60d547a985d32686200c7a084a90962577c7575633839a3d7ab18c11924f5079e635932303cd0fb623191cc83cf10140f390b9295a22842088d971f363f042a08555007a11a4aea8fc9239a0e7c9e48737098e130c26285a10a720ad4334815104de090c1f681cd1ea50fb637b834305e5079e1f681e6a203071c10341e7ac5e079a866c129013a44040b841e7907a206ca09802106da19ec41f87ab10861fbc0d985770096012407180e1005207341aa8d351ea634e47ac8427273a175c43787bd03ca079a1f6c83d1036504c010836d084a20fc3d588430fde0fb43a583370aaa43341a787190e9606cc322804b0092081c5ef8bd117d6037c01281e3092a3f84aaf8be90e9a2fb2866c5752c410fb6b17883d1036504c212883f0f5600840d995530096012406f802507da07342ad8d37219a3d021f6c1cd07d958be41e881b282600841b6962d8aea1094b1050cd88d247349e484a109861314866562b888a1574ac3850498d731ac0e88c70ac5300f4b13c469073d58969848e14a4e7104c9398884ac470d7c1ff91e8a51312ec36c928898d707446355181824a46029cbc35f2c453b8e39d86d698d70d546358e21268e20f41f985d3272e4c8c70a4c6b98d600f477194ad1c360d7c85c8e152c470f9cafed2a526993b8e41e87cb2c46000c77195fd07e2386c01e840527ca04d470a8075218e0f346e59415027e11a4848853f0c4e0e7a771d623107a57f440d87cb10ba00f41af8c6d06aa4f9409a82471c2a01d42a89397078a3b8c1b484e109be15d408c86d9031a372c17d923f051e56c2771c247026a000c2128ee3017e030409f801701e24244a1a81f70385588e41e881b06d610941b685752bfa588609a961f848e587605f9603802e062a635ce0318d6549a9cbc803273a12a42588e1b1b9631be0a7931e98d720ec412883d10361f2c70183ef272e17542eb961d0002000c1c3960306d257f4209842518de31ac9f28ee32a4238540648dcb085205147fe4ee3a7ca3854a0a8ee2ac3b20f440d960306d94e5e701883d06aa0fbc401881b2c064e5c1b456038aea07346f58135048e06340c5801702f240a405c5397884a4e5cafec1cd1bd54e5e9f28e1509623b8ea908dca9cb7030c7e880911dc60974134869f2ad6310c6428c9b00422284982883d107e06ac40d87ab28260db472d84250aea037c9fa824719160d2419685bb14a13b8e06195fd1b52008477193972c0e39229cbc0c32bfa36a47718fd12c3638fcb0194ad082242e472285410aaa390c25d93971c95586e010960d87de4eb2b05c4131ff1581e1f993acac0b00ac8015603a59620f2afec1d11dc548ae3ed816c9dc7030c6db80911fa23b8c74783f3268e210c4418e8f1c8e07a4aca85950366) (ReplayFast.packedGroup 6 0x431ab92c14f29495c8e2588119228d4c1e01583f7260d476e8ed953aae4300aca6891db20255c7e36f9692ae3b1b9c273571ba46e5afab89c0312e255c6609491b890e31eec438571786ba101ab8ad45f10755c4e1de9092aceb59d4a1157118aaa103ab86c3bd2e195c3e9d992f923095c369438060a3430ea48d0570b8e3e14d27cac3af1f295c26806917ea5bb100c96e570798fa31ec13757058aa239b2b68c3f307e23a2a842c1232da136966d18da504dd194e3299084ae071a9425044ef89de181292ac13924a95c0638883e52e0155a601187b3103601ac1b6836b022655a2b80c631091251b2b7fc55d0e0a1e52a72d4e5270d5bf641a9208aacf048cab356fb9086220c30856f9888a10cab3cc317019a0552a36c7112cf11bf637e946c9f8b15447e256f78aa63eb281ec65720795bd6a92800eac3b091cb0e56f3824604546e356f19822302c2da8b66aa8f048c08a8e09088a551ab77c3e52ddb11148fc56eb822a048475752c781ea50e409e8093000e4b1a57fcab115fe16d458156e9886a108a846c4bb21195b9e0de81b904dd5b9609081231ea55b8e0908deaac3b0db41b58575084a5872b70c1231c295b7e2228f26adbb0db41b595698aea1094ab456db87de4d929b8d371034609baa3ec3e50bfe55bca3e8508adb300dc1dd80650d6a129a70fce1f1c26152470c50ef8dc643bab6bc3e507163acc18e96d68297052c13756d7aac20abc43a85dd0bf95b561ed850a85b708d416d56d38dc6139aa3ec11328f95b4608a8ed6ad9f21d42ff56cd85ca02fab65c0ef2b355b261239435002e5b1e07780b8aa3354641b656c58aea06aca6d56c38aa655d2a99c6d92a655b0638883e52d7e5af41ed842529b2546ab5fc71107ca1812b5ec7112ad15aee18c862ea36346c4af456b383de5acab5cc12b20595ade116823103095ad6201814f01015ace0f9826ead630db41b58575084a091c09c961cad5f04840918de6a213584400980392211599e1169666ad5b4674b55c03d037216848cd56a9848e536ca1a801702f640ac05f56a7904a1ec2b52c8ad0e595a8e0a78dbead43027493f569f868a087ab4ec71f22921d543ab8a6eab8f0ebcae3569b87660e947034ce39106210c9a34ce199c2338c1375699a01a1392b4bc42300220e62b4ac42502264262b49c5cb0bd95a46350862a89bf12ac26f568f8b1e4912b46c017017d5a2e116822f05e15a262558de8ad0f09045d256858d3e1a843cb482f895220ba946c3fd0f321e543598739174a0e64946901cad072e946904111a42a04429c0d38108195a060f987390c5553ee06c94faacff140c844c443211159f601e8398acf704540a295aca28f1b7c8a352f3a4ae05149795679898204cc284559b848e566a8fcc12d098247e2ad1c12d2b4559deab58d6caceb04548c454cb8022532aa60c5472981596e0cc90b2a25b131c89653d78272141a793c13927ad030e793965b1e26075c06144b7896212da7fcc2ff1ff158be04d962eace70c4c1708874ace30e9c27d566f87ea552a800c1b3200159b68bb90909e9704547a59256acd70cdc0b8563786c605ec00e56078a9a0cdc0b753038ab64c0aaa4c23d04dd3e561d28f948ba3174425987fea73316ec58c5257822a49ea793c3af1e4d49161f99636a19b03bc72d4f278186495cb2d806901223c9c86696071fae4e641f983f11e46053c750811524894e6606192572cb65984793d0cd1bb63c9c1f98023081a20f43d9806b0242552477750cda19a075c6ed81d31dde552420894ad217215042aa8f211e364e647945549804620f441f881b0f564ffc1b684250aea5522866c1d71bb6433478456698c4e14d2b33c28504dd59762229520a4af030cb2e965b00464ae40eb8f2124ae4624a56566587e23f2ab31c3bb2cbf00c4819565d8186596c0eb965cac0f008cb2f96071e15598601193acacbf008cb06565d9e120fbc8c69257822604540918e9f24ae3c6ab2dc1cf0185596601e83ff203a595e9ad81a5273559561fc954aaca7112c12580bcac6f172c309562d88aa04fc904530f8ba64c3ab07c0212c65581612080c0ab7f174ca2854cf8fae533aaddc3f31c3956de941883aa497470c41351a78d4a1a8429c48018b2a07a42e98800a34b389c25a91c2a34316542e1411f8dce047c2714fd1805600848d24c6fa95610323ebc35523851f363b6903083cf0c541a540c39fa2030c0f38c6f0fae3c4cb0295bf1e221f3478791a71d32492c007917f2342217a925ccfd19f656ea8d3c119234e003c8bf885b1fe258da8d3c1450a8e008409a962d048e56dc41180df0f5e469a3e6cf110f9a492c74c47cda7ca003c08b963723421f32adfc7d72c0a518c7878f13080652e474c81192c1e0084b168819103e208c7f8900d0f5e56fab25c13f1d6556c608b96528faf5814b2581d10fad469e08c804702d6001cb0487d48faf3ed46c58d8900424c8c7d78547234e003c196812525761094b298ecf013a04a489980bb0482037c0b887d50fae206c3d592c7004a56c2b29d5ed0faa1f2cb1b51a79b16362401095bb2c5a469c7678819000e051486e51a7804258b48d396518092011c0d580df2ca156fe25880f5026a091cb228075084a0f3427084e50a821b64adf82fb05360c4c07d82b5027e1b4429d564b83a2592ab28c1352c9f)) (q (ReplayFast.packedGroup 6 0x172c30490130af60ecc410881910f61e74b4986d92a8e39dc373800f250639e4accc469073e56261a99528aa8f00f41ff835f0c121114aa384690aae0e7c283858f06a617047f486a70941551e2228e5f06aa327cab58e792caa441c717553ba33a5cbaa94c247286a3d5c0c545e387fe0d7c263814f294a178c1ee534ba6963f5aa70c449076e0dec80e944723ee405c00e82652c5e42427b0c3ff076e00f47b054d9884a5482a68d4e1263146ce01e83ff203a163cb3e845507e6210c41d8883106a49148d9851ea697084c8485307a832210c42287db110605ac8d99244a58f1544935c54b1d0148ce3d2884708614686acc8508a30b15bc2d250978d2219a2629cfb30a8e3ee2627c325212130361f9963e979f1194b744b8da2ee09bc5b2c1f1010d2a560eb8e6a8fc3497c8b647dd8f5646c22e2d61910750b6e2e2808b20464fbc80f82db07ee39443ee83a90fc237ac70a8551081220ec037945f0252372a3f0c3a907ee0d5c3f081d51bcd209e0948d248fc31544204883b2c3207546df9283297237a23eec5c50116408c9f782db1ca2003c0ea8e0c8b8b0b6c2e287dd07520e847288db12402075c70647dd8b8a0b6c72881fd104e2d940eb87dd268e20f441d87b3104a4614000806b29625b823eec37f0c12460c22791970aea50fc2ca9347107a210c41d87b30f3a20948d085c1230a0a04000802f005a01ac08984cf06ca0d5c0db87dd0fc241cc3d0842d01ca4ba454a84a91e5d2d967288595171a2d946d94b8d9ca22e349058db6971b39446208c43212e07546d548278b8a0b6c7288db1104e382409181d724663832413ce51232e317463090970b12003c0ef8e0c8b8b39442e283a92e7917162e282db1ca2209c5c68bcf1bea4d1c091883d10761ecc412934a979f0fdc0119347231a20f40898c0d2d5d2e367288db30b2a2d962a8972c904f0dfc72883bf0b8a0b6c1fb83570c1236c462f8c5b1c1237cc09180230b2a1e9c2e98af103a6003c0958dc509624ba43ff8839104e20643e894d124764ffc1b68007005a15dc92b80fd05423ff23efc5752bc5171696383a906fe39441df92c705b618240fe85c50f4e49ac6298c4f0b2a22946058a5d1076086410d8213104a2d945e78b8d230a064413d8301005a1f7a935c2db1ca2075c011926b260e536409c94d72d8153661fb918d022a5bbc6df530787ee04848c6526b80460fdca94918d107a044cb718c0d903658722e2c37f1ca20efc26786091b5a16543d38c0b260e18ec6dd85552aaa20f4421883b1036220c3ce8825159e1714a68923b181a000401686a924d60daa983ce511b5a57cc6db52c785b60dfc3048e511b6237ccac783bf0b2a1e9c0e9800f0272551c57847a7a03250fc1a9818685b71e9c045901b26860b6a8edd71526110b6e3d3808b20464fbc16d800f03aa3dd28b2c09d02791e9e9a187a6905b045475c47a785b61e9c8b283ad03a6003ca5894a3104e20b43d987af263246c409c8f70a2cb52c472f47a785b61e9c8b291db03ae5cec7d751db83ae3dd46c48d8b212d46c600f8247005613ec02381ab01be59328b2cca3193e397c73d90971cee4c1c25584b11cf250c47175097848e04e48c1844f232e0f7c0608583092e56223d3c00f03a6003c0ea8e7a85b70b6ca2b93430f4d3c9e010813907ca1c44b6e8819103a1ffc41f84a929b24ff2406c55d1e4d1e9e16d85d30f4e0e9c015916523624c6484b880ca36300841d383f706ae528c413881b10065874258812b1c5d45961d3802b1cee476c406c24700420db41b5961d0aea109408992cb22ca4df23d3c021074e5ac441187af00420e9c01584d1808e037c72d42dba6860b6c04590231a4a04a4268972106ae3b3c258953a89a3022c811901f2e423eba16dd343001e0b6c090974685b7003c8d885d3074e0fdc1ab8e772e9239e416d8e2f0962517c1e387a710321f3c96342db8806003c0928021074e0d5c0a784c7294a0a6c80a853b0a7e11549c18827101a206c401836d06d615d421284d10ab6120473f8ad106620b6aba4c357095654ee97488272a7546c69a191b0a1eb100c25d8557218243d2ba2c29d2e8546c6b90800f236244a4ba29747a6fa1ec4412953aae8b46c400785d307ee0d5c73d8ca3193e38bc14e97431cf257a620190f589760f9422291811a821c2c87a51b1801e074caf48c9f194602747598077088a47e492e83cb01e246c2ba1c4b523da54d2af4cc9f19460274759812d029211148fc80bf079209048cc95e8ae830f743859236ae7f4e7441e9114ae7b0dfcac783ad1be55ba605296e8ae1714ec23a853eaa7b053c04352339ca216541fb83570c1248048ff85d32466122423b886310b6220c3ff953d0c2212a4201970aae77528cb53931887ab0f542ab846326694b7e20192dea5a7131c0a792d2ae6318ecb9855578c76555ab9cc7112ad1494e0529252a6770f7c8bd93f90aea160c2f6917326755cde1d09308ae6b217427355578aba1c141f29557264217f2b99c3e528d95cc638285fea94700aca51572f810e082c040572daaaa20f4421883b1106209491d845507ee0d5c2e992e92506184425484b11b6a1c7c6d38403029e14fa919c3e11ca23174630835d084a479caac8e0b0806489c91984a90c7613842a98e10ae57220c56757299cd21c847315727aaee) (ReplayFast.packedGroup 6 0x333409284b109c2138c21282cd28ba585a40acbc5102a1d8468080312e2e33b4a7280c319020fa47544a01898e455240ac5c50ab61d8468085c50cc2195412f825506a2344c95c8c9919ea12242248ced07465394640813519ce1c5c19886e317a91d862ab85c480db29040368d1304be09541a885c5045e08b440a8a31146628d417f8331092e122424a8ce7140228dc51e876102b62da42af8a1b2abe28fa40ac81504be095403683510b8a024452a85571762340468986610caa08b4673871706621b8c5d34a558122157c09b9060948320541da8c488ec3155c3b08a0982662e8240acb3b0b8a122464c406d8b8a20545048a550122312459984890aba3404036848d045a08cc8ba406d9a0a097c131822d199a05545208119028a0eac1d88aa119ea33b4036928a9667295440a80911412171459984972c2d2cce624822d173633b41d891331481295640a8a5516662cee59d957c9a1300c4b8b4c9981de585a59dc22d06be0d744b08cf5074633b2599c0592c2d295650488150b8a109452a855d1a0129562e285411666044c08c8a5519992cce68284ab09c221943dd808900623204b8b939319d92956a9783d72af92906682825f04c608b46668155028a2cca504c55b0b8920562e2855d0ab63404116822f1462171412f82550ec220548998c8102462824095834919ce0aec5194815845a12242248a3519da0e8c1d88cf51892203601b90928ec3341412f8263045a33340aa81451435171612f82550b8a1d84406834906a220542a8854b14aa3402507c6792939205612f825506a21d2c1a482b7190208bc1168a451472205453886bf0cf234242f286e911521fd411d48158e120bb46808123141d20363b08c810b8a20346738a41102a34042a88b3b14e255ec64c8d130e0e34260eb8d089933198432a874b0e2617d45364b3b845a28e4139822f148a195412a8b3b228a222259dc679215520562e2880d1482339c117822d099e2cec5228a3919321afc33c916f102a22228b7c65504aa45163a5875b20de29ba64cca710e121c443228a6c9677339c2aa854b1a262956682870909762cea520cce7045e08b45208a33149a15542a8854b1a2634043848a530d7e19e437588a91146225c4568ba92902294452a876f149d20362e2822f045a203464aca41058228ca5e2d2b919e920362e28761190220342a88d010a96341425d83311a265be40ef8d08901b08bc1168a45057228e23b0c5c50cc2195412f8255045e20341a48ce7203e34042a887610e364e2c094916f199920369f785c58b8a20345d8c13527b6112467690bd018520364068d01046208cc640809100625c5c67694e519ea0d7c00e480d8b8a203409d906097431304a974b9982762a563889530901b2a54682854b0b8a097c1318c81101a0f94a368ccd02aa04540a2813915492a562e284bb28c63204048880d231e4ae41f2871119da33d4281850906aa0e8cb4a480d901a02422e2c5c50aa234042a58d050976155468996f90b8a1544680854b1a0a2034a318090901b463c0618cec8ec308bc1168761101a2f1415c8bb0901b08bc11682bf059a2e623b0c22f045a2e845da82c317c51716673825f04aa0d24117822d0b8a2e841608bb48b8b08bc11682bb05922e620dac3e5246a1c2c2ff414185b639442e58a9507e617143b081d71b5e326464a880d228a39b4b8287ad107a20ec41f885d0f560ed40ea8e4f286238b4b0c84b1023246dc8c5800506b600241ac84e109c6050435f80490cee06d40d7959ca28b0fcc2e59183089e465c1ef83a10aea103441e8879251217b2406cdaf07e658fc72e47618b8a2a542e582db03ae39bca11883d107621743b08e5d101a39b48bf8e4f2c1238b44cac4492a412036a11883b106a20f443c854b07e6172c227919707be15d42f686d92b4638b49678145096a044c29185070e42157473a47619ca236bca11883d103620ec2e58355282659542128e2d2a42178e0ea8e4e8b8b2a5401e880d03ae26548a28e510bca18246d68355075e1d841f58db30bc615446d385c52aa926560eb880d007a2a548a285e50c121d841f585e3007a0ffc1f98d2108d20e841cf840d0b1e20f440d91b3132a404c73051b3a02638aa4cac55113291d8601e83ff0b960fcc69084690aae0e841cf8761081a163c38f96fa901b2a5430481d729c255ac2e58e51101a36b46208db506aa15ec1d794ad107a20ec40d965506d2369c2129107273a36ca406c3f30b96551c41d95f7101a46cc6068e611c56582608c92cea367152c41e885d07e658fc73084ab22fe46cc72695210922566a406c3f32bee152caa3883b106a172c2229609181a38ac0a284b5259e148c08b9729101a3932b04d56b071608bc88355f7ac7e398aad3d6891bcd4c1e08a92ce932b04641f985cb236e56a4983813f02b63f5c848934b041e26528dbc1192b4d178ea18814f294a178c848865d236d57ce00493a2aa8f508c9a383b11cc53d7609081151d492a5616d8a951ca23d740eb8db0a9c300f41ff835f29c13d760eb8f5d2a8d54ee01e83ff2ad606e40de953aa59f3fc4b2a800b24f53d7601e83ff06be172c30490bb228a0edc73b8e792cfa0fe422a92cf1eba38ba967c547028a4b3cacf800b2c1221a2154c09d055257daaa3c1d72a8d578e092971caa8f397c1aa803d07fe))))) (q (q (q (ReplayFast.packedGroup 6 0x7f40614b33865a241a54ac04703fa28fe1308255046208b40e18184947b04d429e4a3783664c12518c6650caa08c4116901b0b1a062a440c44917351d261f1928a8e3720eca0c466182722a520a1c231045a16240c5406d837e5ada023c06d0e921c6c0a1835d046208cca258047076a28dc023c35d1ca2198432a822f045a08cc2038025008e31a46208a3118ae5c946228449017a02fc4408c6507be460c8cb84bb0aae04e46a0934d090a17cc8e68714910339441f78357261212c441e883b1006075c41285c918da0e242c79348808f011c1168233089202f406f8881009606acb5b48818f5620fc4504829845a08cc00f8449017a02fc06f81132419011e1ae8407004a08bc64b8d6f003e5c946698115229e1ed43d5804701be28fa40ac5ff0db2138a0a1c71b0e9201b4728822f102a0e2c0a18c511aaa323c66884bb022a453c3d887b3104a20f441495cb1a9120a67288c5105b60fbc01583ab070e357c20584550a8215548e68d62828708bc40a838b1ca2572c0a18caf1882325c16d83ef197e586c65b8b332a9e20a4663883f0aaa4d920a1c4cf1ca222046348d6f02863372440ce51099e075c51e83e506aa12ec5a783b11102334c08a914f21321ecc212883d08220f942a085550a061c146bf48818762133c1f793330f66206caa988810a824d925a7ce51146218dc2ec947703a6313251ecd7518da337c0a1c3a3022a050c9994a1b87ca490240ac2310466205450d8ca7191e28f47288c41192e2ccc97c93869437394450d8c511aa64c643d9883d1ca24f7485c4a1b902a3944118823314363194a728a3d18ad286e1d88a1b16774e4c519c7b32c8d286e1d8866504c208bc6c88d972e4a336c08a914f0f6620f459d8a3314352ceeaa78acd1b3520560a0881503ae329a40ace51045e154440a8c511aaa323c6af93192e4a048c3db8cd1201a12c4aba91470db21b9c6b18d19165f18e41a28a418e6e156c3ca48158aa2098412f825504c608bc1aa88152e4a075cb8384b10b9a572c64b83ef26164d9240ac1d7195d1c6e3a4806d0cc21954117822d0466022c40a81f5220a4dec9ad813f204629045978a012b6a367c6c893ef025244cc2a88d2f0e3602e424686e714e12cbe811901f27de2cbc6678d1f1a3234dc69483ef0b9a4e1c08c9310965f075466f8d971aea356408b829d270e4f4c8d74a41a61a01b251fc22d04664a8a40ac08b046208bc11988151402368416d8a3d1add2056332826104be098c520813f02aa2054519c03d255d2056045881505b6334c2e983f3203e46dc6b548159af6022c81193ef147d1d26036825f04c6143c40a815514661d2404591051fae407c50dcd9905b635aa3a4ca3304be098c28781550a960fc4728823104662cec3a48c41143628f45184a1b822a12d40a2854b07e239440fa84052122315c1ab8b2f143618bc38f852310d21f2c4018b35839254d250dc5d914352cbe31b8a1b83ae31b23a4c4b5028a152c1f8850f0cc2097c5d88ca714361d2464b835705b632fc0fa8405165e1d1459a8637082252ac65b4b3586ae18bc31585d90b1e32dc9258dee965f08bc2ae8b35038a2cba3a4c50f0cc2097c7eb934b212207d41078749197e050465b8b4f2dfe331a5a7c721169d2ec608a9389229d2cee66d8e51188a31ec130825f04aa098c59d8ce103ea424466983ab0816418441e811302852cee118823305b628f46694a3384be098c28781551ca208c41198a41146628f459d4a3384be098c2878155148239441bf8bd518822ec441e8a3329592ec63d9885d03ae2ec46364bd586ae0dfc25583f10756445498d883d1076200c41285cd16652cee2a583f1045a315c64b8cd32636048c8a783b10f621edc6a48ff10fb211249794a41811644147eb902327de28fc6ba81d51a3d28fe16d8da303aa34f2518ce5118e60b6c62b481580da28c440a8a3f222a20f442e87b307e239445208b3b18da2ec46208bc58116408a5d8d3932ab231445b4c42523fd2cee42e84ab1ca245fc8e1835516d2075c6204a4180da28c440a8a3f222a20ec412883d10ba12ac1f8931b2b96290459d917f16d2325c1ab91c296d3022cb8c93ef1a312cee599808b02525c649c58d589667325c65b82db1bde32fc550c58f14ab07d420285d90c6e18b2520c06d1462205451f83f12636572c88a883d103608b4a0984252266554464b4a3f846208cc1d08a3f07560ec451e822d046635242249201226602fc6ba8c97022604ac8a78d1f2e121eda51fce512b9628ca51ec35f289528de7288a338752315a518c22f0715286e72883b51881205603688151436329c045812900e20f34a974a1b9ca231942a583f1045e08b4119801f081620f442287b30fb601ac0898121021234a409f968b064e43940b748159ca20ed4632476182622e82036c06d06be101c01e806c8b8b0d7c1188233238d01b667a806d07560e8c6248d0919d901b667a85c51a0a08b4119806d18921d846809115193203bc41e84250172217408984b88ec3111464c406d845e01b4680838b199a11143b08c81022a229a3b0c13727b501b62e28d0507e201b41169115263620f4640885d0f962ec46738125298212e416184252a6a44cc66645c580da17142a087611a02205462495cb19ea0fbc1d5931b2612320441e884510ba1f6c5d894b919ce) (q (ReplayFast.packedGroup 6 0x395c69d8f5f03ea00f498d8f531a6e453c3d9883d27fa52b42aa8029011a4a943814d37906234dc72b4d3b9062395c1f992d5107a1ecc9be8d37add6098c6f583b11062395c98d8f531a7634dc08990c7005252b441e881b2bc2504a418c2631bd6030c1d88eef238e20c47af81f529864d6c0128f4107de50749b248319e66098c6f588311d5e3bbc1d8835507e6174c205883d1076200cb2a84b10052155c7a94f3384c637ac06188311d5e3bbc8e38f33027e0ec41b28a59203e3d4c1df803d26f63d7c1f985d3236d3cce7eb91051e820b6c7af4eef8a96154401494631ea520c609480c30116098c6f583b11dde52b441880289ddf098c6f580c3076234ec69b883d107e206c3d59413084a02748998ac3299602ec1e482892a553bb695c80289d5b0274b754e55801e0eac1fa854b1bd258ec79a4de987be003c1bf80432306348c0d9943d2646395a699c83528cd1c0e20087029a63075c0e78eee99bf0ebc00740298052337c7288eec9a5f0fcc2ca88a51a5b57ac4214cdf99be439a693cc4104c5337e66f8f3307c647240144cdf99be098c0144cdf988200a68a28f591a5e395401492f11e6500a600780291e7e0fbc8aa8d271ea24c2441f87ab1076209441e881b19be37a2693c0291e7e45147ac8de9001e32dc9058f32805334bc72a802926463d42014cde91a5e395487d9155001e022c77681b30e923ccc01091451eb234b4698855121725464a8d883d107e15f42bb84270f961eac0258049217a038407180070052044c0948d271d5934be6f4800f076a37a400f924b1a5e4c5c7a84d2f9bd2492c8a791451eb20f94697920d1eb6073c77682db022a3cfcb118eac9a5f34bc41e881b1bd2007c8a28f590aea0db42c48f329a5f45147ac8de9001e492c8a781131a6634bc8ba84110a8248428bad1451eb20f940079175241b45147ac91ef2419492e0078de9003e45147ac87b50f66207441e924b254e3d441f292891e660db42ba93471eb647bc0d98eeca54f28cc0075289a28a3d646f4800f03664d1c77692471eb5492e3da87ab228a3d646f484fb1e7e492c9b68f32a49743ec034924b0121331e0bd859b198d492e00787b5103a37a400f836d0aea1ecc41e91451eb228cc7a883e523de45d28e3c08b018545568aa8de8a28b43ec0eb8e5501160744776511780d2024287dcde921f6445c7ad914507ca0fa47a88e55238e48360e78eeca3bf007c51b51c7801e4dec01e8c891e7d45167ac91451eb2445c7ad800f07c63ccc01080c326f600f4b068f3ea22f445c8e38e54a22f445c7ac800f07c60f9c7998f510762030c1aa800f07e6103441d8d252c3204a475651c7a22e075c7ac5117801e0fcc1f283e907c23d4472a94ef1e6543ee6f4800f21f63bb488b91c71e6646cc7ad934326da3cfa8e3cde921f63bb488b915506ca55c4007915500e6395401083551a5e46cc7ad83f325aa4d0c9c785d3107a210c41d8f3f0ffe1ecc40d888326b60ffc254914f06d6078c0f881ed07ba044c26984250c2646147a885b10b5a53fc99e8a25052a29fa8d9d37b007a4bda8bad3471eb545be9bd8f8d2651445e88b8f58a2ab0ed4007514583ae395288bc1d700e6395287dd0fb1e6607f406181cf2046395287dd01b21cf073c72a42d387de0eac169482b8b2a07a441550e58c523f545c250e188ea2e7a86cc337011942ae30e9016a0c30e9caa8500383be4fca3a1c62106461d0a7e8c01300c5368e106911c9b4330ec6d08c3f8eaa30fa6d0c74d17d530fe3ad8c3e9b3f0c84a7b4d9b8e9e2f826ccc74d0ea62f8a6cbc209051a079a6c8c02323be0dba312c625034a46126bdc7bb262d0aa626582a895972b2c3184d75811646e26b7c705222d35ae23984a09ab315d4a6f4d558cf620ec41a84b52b3e552c0a292a69a7b55bc2844d298ad2479268fc02306aa12c43ff87b1191d3416b9c883c9a0304bc4184cf5829e14ea676c4c3098a0f6c20087370c6a4f3430086290dfe4b62670c707279915961f784b106ae200c41d88251bde15941d59383107e1eac40d885d0aa2046427184e10d76104c33b87a5108e10c466fc0211fa20db266ec16d057e530266dc12f00e9334e01895068ae306842b885a6959704e404e96cd07152b263c4906e847309dc11c42cf859e334c56482bb1595334e16482c115a5033e06680cf0101333e3a68a52999b5a745394cc78bb615ca286c48f0a1932fe0e28a42996f00ac1f783b1200532be1ae83df2699329e04183210101325e1f287052799323e08e806a99130eac1f7931a990310048704c7b8aa659aa639c12900e931b60238d4c98d34d046f74c65807a0ffc80e4bbb977607144154c578b1e565254ac40121f520a62ec83e52699098e72880c2808f011c0fe82630186315c6ac835d080e098c62b804703fa030c6ac8d0918da2a54012803d1aea0eac41444fd807a13f480e4a95952a098c65b8c5783a2011a624c40518923f82626c5a70c65312686c808497ab040c09e4263952a011c13181cf039a3222131ca95189a050c64783af152a011c0fe8bd504c604e46534263952a011c0fe8bd50226098412f82550462098c2a8943502565c1c25881c3082220f442e8c4909c131360e780469893109464c4c418112408a54aca95006202248734bd584be0954117822d05e20be43838350969f) (ReplayFast.packedGroup 6 0x632725c35f24820f741a99237049606126d0c0c3217a1c6a68ac71b05a6518c792471b9e2e392c68a8f1f02463c9c78682d31e4a4ae46ef914f0f6620f43db900d0e363c047a892390aea11a41fd8da1018600f4a30839f268e3cac2ec861d0bfa1544a994f279c96345478f8f170e3653947804da19c96345478f8f170e363c046d094e51e19368678b8e4b1a2a3c7c09182d31e4a4ae46ef914f0f6620f43d88ff10e363c047a88f39084a11a41e683c91a26345c01e94612aba0e7ca6493471d463cac313926d0a7e49fc09f95929a2b1c6c78082d31e4a344c68b95e90185344626394a52d724092409c5d90802489a38dce4b10263ca41f091c907c2392c38d8f1f1bbe4a2c78b8c891e192b0e2a890d0902717946d0471b85a63c9422784bb07be1c6c09c91e08e37392c905900301190b4e1698f0d1e4e392c38d87491e011c6e7938e4b1e2e0b4c786871b1e3e3cd46ef854307e2345468883b127fa008441e883b108a21743e5881b0fb60dac2148427158620d42558119028a461c40994c09e6b02247774f279e6a3c9c6ef8f1707e21c6c78f82d31e1a42643db87b3201a20f4aac9309084a0ebc78083e1295142669c992031e013cd67938ddf0e363c7c78b854307e20b4c7868f2901863c041dc8b9f08aa3cd441e883b10ba20d48bf95592b3e023421295211d453c9e7938da09e6b1c6c78f94251e2d3c9e7938f0105a64db47864f279e2e1c6c78f83f129dd1c6e78b871b0742460c1d78f008e370b4c78690e70e363a8ca56883d0f662f247258137295a20f41aa84b507e23cd4a56883d0f662f2485e8e4a8e370b4c786871b1e56130485d8a1b01863c0238dc2d31e1a0fe478b871b1d4642ec78090991bbe0ec479350998e364262793d0bb1e020d542608f1706be030c1ff83e507ba47a42e48f268e370b4c786871b21cf42ec780471b8e360e8425a8f1707f20d54a568f3fa44a20f238dc145096a3c5c2a591831e021c6c7258cdd804659d238dd1831e023c5c1fc82d31e1a407c22e80891bbd182e9d1871a88bb4ff441d8b9f106a5192169cf1708ba3cac8738f0105a63c7c8c183bd2686377a169cf1721ce3c041698e4b0a7a150c87d82d31c960f8c79f83f50226182c41d885b2376102a305c35707ea1174795854302260b4c7258135011a04a47518cdd028a3cfc41288350112148c6ef860b0756511266ec1452caa5d0c3e9885b19b943ee169901b1c95439e78b90e71e3e0e8c79f845d1e564454876cdeb1079439e16993231c953cfe1698f3f1c9511761698e4b08ba3cfe2558d35a6463c7a22ec45d107a0b4c72583f51a26345c78b8d351bbe481c04493790062407c9c897371e3d34d61d594ac88bb3cfc780845d05a6349c725445d9e7e117469a4f3f85a6392c1fa83571e7d42de4408f009a6b0b4c72583f5216e022478b8ddf0a960eac015840b110234d478050b785a6392c3e590b7026a04a404696391d4542de9c580c323723c02409c6bb028a54d4291816b02da0c2c15f827d0672204c2ea880e85a73c5c85b8ddf0056007c2a58bb119120b4c7518f1f01be111492e50b781de00c428790b71e0211248c783bd216a157c8199471094d42dea7280231e3e59d484cd4bb1d453d7e38c8a709eb7444c6574f5986be490423483dd0bba4cd2561cac31d453d461d88ddf07463d427a9c4431a813d4695c8f0c9e8307e47f04f3fa5e23cd68e18f289b43075c7944d399e2e471c6d0802107663cd43d487ab103620fc1b594ad084a3c9485c93051e3e34e47864f35a17a2b0c7518021076601240038137026a3c7c04694390f9e210485c4ac39b422b0c8e38f33825242f26d0c3e90185367e35f86e9276a0a8a378c1991b3d1bb637686470de130fe116828704dd2e5e16a82c7172d2e7615d82d105922e7261dcda1187630fc5f64f2f877200dc0324d3183a634c26d0c71f1b4136663aa8d98941f0b0c5074eefab964af2757c1b923353ab61ab966e9caf0ebcac74e55825214f26f5c35725d1331e2c08cc695930a445644a31813a4a7233fd023146108e633f8238979f13245e74d099a124e326f4c63b17b1362601995f089e3011c6c444e989e213a269dc229248534e601e90b69a6f0fe4a144d3587665072639c3e125f520c6a7293328acb174c96694a2812f025c00743c18d9a0f7204bc0971cae15946f58e511a61025e1e080970e923cd22b2c3c1012e3cd43a483c1012e3cd41db93a5005215947a983f129a2395a2b2c3c1012e42ec79a43c1812e3cd42b283c125b6395a2b2cf411bd60eac04b8f350782395c1f183ef10624c2441e87cb08920ddc6918a37000615940148c732c623aba2b2cf4107560fbc984883d0782395c69c8d35297215947574831812e3cd47a08de91ea50f067a083c11a6e20c2640c4c7029e320269bc0971e6a0ef48c78069089203bc69b813d017600448764d37812e3cd422480ef013a02f485a835d00622832418c8a71bd50f0608980971e6a3ab4b7596e50fd2460c2608f2e812f098c6f583b11062395c04b8f4129ca4ccc7a98e550f6600a49be951f2dd5025e1318deb0762030c4188e5706aa34e469a8d3b1ebe07d4848813f1a6e0f041f88029029e3abcb759239229e42645c187b10f6a19ec7f887ab01f603e40038095012e4b149ef4d3784c637ac1d880c31062))) (q (ReplayFast.packedGroup 6 0xc4c0b9902d16b505ce1e983d702e52a9618982ae95472a8c5528b050a362c52552c5150a262c2a551caa515461444555471d890a4074239419b82f21c720cbc19b032d339636188ad03d24da2418c0891a1120364068ee71b9e3b944188ce719ca5352673cdcf1dca20347738831001e0e846748eeb19ca35ec4068ee707de373c7728ce91dd6339c01193ad012e400c87a80289b9f20346748eeb07be463c6918ce923063baa406cce91dd6203485d8ee4901b38ec6e783bb101938ee6728ce91dd6003c1d88f591af7407c71d480d99ca2032674cce9001d355631081fa9a8717841ee48659af62192674cce91dca0ebc6a18dcf1d2638ec9c987b3107a3552749cce91dca030c67290229aab3bb49844d4399d23b941d780c319ca3d648118e3a99d333a41f191c919d235544404ce99c76048c6748dcf229e33ae1da8a3299d35c4c672c45d19d2003c6758ee519ca3bac22e93930f6620f4776952299d711740078e931dce0fbc6728eeb011238ec0918ceb19ce34c41f0920123fe16241d0842508a610fc6a18d349d2711741dc900908ba003c1f883b9173e11540448e3b19ca3bac091855100620d74778883d1076217441a84b92b3e109474996632b1a42d2778c00f19ca1eb4775445d8122003c6e790991dca00847e988311dce0d7c22e8ef107e63ca49c780970aea319401e90bd06a64b9a22ed0991dca030c6728eeb21323b946e783b100423c040149115107a206c1b685750a860fc44188ee707d2490425485d91fa611743008c65027e18748484f01a1323b944188ee71b9e0ec478050999fa6373c7ee800f21323b9c84d8589012d426e1d5835719ca3bac84d8ef1268e20ecb0c853d02523a4a84dc8a51fba2e6c1f1835d19d6339c84d8029080242dc1ee84c3098a46b285bcceb19ce4a4284dc3ef107a0d5c67293971dd542660078fd31fba2e6c3478dcf19d6339c1da8c65173e15a422a84170cd240246728eeb0aa20fc488a883b106a567c9048e93027e565a7e9c3a11b9e33947758d551dca0d54010800f077e3c042a891c700520fa41f884ab222a533441e883b0aea42f442e81130252138c74986d92a9617243024f0188d20fec1af800f1b9e00846728eeb19d6339c2a891c7007a0e7ca5c955d1d2604642588861084a42f4a8c857525ce005c1a9817924fe57541374d5587c60edc6914ce599ca3b9484c8ce51dca3f4c71d94a706fe3f4c71d83e71a463f4c674c0891c7533967e98e3b011220c47738dcf001e3f4c71d91c707fe0d7c01083b106aa0f9c2678ceb19d2339c6728f01005252b4a66883d1036504c2128d551d2613040988bcf2e82142a7e9d117231e3f4a804d3a500513f4e0078fd320123b9a7e9cee5001e0ebc7e94173879a05ca84cd0bb1dcd40261f78ee5074640247499025822a4632804d51f00d202440149003a31e3b94a56883d0f66190471d8bc929763a4a776c3ef07e23bb47734d5587e2152c6aa94ac9fa7003c1af80c307fe0f947e9811523d23a4a7e9d37d0f6620f49a394ad1fa53d660078f5916763baa7acc00f1eb23b9c1af802120062f2474980c307fe0f948f450038f6a1ecc40e883d279e52b496a80971fa700a44148ef09eb3010c4184f2ba13648e250ec145143931ae2278c6a9063003c1f78dcf074e008401588311dd6506c9c348319b9e003c01083a71e5638ec41887b300d62f240898e93218e00a47a8d55329593cae267800f00420fbc1d3835719d23394a3195b300523a4c2a594cd295a20f46aa8fd29e5358fc0074f27a632048c89147fd87d2074404b40cf880a00c47c6806100c6329c06787fc9e4b3c940eb8e4c9e4b003c0eb8f2507de1794b1f82631b553c960eb8e4e832f065c00e456d8ada007278fc6cd0e813c5e09c96bc9e1b0f9425d87050c92142421281131e713c061f483fb06be155c25d8f5907ba10cc2ed8435088648ba751c3552505392e37182d29bbf10148044da18116368481180969b4336847258de29b43003c6d085cd011600f47eb930d1bc20d546ef8ea30742348401495a7096a4ad46df4ea3827e36842e6808b00de01cc751811307ce20ec6f395a7230e5a8a751cda1011601cc1f393091bcd392e2e683570116003c6d08ddf00de01cc1f38de7096204a46df4ddf8116003c7258de300e6406c1f38de11bce0e8c6ef4e4b81164d6c0f1803d298637b4401887d00e6408c1f380971bce49142c78c650742377e2a894509b430fcc1f78ded2282378a69cc7050a0d34d62a892e52611345e27c82ed0e313456331865d0999344e297815496d32da45bb85ad16f52da62dd85b5186520ae09a90bc82e72d6c157809d099605ca38dc5d310550b4e78b8b6907421c6c1698f251ea242da5b4cf170e36344c7808b691e3e04dc29e4b699a263c0438d853d0aa2104438d81291d46154425881131a2a344c780883d10ba2da42704d159e521c6c69a871b05a63c94a5c8ea31a263c0408c84b10aa242e441e885d09c61b9c51e808c9a271c6c68a8f1f0aa20b4c79294b91d4604642588d131e1a4e1c41e885d09c61b641aa83ef1006172406183e91a2e02243028ddf0aea0084a8c4d17a0461c6a689c71b05a63c9468a80c307d2100c01e8f351bbe4604234839f1b4201cc38d813507d20b4c7928d131a2e34e40d58e4b07b61314a158605200a) (q (ReplayFast.packedGroup 6 0x409c0bc833f2dce061c32c85691426195c364c35d0b19196610796e715890b1672b93bb1ee5066e57b82c715a9056632c819b0436083c53a8105016a08b405480b1049605643648a4909b20b1453bc53d14fa45a2162c19b14ea086c107865904961b24054822d0589292612580a9045a1a8c5249057030e05e42b8835317022dd2524c0a906ba0edc2b8818715ea0072364c0b5275228bc2b4858d06ba0ddc32b83c9079e2e0431785a482b3092c05880a90cb2066c10d8a75020a02d4116838b02b21b249d4918320ad1b2611680b5020a29d40cd8659015202c4125838b02b21a8c24b8507149214141eb86c90cae409c38a4a4987be0b120acc21b145e136424b850702b2438c16241598d9212ec38a833f02aa29245a58159184d292652485b5169205646124a4996de056459646598336086c53a80b5045a02a432c93a9142628be52496f10b6616fc5bd4a138b0202c4054821b041e041451790491426195c1eb810e945f28bca5085a4945f16842ec83fd170218ba509c20f0f4e41242ec8265034e502438181551fc119668ff82c489b32c8c9db8aba858b016410783bf294255ac84890272805066e53a8105016a28bc5be82c50d2202c40378a7703361364a0181090cb22c8455685f5281245a418c848514262c3a556c0b516fa0b1434880b114ee066c26c8b21145e1964a01806f020a29d456b8b8115592c8628390650cba12fc9b58504955b1c640848b21142704248b48aad0b6a284a590c48522d22c3e29c8aa300512b5e13294088cb31a442b4940904ca16942d386370cb113660cd82c503021a445be8a750c7613642b48d090cb30edc2c644d9858a1a44058806f16fa066c53b80b50f06141c53d87770c7618e419f874b05122c845178a75020a08b407784d90b1a0efc32c8ba5205e599a26cc485051203bc05880b50a0e01bc05481fd045a0edc69184d9229a29f65829271021d13660378365161e0d7411684d915ae043c5068a7d24e12b5e1ae822d02aa460450691ad14fb00ec58581df1b4a0b6c6bc44d9955a2a8c2da84d914fa1afc56b4b0fa07a2b1601d902e833729dc1628691016204145908b7d145e29d405a822d158a1c7c5878b6928121d2c3c1819a96d32bc40378269062e0cfc0848b6922d2141c908907720c92bc657885b30b7e2ae25b4d1ff16d20dda587ca77058a060405a8569161e2de416286a3015206045be8a7516fd2b1653b82c5015206045be8a2f14ea02d456286a30ad22c3c5bc8b7facce5024a508d0896f309945bc4b0f834e169c1ca849c958b2b1418c877728112bc655785b515e129de1628691015204145908b7d016a08b43c69409280609a418c849714ed2b1653285b30b7e2dfa53bc481158a29dc2c08085080a18f253bca770b192b161bb918307920f348384a778bde17d452383d30109291e21186d70cd11b0e1ae838d8bea1632162c10516422df45178a75071a02d4116910f0162061c0378179170229dc1628497161e15c41a983fd28090b165358a470ea61b0c1628ab7158a2bf414085b50ce21ab458b889306a622b43049368858b2e44162808c9723409c3c1850716092e0635083192ccd2df65908a7504412de60549637268a2dde1af85a696d70e4c87b85a8964328bc53a8211164246f45124b21862a1a8c0d29666945f28bc1088a7e94935bc461c85b7170128be0828a2f14912bd62b486570726169a517c1c5145d2af657a8abd0b6e2c8253dc5f706e60faa53ac2150306085c53a838d871a041410481bf042a085c2ba80b514f64d6c5b54b7587fa18bc1ed921f22252dae1448209042e08b41df888b1fca40643f983190bbe1014317488b91162b646054a7b816202a40dc837d06f60f241e68497021e088c0428c3f21860552513c571030d0e365138a7b0aea083c10d910f0da6288c35193450cae15c4b33838d16cf0c5c0434a23944627d253dc575030e05e453d940328120c545b34b698c7a0f241e7863296cf15d4887807e96c7045c71a4b5f83aa393253dc575020a08b481386a30da602c431d878300de29ec6458b5583ae025a513c5752752086c5138b5e955b2d5455682c7157d2d5616c82c516a9289e2de85b9144d2d7e53085bb143d2d4e55785bb15e92c3e5b18b0f0b5e16f42dc8b7c961f2c3c2d985b716f12c3e5ba85bf18692bfe6028c330b6630da56cc5b918712b1e59085b1157929ee53d82c705b22ab42dd8ad894f729ec1628abf0b762c9a53dcbc70b622d5232bc1a10cad288e2dd89448da72da47ec8c368caf069c9a2410586260a24157903d0076041226cc4d914fa0b6457f8b21161e19dc1408bb320ea1ab226cc5b5150a0b645818b2916262b1c5d9830f2d4a211a0cdc4d90cae16dc2da8af5172230645fa8bfd182e136c187860f0cee066a32bca5d0b7e29ea26cca27144616cc5a98b61155e2dac5b68b5f061e183c26c866d03370b649e1417382e6066c5bd85af16cd066e2d885bd181505ce5bb8c050b6e30ca082cce905120c4c157903d069202c40b98b5b020a528411686572dce1b4c32e90152812066c9a281a907a2342431785a29a1318e4a1f818699d30a2418982af207a193c11683490cae5b9c369865d10ea066c0d18211030e4d141ae83cb19cf180c2c64b0b997605046614b05960a32ac0928c8a960b048c0908d2a82e7) (ReplayFast.packedGroup 6 0x295416d8d8c962f179456e86650caa1634abd4add95ea394456e4a8b8ab62a2a56ecaf516362b7458b4b19891e12243cc4add808e2c6462e804703ea1014417806d163a0f3c3178d831ace1c7c56e9319212252f41db87b1027e36145cf88350a8e11542904b1d808e4a2c6b34b1986fe2c6258bcaf5008e196c6c682db162d2b7656e84ab1b092c6e57a90bb163320bc023866504c2169c6b382db1b1a29540eb84f0905f011c9868c9e8cff1eac2ba8425259501b633f81cf00da2bd233fc67f09e201b40e88af48cff011c0368cfb193e073485e8135001d01b633f86370cb601b233fc04709e219fc0eb8c9e80db01b411786370286011c62e8d4d1b1a0ecc58c8d6706be01b40a1804718ba353401083550c6e36342e9866504c208b401e83ff255e55146c285750bde17dc1fc836d105e0f7258cc5d306fe16541df8bba962f359c587c3b718c915961ab83f70ac92c365ab8b710ea21d6c3ae8c2e9613007c8004b078a8e482233fc67f04325ada581c75b01192c060238d6695ff239457ec75511c12bde0238c9e95eb011c67d4af38b5a2382578c5b313cd2bbe0238c5c95bb08bc11984a909622b7466b4ae18a660c9406c87450cbe11ca563c30d018a1fea560c1191c712afe614874d18552af65378a710e9a29ca55cc1d103ae38f255bcbc3038a2e5255ac1810d2208b45069131071e2ace36b90f29563086c1a84aaf94fa51da556cb23157616fc5794aa9862a083c1a84aa3862a08441a8482d905a398254fc3190e8929ee18c877306a1291e5808b1109ae2c9232bce5727b11366a43949c87a7098c048407f862e0c5403f439381863bf21c7c3d700390b160dd8ad48337443c0314159862e0c54043410984da4662082ce81022a3b5202ac3cb07b21812027c2470512056402782650691014e28a8311291d013e0ac804f021202c40298aad01de024450a4053821202c4054804f15ee09a45c08159020a02d41628053071e0f2c1e683cf07a6015450684d880ab02d40828b8115ee09a402780a9021202c4162815900a60e3c1e583cd079e0f4c18b8af503360e4c02a8ab4833702d40828b8115ee09a402780a9021202c4162815900a60e3c1e583cd079e0f4c57a86910336125c2838a7b0cad066e557819b158207fc40643d3845a0e845778abd0d222834824856907a5014e814805300ba060c0be866f122216e448a801c9223244400e466f921200721c7c1090162013c0ac838f15de136655a8ae1140d015602a809116d50e4e1c98ac716350e4e1c98ab70b5a2ae21c9c5b50b762c5a1c7c109058a02d40ac84d901522bdc18b826915ea2e04082866f07262a8c5238055153e0e3c1df91ff0c7d291e34880b5045a2834b1b83d707b212145234aa3821202a457b831715ea2e040ac8aa3141a2a9e1e89432954701542028a9f812202121c9d04906be0e4c506466f8d22056416280b1009e02d41bb8abd20ae47dc9e6834e89b302c4054804f15ee09a457a80b509b21a4432b44d9a7520b145c08159092e1e3c1a742c582b20b140779028858b02d457a8af704d2013c05480b10d1a0b1432b8b81045a136454f910f2c6d195e5c0822d0306136482485690cdd0b160ac90e880ff00c403f4109a646042434680b1217a1c643c1877f21fa013c0ac82c50cae02a40278af704d22bd45c080b5045a136454fc5a70cdf2dd42d246578512015c0e142c581622852084c159069e02d457b80b10a7a013c18b8af51702056408280ef20520424343849b0932121c3c490bd0a722c3c55186571632415c03a819b07920e5c1624657a17a19bc32b85bd157519be78c81d11f81042605a8aa70aea2bbc55a8497090a0424551866f16062aa45938b090cf62bfa337c66f0b762ac454f8abf15fe2aca553c53d049642f45538abd20ae2bbc55a4abd95e22af2553c0b50a7a125c242878f15462a9c2c6905700ea15ac1e486330c7d2a9e58d8aa715fa2c740848b070cda2bfe26b940c95df2bbc2de922c95df2c6c2df8ab6958b13042814ab596a62bba084cb13161a16ec55a404f95ee0c5c08281130212013a445c88b15fd013e0278159069e1e143c68113016a2b1459083cf00e92c8605a8159009e0d3c3c6878516422b125a4c3e90bf92c862ae8b21165b0fa43014b21822614f422e91c700dd2b16089916914fa2b141f28602809f044c57b831702b2041405a834f0212013c8b485070e0a2b1653b81d503a2203253bcac5012d1ff60bd866888bb117409281171d71117679881191d49013e9918113217a05640828af7062e02a457a80b5045a2c84027805714ee117403a404f95ea2bdc18b81050226056459090bd015202d41168a7700ea0f241e58b2d141a013c22ec0c316921ff422e4b49824a073477c4b2da21e021a590c11300e20f240424b1f971e00a257bc28902b20d2257ac15905120c541a44aeda4f207ea575c31702a9068e18a81a32ccd2b5e02083fd2c792b560bc8186958b5bac5b14aad8f12414253ec3cf2da929d6894800e9493146c5e54a138d3e1a843c746598cb2458404b46598dc61b847be465795d62bdc26b8aec87a70e545234159820a02d4144822d02b21a7c828849b093202c419f90270f121dfc28380a92dce1964037865722d2043c1e991988caf2bcc4898abb0cae16dc58f465982b21a1c34f822d20a2)))) (q (q (ReplayFast.packedGroup 6 0x2341a7832d132d445e37e850a9c770f641e58e3aa1fb0d741af86572ae143ee1b1835d06c2358c6b286fca1df1a242c64d43880613146a1489b818e0a0c44d86aca143096c850507187be1104a004fd18a9e5b4a684c12521dd33d6a388606983700841d894e2814b08cc052942a9833415c824862897af1a8c5eb4c0f898650aa604c4c528552fe67348dfd114e3dba5fbc69f09392f5e34f8a2e97831d9c81f825720612eb613285a71fa92e4e1a991f703112b065608e868adb0d8c2b64b798b4e16a42b7873f080218ba5b6c29316f12da636286810ece1c52128c511115a213ca478251277d2d5e27f91d0967b0a3410b90a695f31d3435c935e95270bac3c182850422079a408c81121f9283e341858c936325643ad89568513568400b80ec80cf07040338fd105120612424c4c7080633d2066c0cd064a14bc0aa90450716157a3cfc317062a0212377c41316d22124218467d8cda1d64356415d82ba448c5bf4647862a44a2166c77f16fd09d69dc907a834b040415a415d8d0e2eb43428bf70d02306c35786b1034a09d45eb815d056e0b0c5e08313069909d63438bad034a2a4c13b868517ee089c3418c090d02306c0ad82cd26ae1fc43fb87a3109e212c4d8847f1802135c3ae8b56834b1a145fb81a5167a1a0460d84991802135c2438bf90cd644c49f041a58d5e1ac43438bad0d0a2fdc33581a50c8e2f5c18b940306a20adc83d827521f5191e3428bf7034a1a0460d8687175a1a0c6048273059a19f20d2c0cd090e2fe420986811836126460084d70d621a0c6048687175a19ac32a869f0fee1e8c42588ab293210ac57c86ef0c8e2e4c0d28b79181e16c45b646ef8d5e1a1c5d6868118360c5c18e8bd717821e7c50746478d5e1a0c6048687175a1a0460d864717ae0b343cf857b0dd9191ea0182df222d057660c8b930d0e2eb411386831812306c33b8a9304ee41ec3f887f70f46213c42588ab02ba26c423f8c0109ae2ecc323857b0ddd26c65498677084a26c45fc849f0d3a104c063888d08be22142a08d0907ea2b1e255818fa452148a0aec84f0d0e2eb413b82270ca241c40ae8c0f180211fc5fc869d11222b1c1bf818f0b4d44c606280c91526121c5fc4c19862a0a445bf86510d0630645b6912984120d4260ccc090b6230549bb8c0e8f3f0a5c24c903f18021d7460d42cb98320b2c5d68bd7180202c43cf4c1998022f5c0b38a92859730646008bd70ebe2ea45eb82cb18011e7e0b28af88597306413f867305961e7c44a42cb856e0b2c16682b915f2306c5e0939502be2cf2173c101063a0b9a891c7891829445e0e28bc0a1fb0c0419c50fb96da085453250f7a8e217fa564c6831591141e2208506a1d30ef403250e78ce61d4c871d5e720f542de5d2839ea1531a145bf509b8d3a094c42b8460a13349dc043507784ee522a7fbcff7291541c634d8195158d419644b8ba8834b1a8c0d2826ea0af18a40d2862e98270f842c48600977b2f4460982bf177940be1f08376a03315c42d38363003910f621e84512285402638283e50c76555c301956f0b0e48dc21a8432a007127c85484a4986f150c25583f103ea101461b8523027e021c012838925f2445261bc86b186d3f662ec83e5080a4ec487991731bbd2de60cc8b7889fb13f46e24aaf8e222aba623d197162a46b2622c4bf26de142a27ec1132de604846df8c47188a13f2557d477182e2aba622c711088a141c24b95d689fb31146e08c47004601a41d78fd31b860ffc01e901d1fb2024427e935b288e405c8454fd98e220f94a3f96c129ae37327e9c7112ad220f49d94c4783ae372a622cc47188a465c22783df162a46b42c186fd1eb312fc28547fd8df61c348ff8589087e1ff48454f4d8aea37a27a3cc2718521d6c5ef443b887645cc9544f458d4a1a8c1cb4f29aad220f2618cc2f18621d6c5f24f0da2e610ec88993629e031d6426b8a0e9de30a4c14a84a49ddb17cc2fd83dc9dd71c445574ee787be113c5654ed5a5ae204a749c13500e938ee6ac86029b9f0084a694da5a71e36160008c349b07356402a4d7b8de61bfc8794d678b2a264a6acc6fb0e1a43ca69ec3c50bd934ae1f783ab2611347e097853c8e3b034438e4d098cea1aec2b1864c99f7331c90d866899d32174401933909c5335e2a184ab28a13176045901e9873150c255940a986f210488a4c3587525c3a619c1cd012d2ca616884e2962b027c09c8247087a02fa589cb1516521d5c5894b158eaa1d7c58a4c1787b649448e94bf58ab23c3227acca702a9010602085a1203913b6892840889d3101427a84ed09fe0132226c44d09d12f1e2a7841097771b9c8ee4b918df619a25c7c0830072088411196e685af136c16b8b5696ff0a448374b7d86322e125bdc32123952de619095ee96eb19e4993464b882610c2323c6470c9610ba5b8c2ef20092dae27a855e94930ba4a7848b58a360c44524948f10ae22d206dc1010559035606d80d496d3031c0724b63818e104c22f87c18f820392173c2e71e992d5e33b907b0fee1e8c42588ab085e192c3754b539e3e41e43014b4b876a4d1a593c3f31e892c9685e83e70b1247fc7a384ff0c092c862128d58963b04ec3888d3c963702ec05e824702792c5e36c91dc95eb0fdc68f48398ba60fdc41c4665ab962c5c0238af509e2199413085a71ace) (q (ReplayFast.packedGroup 6 0x1540c590830d1a41f48c892a70b5a1d544f592a98d421b1487952a783ce48f402a9083254d46464cc85ad132141f60f3923d00aa006c0c5858f1abe0bac83e919124954a9e578929111c12dd61398b74a0fb365c83e8aa6a54b0f641e88d67967a0a34551863295e3359c57889a49acf16bc6b35243933e16bc4dc523da45a079e921923d21f6357c0f38642a53b016405e51d38b6a16dc4d641e78b0e163c921923d0bea11441b1836103ce2a9c81b91d32396253c2da9277838a260a8e9d5091abe0a1485341e7a486542491e85f51abe11441ae801500320d7c31091d3050a079c16e8ab524ee352a8e9d1cb0b6a27ec8e989fca4ef0d7400a801906be2ad46788d4f039e0ea4649913124a1490e2fa858f08a20f641e894712486161c0c1929d254e49dc9528632a4ef4a441b18361206e2cf417992771afd4a9e2c3924328e217d42c7836306c24a9c55390371186071446452a788a21884953529da48651c42fa858f1abe11441ec835d07a20d7c77a929d0c664a94953c8e511c61d3447052a588a20d741af929124a2195c2d981c113f627f43a8864713314a760c185870bea0d8c1ae836106be40dc0e68f2d167a0bca948c35d06be016c1df5289839e397293bc5b3075249540075251935a26bc3a689b2a487357c321522986ba0d7c6a585951ac1253e4d8894ea32307346b2c35d06be3bfc2ca8ef49abf00541e88d5f2a86490c6af92290bea46446b28451247a494493b91caa4f30d8c1b09289130a266c164875512de49e44ff528986c60d8416a82d10e9a257c4b9899d24f31a4481b5277a49616d492a51cba396252292ac9fb05a2266287dd0fb1181494600a83d104360844041524b86ba0d7c79685951e6d490e6af92290bea0d7c1b191910b46490c2289471042e448a921c9f108a20d7400a835f128648f44f791230b7e1d6410d89a713aa0efc24b805ea47b006c30352299abe48a400a83d12a8248b600d8186a453006c912c219030d48361df918d8936017a6b3c5ad1359357e6b291911abe0f641e5918d0bfa359c4f285ad0b6227d484189449acf46441b1835f0b4627b26afc35f06c6168c228835d04aa097c68c8d491abe0d341988d66a31b0f641e591910c06487c6b2836128564634906521f86be0d8c2d1835d1a9635842ca89eca41b483467ac01b19e94836228919107b20f2c30186cb06be0d8c2d189f513da27e44c08755132e07144aa820923c1481e4fa89ed23c316d44a25191a32218dc8ded05123760a54a8451bb87b20f2c81f906f0d0617f232ac2550caa41ba8c8c3d10c6e46ec2c783d9232146ee6b2835d18da0f441ec8637276211441b1835f13da1fcc2d38a2304b2099482b89e5231a0d34560518d87b20f2c1b183d122c61b148344d6587b20d741e88d65231a358431b93b0a31b0d741af82db1a95448e8de89f09fe739441df4d6587b20f2c6b2806d1ab2181431b801b1db6181c0c2823d06be0d8c2d18451002a448c8c683a11fe6086c8dd51d38ea226628ddc35f06c6168c8dd91bd0b6e472e49c875b128d46f64f7875b132546ee4f885b7129146361af83630b4646348dcc9f1233727ec2da8948a31b0d7c1b185a308a2466c4d6918d13321d743a889db13fa4fa424b893102b623ea8cdc4510eb646344c985b512714636036801b002a2a8c10d833b0352455e9439156a2470d741af83bf0cae24ec812c9ad1f5716d44d34edb88a20d741af81bf28e2085c711c3bf1b3b195c6bfc989135a1d6c4d74d6586ba31b471d4ccb93f227d43aa899697f3154c2aa8f70958327dc4fa875b132d28ce4ec89f70eb227d23d7c6c513f21d544fa445186ba448c3d78e6915820d7c228808d024228ca228c35d0f5e2b04891835f08a228ce5fc8f788f5f2b0489187af1b7628cc65b8e7e8f5f46643d78ccb06be2b04b4d89aa8f5f332c1af8ac12d361ebc51983631aca18dc2d189a70b2a3efc65b8e249acb3ef465b8e228f5f075c3d74ccb86ba0d7c56083be8f5f448c1ae8e690af60d748918e6914662b046dd83a700420db441187af14662b048918dbb00560d7473483a70042006c0ea808d2c6a0122519d12306be39d451981d71f5128ce1af91231cea46641af8ac106ba3dbcb4d91231cea008c6c08d7f07b20f2c1b183d11996458c7cf931714663e5a560c35f1582448c8cd8e7499970d7c8918e7506ba3dbc01183d907961814a3f85751f564e3c7cb4ac19582023472881cd05a52b068dc9123008e0d7400c8d651cd2332c6ce8e870aa24e1c41e80ef231a217471c8ac1096213842128b1a9b3b006492a4d65803249548dc8d6529ca0fbc0238d9d231a409476d4d65a3720fbc891804706ba00646b2845101de463476092551f0215442588b1b084a0ea427651b9a24639fc8cdce512333073c169518d803203bc09582a9247a43ca881c28d0c8d43ee2da88e09ac70f5c1e895c488a30d748918e691aca358c1e58123022a440c7c08ec121e643ec2288630a2070d748918e6907b20f2c1e88113022a440c76051758fe624e22d5c19d0b5545861d78f6ea26716c44d35123a24644cc169515588fa14fa8a6c2bb058e266a8a2c2bb0582257a899c3cb2541448e89181fd226619128a1c3cb00e944ce4159129839a0232891d1291056448a898c089077d44a60fe80c306ba07447c5512383fa) (ReplayFast.packedGroup 6 0x14243d7824920ba2b040b48183180e1d6c2f5c5eb13cd283e1b1835d141d417622884f905de1a348338edaa06b2764772c75f13e93b6e76d89e10eaa276a76dc75f0eae27f25b4c9f90eae2762480c9d30ebe279a36ec7531339092604782491322079c1ae86dd133624042f581688dbb09243d78509011e13e44c78997011e264400d86dd20fa266236ec08f08a21d4c4ce8aa70b5a264a124c7af03ce0d8c1ae824921de023c0f3845106c60d7436e8a0f15811b7604781e708a2266c1ae81690dba1b8426783d707960d8c2c6902b0d221a0c4c5850312be26642a0874d292a26743fb8aa71096155c4c9842b0052003c2d9841508264d52124c5090f5e04cc04781e706c60d745b48edb0492163276dc99b08a2006c179818528e226643a68fe313392da61b1835d27e11ebe284808f03ce0d7400d87af16d2266c38c82ef031641744cb4b699c4611440f386d9011e2b044cc874d133a2a9c4c985b523962da43224e2386ba079c1b18a0f20a2368e00d818a9203023c4cb47af92021eba48bc38113d924061ae845103ce196400d92d70036245ca388900922f11443ad86d9011e079c1ae8ac1208605a448b85eb1362279c1008edb20691ebe28481e708a20d7400d89071b461c64177818b0d1241743d787129b47241c2848c0788a227ec3aa89ff03ce0d740478ac102d2244448b89b104022da455c81d5038a3b944c2812f1fc52da61ae835f037e388a48bc3230c42368a488c1e712130d8c1ae801b030e413c0c24907803633d4480d05103151b261b186c88a13023c0f38451120e1424480891512121d743ab891712321a0436287129213240448a890920a2240a484c90f003208d405c890109322452480c509011e241c228801b002a00643ad875f0eaa245c487891912263fac3629087120224440ad88e7092e16e44844509811e241c228801507a214245b489150ebe1d5448789191226301c7f5808696d3023c483850903ce11441b183610d3e4bdc48787571226246403686fd16d14bde04789070a12006427984990175142622883d70796142448b850b0eb6122c48a52e993ea27e43a689f6a5cb1d4c4fa4ab9957250ec77e501185d6404296cc3d907a24b2e18a96baa43f04a4095812d069a51ec1899576811f079c90f92cb0036023c10b92d7a47a061a047c1e706ba487c0b4808f22a62ae2967c52f20894b3600c80b9091a02fa965c35d0796023c03981e716bd2a9e1b1835f154d4a9e87d88daa43f023c46f4b678d062dfa047cb6715f62d9c0f3921f06ba0d7c5af808f077e195c4d54b5fa89a075c5af521f869e2d9e00a83d1243e0ba49539509051a2d9a962c949135e16f44f452a7842a542290fc1e70032487c10d8215247a288c8288b7f0d0a02fa511ca2313c948f61b1835d003616341248184a43f00541e8921f247a49e45b3c35115522d9a93cc36306be096414685a7240d48f60f38644a43f4144148903f05f20c4c1a851bba376487c4f0874d13b9487e3a9875913fd46ee4fd89fd0e9e276a8bac01901793f6e1b1835f0c3a3f6a852d0a513fe1d5c4ee50a58eba1d444f046a98d5227ec3af89dca08727f43a889faa0430c948184d9788a21aa43ad875127d227f26c1c945051a265a549c759131d1aa63ad875d13b50d2e36b942b1b05056600a83d102b1079e0f38d9720861aa42fa834b1525357e4d387f312752a4e1b1801b06be27bc3f981868697365c35485f500da079c6af83d907960d8c00d83d1069616ec54986a10d8a458c6ac900503152a9e30d85a2952717d40368451214a1d54377902115262a9c3214a9380362a4c0c5502186c60d7c35185a71ab2096481050a586c60d7c4f987f312951bbe1b1835f22ea264a1a5c5f500da11441b1835f13c61a8c2d185a70c36356412c826513d60d2c3aa89908d53410c6cb81e71abe11441b1835f23761aa42d185a70c361bbc85285bb13d21d344f550a584ca096422889fb13fa1d441a889989a8b16f42df89e68ddf365c1af83631abe079c82191bb0d52168c30d85a708a235144fd89fd0ea21bbc4cc4d4586be0d8c6af81e71b2e410c8dd86a90b4618742d3826504d6186c228835d0b7e49441df86ef129e07fc77b81c524f23b94852854109120d741af8ef507de00541e88411107a20ec3d988250712000404393791a8a38f498b8ef8a14b366461889ff0eba2672377c26521491aa6228835d06be27bc4f886ab0d5216fc3ac89a713aa125c1df848908fa23dc02189bb0dde27228ddd0431b2e079c6af8451237627bc89189f112861d3414690a713e546ee1b1835f2376168a8dec36306be278c3f98940a3770d8c1af87f30c36251c4a4874d1295410e1b1835f20861fcc829905100360622821cd970036410c2fa907da106061a821c1e713e2365c1ec83cb2086264c5648604a087414422880190eba410c4ea4d9783ce357c1b1835f13da1fcc2d3825904ca46ec511907d06a2265a0f3c1e7237a4a9c91e81e7243e46f495391e106ba27944cb92bd18da365a95ec3d90796180a90fc3d907a24ec490f4d978d1235648798d970d9625540e28980a3c347844fa52a7a3760a444cb51bd83ce46f495352b58b622512953c1e720fa48f62d689f4a0fb27d4193845106ba0d843538755158227944fc86a10d8a31b4a1541e788a2006c03681e7247a))) (q (q (ReplayFast.packedGroup 6 0x114407b871f25d201b41ec83d706c20a3410b864506a20d3c134831306950c0607b80cd1336114438f92e906c60d7c2d388e304ca096455842bd8b7627a207bc71f08a20af407b83010ac2122c11688f48ac3114407b8301091626f4047835f12d611fc24a8499139626ac47c831f04ee51c4829894513da01141c08b62860327dc3a789d881ef006407b849b091e414405e40f799ea0c0407b89ae860333d403682bd0e3e11443a7830113a6122c47a8499091645d2180c6b908a21d3c34c808f0cea158424d8495091e23cc2419051136e271418089668ac311443a782bd0ac2241c2de90a9136d16f6245836306be16f449e87f30b5e26ea483c9a30916267a2b0c6b908a21d3c34c808f06ce15844d148f58d3e0f641eb801909321a1c87986d706264d7405d4561811e0d9c33a849920a211fc477896113420c062098239844e15dc9e08238857b1c7c066808f08a20af4245898b19ea12544c88367131103360478451064e033438f8751057a244424a848b19ea26bc172c9c106ce27a2066c0cd05ca27ec2288327060235fc2b085bf239523c656081930322448c7ed894e8ac327ec2288d7f06c60d7c3f983038b66448a180c0cd05ca27ec2288327158227fc55391230b6a472c94888e285cb33d406689e9011e0b944ee8495135e0d9c24589c085cb033407b89af0936059c47e40f793d2023c1d0836713821a1435a92c4819b11443ae82e5019a0c0418190a501ee1d0c32786b512490c0e18082e5019a023c2458cf5120e12547ed892b08fe0c8c310874327d21d1c32786b70da2143c24c86b50ac21b7418188f5127a26ec47889b5127e25da47ac3671282278c47a89c712fa24fe13d8193018e0e04114909a8ac324ec4cf89a511de26844ba89a704f6064c33b80c70d3a104c11482ff0ac1241e67a808f063e241a3ded05112d50c0617280cd011e1ef4180848b127e254c24a8cf51255254e04793e9092a33d44a989ab1276269430d913292a70c7c30d895306ce25042db89e292a7490c4dd493f811e51c424a892b0caa193c35a492b936627ac1b389c2860311443ae808f06c60d7c852895315c20c044e2869d125651c482886b50fe6274c4b3868513aa089c13989b7032a0d9c4d1849b11e6031c98a492b88a203dc8528925924a33d44e94925927e2a9c2d889d4920f12544d547bd802a0f4404347af86ba0d7c32b46dd92560d9c49245eb86c60d7c6af40cd88a21d6c193801507a224545608911019a17ac4c186d10e86021a2f5c4510eb6114436e85eb08a20c9c56088e10426190a2f5c3270bd51b764888327158218842f5c1c5129d033622889110d520c9c56083251b2e14bc60186212246253c0ca83250a5e11443ad92cf13060afc1148d970c422e1c1af8ae1180630844e685eb019a11443ad89bf0cee065411488fb04fa031c3de9073110a133c2af45eb816602dc47d8a8f12da031c7fb42e5822600642f582e520a2525a172c2e50bd5195619294b28bd7044c2288327003202fc05d90510d520d741af80ef092e3672172c4510eb60b94354450986ce274a18fc9e506ce26f2172c48d02c223ea15ed0a5133a266c3a7898e84932da44cb408f9c46023a0f3c655255103de4fb875d13b1023e124808f03ce11441ae86dd0a1203dc56089fb02d20af482785ea857b2a4c35440f78dba0924172850913060af400c811307ae043c228835d063e3fac49880f719a24aa43468a928a13142436e84510eb60af41248113011e079c56086a9154e448c2d689e9209e4b3236ec2bd0032092408983d705ca043c04781e708a20d8c1ae89990dba2b044cd8169154e1b7c3ac9123131e301c49083250a5e1d14327858d23211b7604789990a13092408980190a12241a15ec08f08a20af44cc899d0e9a266c3d786dd011e0af43d7899908a226743a6899b1b4609240898019289d1ebe228808f057a26644ce874d0a12266a15ec45104920b940f3835d002a0d7c48887af0eaa261c4fc82bd00da05a475c8edb0c8a3c94a61863c9db70d8c1ae83610dfa4fc435189eb0b5a27ca75cc5090db91ebe2288911011e368c12487af048e2a4e08992cc8f5f092408981e700321c643d7944e85cb0924089808f03ce114400c8a931b463ae417289109d7311440478a931b46092408981e7003226644ce874d13360b9636582e527d602fa6d1cedb22b52a4e047845106c60d8481b8da31d721aa44cc8a9313353ae6124811303ce0064172868b017d368e124811313623f8a603c97302260f5c1e5835d01ee3ae42858157091a23b24d8c3d70032043c967810a9223410c3ad875513fd14260f382e50492006408983d7021e091c08983cb00ea0d742848121022e38aa284c35d0a123a92483c0bf088a1b72389c6a10d8a01b487946dd8492044c00c80bf0d16023c0f384510e264b343628edb0dba263a3d7c249011e26640f387af05cb1a3436582e50e291ebe08983d707960d7400c810f13060af41238ea500ea142608a8e4c863f044c00c8edb13b61a843628ee500da43cc345868d017d092648382490f5e142404781e708a20d8c1ae89110b1a193c3448ac1180e410c3a189b1038a260c80a831f02660ad2603c1e706ba1144483891106c6163434482490a121d6c60349119222368a827c36306ba413a488c91103ce0d742288907011e) (ReplayFast.packedGroup 6 0x18cc461860f1f2a22167b683a91eed0e0646d871f06ba0d8400a83d106be22fc6b1871d11a60e0428d8f69075e3e4242cc69f10b1058e0ae836306be1fcc3c48163110923c657891bd134e16e44f7416382ba1e343c4828d10721ae43a5836306be1fcc03687bd0036005400c888711b62384a3a88bb050619f444988ad00a6223445f88c3062e1bc446985112902058c464834905be22f2446c60f26d120e60ae883902ba0d8c1af87f311ca1dbc3ba884b110a221e1ae835f110d212e00d80150032212a443c05d077d221646d88cf10b316cc470484b919651d40b388ba90731ddc47247fb819a0d841af80d908e6156caed40cd819a05744cd40f782ba03dc4ff47f786be395a3e6c3d907960d8c1ae868319cd1ef63de88df002a0f44aa047bd8f7a23843b0d0fd002a1d823dec8e302ba237c353836306be18e42d192a68ec3463403145138a26274215fc2ff057e0ce2181c4bd06051d3e1ed93368e87050c639434b86320d2a397c02115cd09463a782508e370d5c41c470182862c92377c3e90c091b6e1d6871a8d3339446d045af8b5e2b6234bc2d1172d1a46011836c80a71d3c0294647852229ea2e8c557211916f63c28d168a5700ec75742cd8d020b32020c3fd0081142618c87cc82bb1b640ae442f822a4bca1ead68525190c7e0a992ee861b0f34ac3430b897a53e2184c3cd19d90c0e32f83d4860300ec88442e987e65c42129c3f90ba108de3b0870084530494abf419586c60d7c3f9419391c605760ca845102ba064c5198237043608a211bc01b032a11440ae8193146646ec59e90a7050a0612114c01b002a0064470875928e9064e11b84970452065407b819304a623fc184834f06020b7c174430181ee065412982290612023c4c38301062a0c2a180c1c512b50ba60ab891884a7065411b82290602429c1428239891245d20c9c237045206541ae801506be064c1868b3d047226c41a7825305be04cc1748302861b064c11b8229032a03dc047893506120d3c061814f2e02157a0c9c229032a03dc0478193126a0c5c184830b818603dc0ca8351051a252c12c815d13fa0f641e5835f0c0a41242da89f28613086c4724193846e08a40ca835d002a0d7c59e82390632064c85082531a260c0e48d81c5123d0c0659e835d002a0d7c11cc21b20a908a611b819501ee00544fc831908fa0c0434b89cb060607f411c896b0b7a4d744c089130452125c47c8283018e055c49793e90c124dec0fa821512aa25140c892e0847308dc11c849711f108e6180823708a203dc4fc847d13960c0c350808f03fa19940ca831906120d3471d82b70cda1a5c1b1835d018e41dc3f887f7109e212c24489bd08262234217850f0db62a7c11c864f0b1a2792184c15d24f20652181c19501ee05744fc831924f20d42180c15d13e908de0ae823713ea08dc4d583010b7e2512180c195019a26ac1818301002a0f4410a864701050c0e0ca80f713f20c640668351060316fc6c1423782ba065407b845106c60d7c11b8b3d0fe627f492885b313e508de0ae8237154e0c044a3893b0b66250a180caa7204a2a9c2df85b713dd0ba6297855e84a7429c12c83191aa908de0ae80f708a227f492885bf1295089e46c88cf06ce23420aec1952152057411389ab032a0a4407b89f906320d3400d823728e250d211bc31f011d08d628489b6844f126c247815d0f7a08d48ba415d832a03dc00c8227046e08d4129815d0587126c44342538522429c59e821b119e086c1ae801506be483211bc19519ea03dc1618253046d0b0e59e905112e108de8288936844f06541488cf5074208dc16190a7167a094c11342c399ea01b434f819501ee023c1ec83d7125625c434285bd1565094e0d5922c846f065407b8b7f046a0e8467a808f00361a144958b3d0311089e10d88c0832b03dc066899d032a265c67a8aa71322264c2d780cd032a0ba41818019110e26220cac0cd1332114407b899d0606257c33c8ac104f21d644c78195208a25cc1618227060235fa113c47d0abe26342678489131641ec442884b0fed0656066845113321d644c7830312be09e433c822701ee2674287852b0a5e263449080c9032a25cc16182531afe08dc4468308846f03344cc8279046d0c26244898a84a703344cc822704f206544b980c90d2e11441298859061223c42d986ee84a7032404783a508c1065606480cd13321a5c2288ac101ee26741b183610da240dc94f87430c36253c891830d032a094c42b85ad111a2644347898a86074144066845101ee26745608999154e448c8c881830b6a472a180caa706050ba667a8991011e124c4c583670936262216cc2d9058e24120c9c31920d903de06684510e3e03dc97483010e9a266417484510e9a23d40c9831300320d3c1a882df22f1064e228874d130623d4850896d05860c2c33c82270d721a641b0835f120e255c18a8fdb154627bc12c8271051a0a3c34881fb128e23ec3f88609032622b439787fb0a1e031c23989cc920f11443a692768d2309c483d42e981ee033422883010e9a266438f92e900da006c48382e926ba0d3c1a582170d22061a483c28508a21d3448a88f506a2428418b804f1262055c47d48f5843623822dec28506260b741a6456185ba2ad21a5c3d907ae09a41898ab286030d2c18089f101ee466a1a5c0cd1336)) (q (ReplayFast.packedGroup 6 0xaee4d7815d049f474c3c489aa840726bc4d986b902ba1d2c03a89a303560a344d5806d0f1217ac4d6866d0406093c44988ad111a014c4a886f11245093e5d4883912c223bc068804e840726b4336815d0e96268410188b3112e214c33e8ba91072093c4b088ef277e02d44cf42038d7205743a58061111a080c4a8807b124501d603a89aa844f19940fe835084070c4428d948e80eb16f449d8075135a0a04113874b0f1a1e043ba8989135e26cc182866d0d5a227482c927d134a080c19c42278b7a24ec03a89ad02ba26bc11385bb134901d649d806100da0d8c1b080150d3e1e1c24c815d00ca26bc34086690d9625d403a89890576084c0e28950857705744d7869f00da0d8c1b086810cd21b2c4ba86451ab2081415d880c80eb01841e5821b069e024417680748b7b16f44d68787235605744d745bd835617ac353838d02ba26bc1138af0871b06ac2f580610e961e343c08775131226bc4d9827f0cda1ae43568893115a5244446895100f6248c28d89a10902056c4774203844e26bc0ae878d1312080c4a88fdb1f550ce61688338844f018403683cb0f021a242fa8451255226cc3aa8989043616f403a83d280e30a0c4df4061909601c41c6822711a2237c03680610d164aa43fb884b15fe11421c6c48b109d0a0e4d6836713cd089e212884b011e0e3403888bb09320a0c11348bb871a01c445d847f117a0a0c21287f71096023c22888d912560d9c3aa89ac917b212c038806106c20d7c362908e85071fdc425845115fa237c0308689050522ee1c68425109601c442784a2871b01c424a849700c222f41c6868911b10e363fb88df10961144030836306ba22ec3aa838d13cd22ee46f806d00c24aa445d89ea917b0d8c1ae801506be0efc02f87f315e6236a45dc8df00c21b0e1b186c2909701c4030878111bd1a36116868d0cd11fe634f97028f7b1b1434091f48e270a7474c44f381662ea4356867112c5121681a899680e31fe4038848511ad01c6228807100c2237c3bd88e080e31fe403884f308a101c6353807100c2368c3de92a90ebe1c4a279c4f300e2212c05980b111ae232c3a5806104fe057c46888c527da22fc338889505ce411c46482b920f51fe603086810ff2238446b845100e21d7c46547f98ff2018434688c48ff3018434088e10e9619ac44347f780e2232a3dec07100c2368c954806d13b11c4e036899689e701c400d80150032232c45e816528e9121603888cb00c21d5c46f82838e26239207ac98d0a222672038c061090a23443458283117a13cc1e5807101ea0b8446487bd0fee0d4418a81c511851fde175828d2a1103d61b18361069e1fdc3b0866904aa03d23b0c25d04d20d22279c0610ec213ca3fbc3d700321b2c37a810f22d113ce0fe80610cca234c34592a911ca13cc46f821708a2006c3a9860711c113ce27988d68f0b4b944ec44ff8d024aa2279c4ff0506018400d821711a613cc96682eb0ff113fe0478485002a26f424490930fee26aa141c061002a0bb445d81fd0f0a199414185bd22a613fca04834d051a2432141c28311ad1e16141878500c122ee141806105da0d3c3c2c78511ad13fe17683d907ae0f2c1b183d104d20c4c18b91632aed0a0e471891922a6018417688d3016e13fc09e88f50efe24c447088bb118a232414182c121cd24c603082ed2a0123d617683d708a20d3c90f8753052223d44fa4919890a02cc468490d80be43f2471c06105da1214472876d0d8a2d5c46848d3890a2342460c68b2551201e1b18361240e288c35185090d1240ea284c36306be246c2d14485890a0184403850911be018436286a103560d8c1b0806d0c3619a446d868121f5201e47288df00c20d8c1ae8807116b1a241c64807884a1ef440388d7109e238424285bb11b1213e0478cf5092a089a403c45100c21d4c16688e08f7b01843b0c78311bd1216460848511be018410b87830c851216460806106c60d7c24287f30f064a92242c8c112364b64242828d00c21db41a8448587b20d8c1e8835f042e082446942d793f2183c4f6425183a620320c9c26d04c235ea07ac25f0691018603088c111be018487e801500be018c24b849b032603d43c98aa7254d03d6030801521fa017c031848501d603cc24d849711c6064c3a588df0f7a1ddc027816312621d841eb83d10a6a0a043568893112a201c43380f505ae2594128897081eb0f5c1e88535138a278445a8929062e59e41a480f5056e4d8457c897b0202243a16bc2d71e02213c4bc890d06260b7c878484f909e526c1288935130e246408096789263018400a90fd00be018c24888d0925f279c2da89e2924b3c0c2ca8f14923f0e9c48f4921928e16b44a0491f87463752339c673110d1d863b088e092370f6400a83d100320d7c82b90190c511d860308760922325ac4fa89bd04f2525483193ec91f30d8c1b0822d212d226e4fa89cb113623e2483c9f513da16b44f2490586c62dda47fc0c31ee916ae1b1835f0b55018603088de91a71fcc316406180c2238a467c25b15c5221e13c93fb175121661b0835f01b211ca41cc2830d59058e33c866d12d90186030888702c6212c030888711760d741af83bf008605743a5878708fa238446983818cda226a030c83906c60d7c3f9806d0e3e0f641ae801507a20d7c46d88cf21fa018442c838116da) (ReplayFast.packedGroup 6 0x230405e4227802a00641af826100da079e80c9206834b1a043b381e682bf0f5c1e887330a69014e0388061034a057402980f7019a191c10d89f680a701c43408053034a005435a806502bd014e029807107b20f2c13b86810d061812029c1a500e20a0c02980cd0d0209da029c0710926057434f805306c60d841138669141e1a0417242838c9e09de038829720de06961af805300e2571c34f836306c2005472b86af0cd21adc0d28d7b050640cc03885e506be014c72b874b00c20f2c0ca818300ae1f349e6876f15923e54188827513fe27c44cd88fd0c1e056c4ac807b126509d6030827504ee25c44b488eb0c1e056c4a6807b123909de33c8b7527721ba213ac95f11da19e413b82750dd10c46188899b05aa257a188c2d1059225ba141c35f00a601c4ae3869f034a35ec02a41a586be014c1318e5680e30d8c1ae81a505060c4428988b500e11456897800e8a27018410c863b067113ce09790bc80e301c4029801506be40cc72b4071834a060c0298311034a0a0c061806d00e20d7cae480611cae015c3a5857507b20f5c1b18361003202f405c84250d1e044c0e086690dae136c279882b19be13fe92a867312de0b444af44f386be3644ac144db85be0d2c1a444d984d2097c6bd448584be0d2a19cd04f2a110c4602982bf80ea27d2158c01500321584a844283834a01c4030836306ba114407b86890506332c11382b1042a0a341a8834f04d235642c642b180e211441418ccb044e201c07b422784aa097c1134283834a01c407b82818d121b0a139c25d04d20d4211ac78513f1080e242879708a10696029816586c60d7c6a28af111e246f43f985b9128d058e0b189e10a2624d20b1c1631252144449341638a2a146c4e2415f8f5e014a05ac36306c21a32038c07113ea01c4029807586c60d7c2df85b3128a1fcc4f6407180a601b4038877702ba0a0455382bf13e216cc4fd407180da014c03a8775019a230415f820300e101d603a84ff05a201d4029806d09fe13cc05a816302be16f413f816521c6259a0b2c4ff016a057c0d2816512050696029806d09fe13cc03a80b502be16f413f81a5112a411c0b1907a82bf13fc0af823513b6059c05988fa846b01d405a816300a601b427f84f304fe1ab40af8075016a13fc44a904716ea259c059816711d5057e03a80b502c6014c03684ff09e611443b4836306c2057c1b382730d2a08d41418ba3206e135c0d284d90b6d09ce27f8075016a058c029806d09e60ac445487f5112e0c44139907a8623259c4b6827f03490ac6029806d09fe13cc03a815f154e0ac422887690dda17941e583d70a06014c030835f074a0ecc79e8e01094e015c91e42b189ae0c444ed415f80a626fc55385b3137502d603a805300da13fc2798339016a136c05b8235056226fc13f866d0d5a225443385eb0b6e1b440af42b180a60a0c338827f0d5a225443385eb1fde16dc35b815f85c60ac40af86dc8bd71afc0e886e88b6f25dc1b3897c89b713fc2de8053040602d603a805300da13fc27986a1154e23e435b85b70b7a09fc33685eb0622069444a88671fde1bac26d80b5121517ae2f588f302c2243a2f5c66d04fe069444a88670dd6136c0b388e68b7b276c0b289148b6f13fc03a85b70162276c0b388fa8b6f1a8447c86b700a601b4279827f0cda1ab444a88670dd21794827407580a601b427f84f308a21da403a89fa89ff13fc029433980a60ce427fc999154e16cc4c9433980a60ce40b384ff11f62a9c4f7805300c20d7c72b80570b6e251a27fc05300da13cc22885bd09fd06a60d492868b7b014c1b1835d06be16f4815863b074a0ebc78145bd80a6080e2df820289ff014c03684f302be11443b48aa7093a1fec2d9892c89e71aa495488c10d1224041b389b70ebe26fa19cc9db154e0c462d989d4857f1a24954428180a63514101caa711e1069622887690cfa01d62d98aa713e1014e03a89a3040626244d5828100a626b43af845105ce1da44d78989135a09fc3af801b002a00640b2815f0cde248c192867d113a416415f89750da20692173c9891346014c4d6875f08a209fc00d801500321e4c0b2815f02ce19bc49188ef01620b9c4b084f312ea41ac444405393120c1402989b2860b01b41824281935601b41018075049e0a04182c76f09fe0332140c075040626ac1278989134626b43af84510ed20aec182801b002a006414043059312268c0af89230ff6127215dc9a305762622127c989134626cc3ab845100a626b43c9824f0577059c477424f934626cc00d80150032093c4cf828181660594337424f84fe1d5c030801b002a00649f68165112619bc0af892305ce25d4672807b12a1014e3ab84510ef626bc168875708a21dec4d780531162219c35c8fef133e059c24988ee80a75244029850f0a22248c42c89a0840701d4101824f05020c643b68fff135601b4954868b0d02129a140c20300ea268c4d989ab0f0611443a982cd1359093e1018061041e2544b3981c512e9080e4d7815d04061ddc4d54203935e057403a820312760a0412789a685030aec4d7815d060a26cc4d189a10a2226bc35c815d0e9626b43c782811fb619f44a88893061e5a9215dc9af13661ae40ae874b13460aec4d38305135a1e3c1408fdb0cfa2544449830f115a1cb4029850f10b2248a182c7890a11)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c029808f05ae1abc87982390b4626ac113835d0cae005416c82bd0e6606a424f8859010d06a6030801b002a015c0d442d980ea06941418053011e0b5c35790f304720d7c1ae89ab0cae018400a82d9250e0194105911c85b30d7c1ae89ab0cae00540cc903285af0afc4d542839356014c1ae835f1a920ea46a641a58d4a2fda0b2c9ab034a43cc141868902c906961b08053011e0d8c6bd83d1135601d403083d706ba00541af864f0d8a195c2c6891b0a12069424f8065044e0af403d820b08a10af616b8954844f014c1ae835f110906961af835d0cae018402b807080eb26ac03a835f00a60d740d28d49044e0d8c24581650d1e40ac16c90f280eb0d7c029835d034a01d46a48227011e3d944fa868508f243cc0af8f690a9627620d2c06106c60d741af81a50926195c02b82bd0472168c51742bd844e014c1ae81a518da124c15e90f2834b0d741af86570752069216cc053011e0f641e582d8834b0f2c1138053011e0f641b1835d1a9a112c87981a520560b663798602834b0d740298d4d044e112c879801500ca08e42d581a513ca11e42d7423980a608e404742bd8d1e059211cc7311235089e029835d06be352c4d583a91a9d069648b89ca82bb014c1ae8c6c81ef082cb2d40e987de5b6c066d2f9071101c64f292b513d9014e0d283d900a60d741af83bf079601c47288605018501c60d28071019a01841ae836106be03a4029815d044e01b428980f7077e156c02c87f90f261cdc399942b0c7d089e02981a500c24a441ec83cb0c060ce207bc05300c20d7c07b835d226103de02983a100c215d4113811324720d741af83bf00b215840d28071019a144c0ae80e907ae0f2c93483d900360b6431a82bd287e061407b87750dae0b8c11c8e53001e00a472c82dda22a3a8c41d423980e2069492a82390b6a24e4168894881ef069403880cd06c200541e8835f0f26128407b84732562021a16cc061034a01c4066851307a50af60d28071019a01b42ba836106be18d4a1587f91946330c64d85411b0a5462113c05300c20d741af83bf00b203a400c80ba82bb014c0748019093602ec0d283d907ae01c40ae83050d3e0334357806d21e61b5c1af8053003601849488185092a120c1ae83bf09360e8407482e30112089a11cc071034a27c41688992844f15d4089923907ae069403880cd0a260f2c9348019163606941ec83d70dae0f4429a810102c639140f3c1cd005105760d28071019a1abc95e86c881d30d741b1902b0d1e10942ba81a500e20334030801b06c20d7c02992910912123c3c98799044e1a8481b863521e606143998873016e069402983a100e20bdc1b4881d107e103400782d9229a2612038c1a500c2006c07482bd02ba08e410d878900e2158416e868f090a061414281e685bb0b741ae835f057a057411c878900e244c403042dd847201840d283cb04360f6430283d2847303a40d2836306ba08e495e902a8473014c11c848f01d10af607481a5057a27ec2478052857b069407486a700e217ac2b08949057a01842b0821b06ba006c1af868f077e1214ad081e7a86a0d2207bc4a12abe2162074c0f700c20b7407487770b7903a607b80e905920b7403081e7042a0ce411c42c986320a443b9834c83cf03a407b8319002a00641af90ad0692096414681e681d303dc03082b705920a3c33785eb02ba1d2c3b980e9009e2442337c21b214d191e0cc862c8bd706944fb45bd8436191216ec1a505ba01841ec83cb0436180a16ec0f70c8e01c42b080f70c8e069416e8777154e05748dc42dd834a4af207bc1a500c203dc16e878b0f1a01c49488509240d0b76029806106ba0d7c16e853b80b20efa16ec1a505ba018407b878f04360f5c1b083d100320d7c05e82c9050a0d2413383170a7635aa228c53b256211ca16ec1a522ea092607b87890d3e0f641eb822d0d0e43cc36b82dd04910b2600c8d9284930a44030801b0032585c05e8687257a1b241a58349042a061a11cc36306be241c3f98a22846b0d8c1ae90ee82cf059c47b420380b608540e141a580c20d7400c835f00a6069411c8235040611446d1848f077e414494e4203846a08e40d280530492080cb4282c90b7a35ec2478c988b6f08bc36582828493014c1ae835f077e014c124826289b324bc2dd85b113dd08d611a806105da13642db878315f5136611a82ed00c2085414680c3069e13641a445b7846a0bb42f581fd069e1d8433784d90b6e35ea337c23505da17ac0fe834f0efe0d8c1ae90ef144517ae11a82ed0cca17ac1a787611af6030a2f5c35f00a60d747f94235846a16f60298061238e01841e98e51059108d602982350493158400d85f5030d08d611c81a5046a16f422882cd049116f634f83d70e0a1c1c3bf8d7b0cca54bc02385151666003a11ac239034a080c11a84510e0a1c1c26c85b71af6450c58289128b6f095433281fd069116ce73e82db1cd5158694880608473006411c8053092e122405d4239847215843c0877d00a60d741af83bf045a014c030805b100d158611c84f900c20bbc02981a507ae006c1e884510abe1c6424a847d0a7e292466585f52522061a172c999040a251a11cc053092e08e2164c35d06be0efa141c69f0d0243ca13bd14512e60b244ae41a58d421b1405a805300c20d7400c835f077e4a4402c81a5044e) (q (ReplayFast.packedGroup 6 0xd8c1b0957b0dee014c04780550ef60f6405a83cb0c021d9c00a806106ba142448d81591f1201c415e805b01ed056602a8053011e1d9c3bd8509016a0054030801b030e016c07b81a4816b015434085b70d3e014c04786c90de6056405a827682bb015400a8053011e0d740ae815f092a1dbc0b381690c76058e12383d700aa0054241848f09360f64116869f0d0e43cc36b801901760f5c1e8853500a60d7406d81630052073477d416780aa00542b085e5141e48b20afc15d045a015434f868721e61adc193801500a6023c1b18361092a120c3ca815f047240dc00a8055091e125424181670d3a0d8c1af85a307ae0f2c281805306ba064c7bf8f6d1aba3e1422b84590a8e27544bd85990b263fe20c9c01500aa123c24a848302ce1a741b1835f0b460f5c1e585030936014c1ae89ed0b2a16442cb8d471ed23d9c2a3897b11e626dc17f80c72c15059e1b1835f0b460f5c1e5850300a60d744e789b5138a272426b8f670b2a3dfa0aec01500aa00641614055802a059c0c9819500a6023c0ff879108fa0d741af805507960f640d485fd02ba1a8ca1f873121e619ac24b83bf00861d2c44d41ff80aa06a4029808f06c60d7c31a85a282cf01540c9819500a6023c3cc8aa70f2501560ca8055002a01841ae835f132607fc4ea83bf00b2059a0ffc05513de06544c9827f00a6023c3a5819313e219b400a847d13921ab444a90730c9612244dd4193832a06a402a81590326264c0ff822d045e25a415c897e83ff01540c981ff13aa06a4029808f0dfe0f5c1ae83d11af64aa435290c113e627242888d5683ff01540c98053011e1e044f641938352014c0478193120906560d48053011e0d7c0ff87830326080c0ca90491445080e029808f03fe1e0c02a89ec83ff06a4029808f07b20f2c0ff87770c0507fe00a806106ba0d7c29d81a900aa014c047874b06c60d7c95e86350f1a168c0ff89ef13e223dc4dd89d50cda20e483a8bb283ff06a402a801500a6023c3a5836306ba0d7c1df8043091211dc3c786350b4627bc4f888f7070227220d4c0150ac224220d2c3d907a218a4029835d057a066203ac0bf092202e202ac0550b1e005426c856112410156029808f07b20f2c03a81ab00aa06940d48603279a144c6b282e503fe1e344ab95cd07b20f2c3018053011e1ddc9e685132a120a1491482b1069106a603a81ab050247820d2c5b500e906660ea8f3682b3014c047870706ba346468e8d7a80eb0054029808f0e9601841ae835f00aa01d403685610502144c31a83bf1292251c91480590cda23a441c889510ce1794029808f0e960d84a84942b0d6e1ba415b82d112720564886407580a6023c1ec83cb06c60d741b083d123c2180c3448707030601d49d8891b1af61db481b82771a3101d6029808f0e0e064c00a80612452492c6bd822f04aa080c13b4055802a01849488338802b01d4029808f00aa066400a87890f0e093a00ac07506c60d7c00a87f3035623c4140801500ea01544d68053011e0e3402a89ad002a06ac1b1835f0fe623c40c1896104f226bc16a81991366439c4d1419980aa01d41b1835f002a1fcc03082190356014c047874b0eee1dbc3ba8769131223c44d682bb135e09fc02b90290cda060c0cc82d112c2254483d82011021015603a836306be00543f981ab034a014c047806106ba0d8432b83a900ae01543bb876f0eea1da447884a70d1e060c81b831105e63cb202ac05300ea018400a821906ba06941d4822700aa05a400d908b00a60d741af93e280ab089c029808f00ea06a43bd8054844f014c047807503521dec1ec83d700da0d741af81a50752352c35790f30dae1adc3c48061002a086477a865700ae0d8c3f9874b141e179431a8183044e0c447968275054e266c88e820112b106a61ae835f00a606941d48d4b00ea0d8c00a87f3035601b404788f1035235ec11a41a986ba00540d5836306be1fcc47886570306070403a836306be00543f9835d035623c402981a50752352c030865700ae0864036808f0e960f641eb8019017202f40898425088a40ac2258f670bca18d48798551044e1adc36b951d09b613fc41e82752e6900561ae801506be0a0c0d4807500a6023c3a5835f127626b48e985bb134e26947ed8aa7287e25444d986090c6a0c3c11a904f135e25849ac906511650a0e03a8053011e1e2418287870506093e12782e685070d7400a835f035340cc32b41a586ba014c0d28ef706be3d9403a808f06c606a40b486351eee168c2ca89a70506250c2df820513de1e244c9428386be014c1ae8f6506c6023c03a81a902d218d42d18f770b2a269c32b8d4f00da35ec4f883cb07b218143a5806100ae0a0c4f78789060a264c4f9818305a21ae413a428386be014c1ae8f65011e01d40d481690c6a3ddc2ca83630b4601844d3865700ae23dc6a7806d1af627c41e583d90c0a1d2c3368839112a219c029808f1af627c43a583612856060c35b896905aa1ba20d4c35d00a606940e88ef6834b014c03a808f00c2006c289922480eb26ac15f828300ea26ac029808f00c20f641eb835d002a00641af869f0d5e1acc24c847f0ee21df487986570a12246c36b8065044e0af40cc807b06361f120b2cbcb02d501d603a8053011e0694141816505ae1abc87981a90e6a0d2c3ca41a986c60d7c03a81a507a2) (ReplayFast.packedGroup 6 0x138c2eb8677082602547fd4681819201fc2d7d2f103a20cb61f18e93186501fe1f7835700fe0cb4452883d1dfa173466b92bf0d010cb61f7835707d220ac85e9023101a044c09480891d2a37442a8930909624d0c41e8ce91dfe217431a8e4b09c501fe2d786b901124fbc0e88169012e0cb4527926500fe45aa35cc5af03a237e435c93431f1116be41590bd204604a40448551217a044c452883f0f5620ec412883d0f9621741f781cd1bc2346c75281b3146e4e0c6f784b12b72012c00185990b26138c33b841328d6038c69d91e28a4f217443c84e8819303241318c4101930fbc1ab8527019258fc452857b275a319c631883d1076000443c881b104a01841b483870b2617348e185ed0d7a19dc93940c98a4e032465b8e148a4f1aec1bf80c906ca0efc1f78357261220f440d85af0af60da443c85268b5f0fbc984883b104a41842a886c30b5d1aee06480c28cf3581477445278b9a4a6c8e140c9905603245e285268ceb10041244527996e375c07cc1cd1bcd03265e2837f07de4c2441e88450fb621748308551008e0fa41b283bf217a044c09485270cea0fbc984883b104a20f440d87cb10ba41842a88357096208acadc92bf0cf2138c35d857506da00040018c3501d20e1c93d80f918ea164c0644527822620ac1f485d906f212a427084e3084a1b649e68605069e11442c08587179a05c42af852701be00548c084a30d3e19a2380c4c505ed1bfe0ea8f548de30d3c2288a4a8ddb100ca9e46eb8c723f9a36ed4312e4a131c0a792628d970c947a446c99c86068e0e68e528067004c01981a303091b0e20292a1298644140fa808b079e00945148a59071207142c78a430c5a18cc31c92ce8d031a0477d40c981923ff235fcf8d2e191ae6202855107de030c77e81691bf20eac0158d2b107a20ec41f885d104a1eac1c4858f039a025cb228e9327de10941e683cf2b7218b475e807b263d1ab60618f7c89d313a459095e28b7b16f473246a980425332349c1792bb91a362e992be8d0f394470b4681818652e474a44e98dce34f4274467d8826138c33b92328cf3217485e8113257e12c42e484e30db21bba33acdbd1d2607346df466f8a461724af2466b86c636da325d4730c21187e2aa854b1d1916f62de8e8e8bd7176490245bd85b6030a2d7c2630b5d16de16d930d1f1116be26c80c28b57152cad8445188a20b4c198880c8b470f9c2cbc4bb08060bda2c8d3210a0516362ed90888ac315542a58fce8a771c2c7a9452985ee0c0c91b451381de027409587e88a230c9c3c8450986ae4e5a283ce511df913fe0fa827a89d31b9c86944db8d361a741c244d985b6388226bc5d710051266200831b087512461f4808b236512168bb8c4888a30cb486c444da2060d4418b8c48887710049d8900705ed0b8e023955d05c510ae09281191b7d101e31b86fb26a10f763fe860487b30c6c26643d78a5214c43cb42e3a4da0b8a00ac0151a850f4600a8eec8797005462240d7802a035a1e0c01516f50e3600a937081ab005406a4197802a065a065c01501950e0600a934486f300546ef436f802a493a1b1c01510510d8600a8a0c86bf0054abe435d802a47a21a5c015245d0ce600a8406863700549b74311802a4d32187c01525cd0c3600a923e860b005430f42ff802a3f7a17bc01507b90b9e00a8fe8803b005400e42e5877a48020d3c0150c0a4dbc0d342e3808e467462442d9a86a004ca08404f84d6013ca1742d782265b22161d32d24910afe42188830f7d0af62c791d68577561418686f52112141215ccd2d268d0ac659386e30a9e4482141c6d505650a06255854309c509fe210942a84fb00548bd83df080a0de41bb858309d2113421d427b8d465a4213cc3e718d509de384850684eb1db49a7424f8b1e1c7c61b42498e6e306211cd19d213108d60fa808b080a2e3a113c4bb2649014e00a83e123de51fc0fa840514aa377c76a936f20924a4c135825904ca13240294203a116064ca1a41ff802a42f48ff85890e020f8c2ec88131a861bbc18491e516e205ec0c541a98f6620f45a541a7830e06340bd86930cd1069600a809d0039065619186272061064e0ce904882cf1c14a3e41638d1e44ea0afc02106dd05761d78bc682b3030c77d40f78ea21d5454240f5923e3c0c1d88dd2819b0f94a5791f8816b4624174408f802a06840d3801c80e300545c283c10e8901861f780cd114901569d49049145d014e0aa9098803704548514019807a4d6c1ff81e32d1e0e7a00ac01b00a6023c00a805500c2158424a877b0ede123c00c851302c6061200cc01900e227a433d89c080e3006433b86751371018600c866b00aa1a7c00a8053011e0d7463690f300c2279436486f3091e27dc33b89bc80c3006402a80150cf6123c4de401980aa014c047806100321dfc3bd89968033015400a8053011e006403880b50ee6123c12480bc816b01844cd80b500aa1a7c00a8053011e0f5c1e5836306ba0d841af848f092a1abc24185031316263c3ca898d0826135c81b869d08563d9c6a98d5112e6211c87986bf0f4a08e42c985a3132502d602a801500a6023c1eb83cb06ba0f4424a87890ede263c4cd848f0906140c4c580f50a6a135c7bd407180aa126c00a4061802a018413d827d0ac2015400a849b11d101860ae8327016a0154029808f0d3e))) (q (ReplayFast.packedGroup 6 0x4124a15826f24da1cf4319402f875252b403f883d005e17940a38db304c639440e8878c828f0fbc284402f908a1f6c41d8835104a210c41b879d0fde0d5c03f883d10361b0c2a583a9008e0fbc0178cab194a32a47418db30bb20b9472884051cc2390c0b7814702ae01841c3858f0b26166422a845908ae22142be8369084a19c433b85c7035657447438635036e227c31684a90a3207dca768379169a17ec5a341b7880a17646558635113e18a4316871f03ee53b42918d89028a49b4b508e3082af152c1d480012a36055ca8c41479ca2390c43381472a9a15d40e68e3106d25364729416f8966135a0abc5770afa01fc6548ca5107620d42a583ef24e603bcacf8e312b36068a0a3ce511c8632ac023827103620ccc43382072a9a078c71882c5090900be41d8835104a210c3ce807f07520fbc0178db704c600c473283bd028e0e1c22a844901de40cc85a84a3035644da0a3c3bd00fe152c1d483ef089240cc85a81ab0aea0bfc2e1809d07060bd2017c6c30752093c1ab883d273a0fbc03f84af107620d44128843106e1fbc40d87cb10ba2114361854b06fe0ea43cf82e50baa17243ed854b075201fc1f78157190a31fc6418e3d111a03bc01782d3036e01841c3859908b2115c40788330c9a1f9c3d081e1100a0394195814702dd078616983350d561d9437181e0836f152c00080072a3654642128575036e530408981252c3e20320dbc6e309ba203493d959b1c4d00be1d484050956152c02383ef0e9618d40178061070e163c2cc845908ae18a4407864d0e3e22cc291824d028e2012017c4ab07de0004017802d2a36109c40788330c9a22cc3d087e3049a06dc07287e91409093601884050c1209c4126872b26aa148c22a813f010e3624936415785ca17542e487db10ce055c43385d50a960ea403f83ef070a01841c3869b0b32116422b879b111a22146628337220216c42da851b06d11e6e255854b1cd232343fb87c32b5a148c08c87250f350e1643385d50a960ea403f83ef0002001c3fb951b2a321ff419b91010b6216ec28d83848ffb01fc6648cc511111fde73487c32c2a08a4a0a80df1c9a566c71547c3992600c42028047027e05140438f411c5607dc94381cd2b3639320abc63509561f6c2a583a9008e01fc1f78405113e4ec40ab8061070e163c2cc84590c5218b438f81f70a464a1c0a287c318f20734acd8c868f8700c420284ab0a961c7c291813f01021a6c31a874b1136225c3b887e90b6a2a6a0abc635080a4ec444f80310e9612ac2a583a9008e01fc1f7837f0002001c01687fd111a54640ab8b070a46505434e871f111218a43fb8c7882af00c4202813f010e02040fb928702ae2a5c54887e9092a16ec54d415782ae0394a6087c3039a4a623fec635080a4ec444f874b05ca12ac2a583a900fe0fbc1bf8c91191a227429194370e3e1ff4726489d805a00bc0188405095618242a58047027e051c44b8087100a07dc45b92870e562a749aa862707062a6244dc4050c6a1d2c255854b14da2fec02c8a97112e148c5a0871f00f63d2244bc4ab028e055c4028ef3298222ac33b81cd0dd11e7e6d48c43012210147c688930c6a157c6dd8a59066e0efc8808a4d0b1206ac850879f2cce0632449ca6d14be21641df46c38a960ea420883a900fe0fbc1ab88930a2e1b0c742489380fe224c44ac2db0f29224e421888300fe0fbc4498e850f7e390a449c07f108a1f6c41d882510861fbc41e881b0a960ea41f78357095e4a0c9ce8cbd198236e47478e490baa0b947338867111201841c3859908b2115c442888d8afa10a41b448898a960004017802d2a3610a421388858c9a1f1c40280e5028e0ca40b7486783620ccc8804859a40212248ff484f8b9a1d9caa68e308bd70f9431a85ea89bf150c26f484b9c8e0b946d448398186399208fc4b1023d20a69cb8e8a8e03177438048138bb657f2408c07f196e52c473348078ba6570a337c54b106a12d40a2866f2a991ff660c87868a371d8c3b2851b09ba56b23fdc55f09411fde04e87f5811e40623f4ca8d00b62a423e6ce8d06c63a1a3e2d577205912be25784d6849f176420281f514aa18dc127862e8f5f4a4c1ba479787c2442a3cace511b711cb63968e668a2f229441d88251086220c1d483ef0b2a172c61a923b0c22145caf9478d9c86463c71e478b9ca237b23c4caa118d11e1e31a8bd884a3073c1284785888a1e0e2ae8d388f0304847e6477f9c32553c709477b864a3d023bbc4ab21d91dd680a84011e911dbe1d18fd28ed31c7c7a44767a73a54423b0c5510e6b048ca86472da31e36e2361c4ab18dd1af639f862e8d7312ac2a19121284913be2ec84ef06f11a06383864283330a741df8a4281930efc50f407fa6460ea403f930d019201fc0cc85b78116408c9f78f7d03aa3cc20ccce51261a0fbc1bf83bf178a1544984883b104a022c16d93ef0b6e1b0c0cc45b783fa19940b48d5b046a16da03fc07f0d024bc41f18e930d723c6c35dc1d510191ae62d7868180fe032477c868103a21ab2340c0c900fe3be441581cd1e6101fe06483ef00fe0f8c74992f10d022034984883d10ba21e435d92f50d711aee2a884e88d730fbc984883b104a20f41f18e93101a15446858d071bb64e0c6f785930d72395474f46b98f962174092835709624afcadc94392c72) (q (ReplayFast.packedGroup 6 0x50aca5885eb1c9a023422890612c0e1c9488080e5035a3fd20bac7110272091c17c82fb06260ad20a3c02d07ca0de4254835707de0ea4206883b0ffe12f425f88430fde011c03f8c7d285617ac71c8337220206aca6d81cd1c5102561f284c106f100be1f284cf008e39146598379095212fc25e84c10ffe50ac71985eb0f9a155419b91010356536c01482b3069e0a7408b8ad309d62ed2016c02d005601fc0178095186a3a1204ac07f07520fbc1ab81471d02025474194ad2c7e20ec730844902ea07547294175aa42213a0a3c40500fe32ac1bf804707de02547418c692c7e163c7308449230255740a381f50a56055c93791ad079e57f431986690e7e092c11c96e72c41055e39d88b8828f0744721409580fe52c465b8e60805f00b41d4807f07de0d5c6959343107a20ec8308825265e4e0c26d802f1cce52c4747882900fe164c2a883ef06ae100c22a87cb10ba12bc36e81651c6d00be1bf802d07de0ea4695883b104a4cbc2c9858f09b64e0c41e90610aa2010c03f802f012a051c1ab83ef00fe1f2c42e8551095e05940ab81d5238612ac7318e33132a00a20abc52b03ea10140238e891976399471a939d08920274a9092710b9249fc8c9863322ee18e482287c4828f0d5c1f7807f005a34ac41e837f005e0ea4021855120c220ec412932f012a051c22483ef075234ac41d8825265e164c26d9383107a1f2c42e90610aa201fc1ab84af02ca055c72293971c8d055e0e8807f2c01051e41c93971cc502562c78a55012202542af86351125025652c83bf23fe16242478a6b0b5a29ba017c40507de0ea4695883b104a4cbc2c784db2706418441e802f012a07d437584550b2621740ab84490dba1f2c42e855100fe0fbc1ab84af02ca051c71c4165823256e4258822b0cf9051e1ab83ef095e21e403f8e3518f2470c2e681d50dbe12b40a38e290bda1e9412385750fe2211caa2823b08622eba0abc07f1cca39a40ea972302c902562028d2b107a1f2c1f79061008601fc0488f8d012a321471e82e3089249fc0088093013a0204a2c8e26812b01fc02180911f1a00bc1d483ef1a5620ec412938308aa20fc3d58551008e0dfc0d9804b01be0254322855b260603a452c8449077d03a62ad87f909421acc8ce409594be29b4512849503860a341438a7f149e28ec19b8672805f0fbc1d48d2b10762094997858f20c21544021807f06fe295404894b1077e38f452c81b30ab602447c683bf192639a450f82e3066e0a34525402d80fe00bc0168db307520fbc9848843110601fc04a8db90b2a0b6caca8da8812b0ea41f79309107a21e4201807f1886011c1ab80951b6e17340ea92bf1b56369c0a78c811b761b7c0e885ed1b5215d40fa9539225a0a9484c409587520fbc984883d10361f2c201855100fe0dfc04a8da903ea2954aa78637248e163c7a483bf1b5a03a439d8bfb004a19547f040958aa2310c0fe80911f1a224c31a82e3048203c404a94b11b5902560488365111a0efc3788a35140650c48258da7012a0314a0a402d805e00b403f83ef1ca2390c452884311061efc742883d10360ea43648e511c86055c0e88e8282af32ac1728e6101de3944123942f05c60704a3794db0fbe45b2016c02f005a0ea41f79309107620944218883107a100c728807f02ae39242ca923b1bd6174c3088455095212c438f853f029e389a0abc3a907de4c2441e8e5100fe055c1d483ef261220f440d807f101a07544258e3d111a391c0928357095e21742a881751de6138c21286d90dc60b4c2ad8c810c6a04f4523417580fe0fbc40681d5109638f40928c7f07524c2441d882509b621143ed8843106e20fc2a883c5095a12c40ba880f1066389c3f387a1190211440f081b082af03bc7288c8510ba1544a1882471c4e56e421281e4828f1b942bc85ec805b0fbc1d493091076209426d88450fb6210c44187ef107a206c2a8802f00fe0d5c3df81d1005a3a3c1728e67111a073465e84af10ba3964a188e37023256e425892bf084e138c2ea8867036d00b60e6835707de01fc023802f0aa20ea4984883d10861fbc42287db028e20ec41284db03a212bc3e5885d005a200c2ea81e702ae321c115817683cf39440898119218e31f47148247051250bc171415782ae15447288ef309c6109433b81b7084e324c726824701de07968b6942f2b420b8a0dbc64d0f4a1f1c45181b70dd100b603f84b1005a321c0bbd43118f100b625883c500fe0d5c1f783a9261207440ab883d095e206c41f850f01de05944468175005a044c26990c706d238a42ba82471fda422a0bac1770b2615dc2b341659c9a50c4715402d896212b41e283ef261220ec41284db108a1f6c41e87e50aa219343d2886f0f8e202c4518851036e1ba469a81b106520a8c01681e5100a05d40e5402d805a0e1c0638164836305b40d88170836f0cdc63d816d0363031407241579ca200c417283bd197640cc6ca81bb05c5051e72881b10666219c10392bf039a078c624813f029e054c0a8816d18fa38a4aff82d6805f0ea403f83ef06ae00bc6da8e812612394441e8e45028e3a2413181db1cc600a42e692bf0a2638ca0a3c37f00fe394472283a907de3a049848843110620f442e8551008e03bc3df8e8b03ce17642028cb31d02566c1238e33285e56e42128b1b285a45b4568809f2b42) (ReplayFast.packedGroup 6 0x2ee017802d191202ec6e842f587be113c8fc42e3854e1b5a017c02f0567075c016402f9ca200ba0f0c43706ed00be1d482b30226078401786090c7e00b41bf85950f4e34fc605805b00b2593c69841e19ca20b8c0f0880d03a600b20f0d0cd05ca0ea401682b303c20bc605d81231df10b8e697802e85af192425d853b080610d491b82f6857f3f3401642b3805e00b41d48c35268e00048c4402f9ca200ba152c1d3012d00be01782e50176463c0168d311e36154401683ef06ae0ea4984933f107a20ec000885d0f9612bc4128389070e164c68583650a26059474f428785524794a90427da3fe114c21f923707c216241ee424f824604847aa41f783ee47ca126cb1315bd00be017824d049e3bf401681d9219a025a127c24d005e011c01683a901763bfc2ec8cf107ca0de41b184bf097a130477d942b1d2a152ca5685eb2d7e04540a2884508a248aa126c02f049a02ec1c9424d805a08ae3b780bb0f0220320fbc6812a050786016802307de3f34a749381022604842ba84252c3e01860e7880c805f0ea401783ef075200b49d9883b104a136c41e87cb10ba0d5c07780bb1df2154499f84af03a600044068061070e566c2c981651d2902ee0e7802c805f00b49d9883d0f66206c9ff869126fa10942ba811301de587c05d809d22cd00b603f802f03ee08ac16d85cd0bca2c2c0f0802d008e229441e883b10f2499c7459183089e4cec756849724ba38da11dc6f524d108ae11581f700fe00bc2f2802d03c20f7c1bf918f0882024411d422b805e01fc72481f70bca00b40f083df06ca133c8c7844123061cb4048837d0c7e0e844508a670aea06cc421842d144a1e74426818303b6171c3d19495147507de0f0802f005a01fc11582db03ed08ae115802d07be00bc03f837f231e110404891ff04770df431f8595287e29e2115c02d005e01fc0fbd20b1d1d07860f0807f045607dc731807f005e145c73341f78bca00bc03f83ef03ed08ae0f0807f0456398c03f802f1cce0b6c71e854b07de0ea415f8410845700bc03f81e1074608ac16d88951ea23a2a115c02f00fe16f41d1802f005a01fca93883d045608ec12790cd049a5be42548dea849b187c321824c849f0e8c017802d00fe0dfc1df809114be190c2ae8a590a9632dc6da424d88a20d3c5278bdf17a22f9c02d849516b216ec5f4423b8aea3692115d527107a1f2c017802d00fe20447458db9219a52ec72c96391c6d079e1f294ae83c300b42ab81e100fe0ea401684bb005e2294421883b110620942f283ef0806079c73381f7ac7e225406141e78b2a172c325923a83c301fc017802d008e155c25d85bd08060f9429d90c105ee48dc18184350c9106de759940f071506c658a9521055257e20bbcee723f1051ea1a8139048e5a32017c14703fa0ea4016804700fe0fbc1ab837f080a39440fa8177005e45ec1ef88a5107a20ec3e588250362465c227918323f2160c69181b718d24e0c2c7845503c232cc3378c7c83c3113c8b992d126c506de6da96391b4d06c601683df080a011c8cb844f230604e458a8e5b0796125c8d693c70a0900be728802f00fe0dfc0d881b703c10796222812d2b8106de0178e510362229441d83ef00fe07d4202802d06ae06dc8308c691cc6163c337965d1c5506de016807f1ca22c5409c88a5107a206c1d480471b5a310c2bd8369036e444c21283cf07b61c3c28541b1875201fc1f78e651d1236dc83094ac82ef00bc016804700fe06c40bb81e51976075464541e5a2f646047ad4177836201fc1bf817703c307547924177828e39440bb41b1808e00b40d883df002a12ec20288a5107a21e40f081e50aae43020f2ccaf0bbe17248bd84051e1a155c99d41e1805e00b4023807f1976311a0d8c02d0976051c72884050752011c03f83ef02ee229441e881b02722c540d883cf0bc2177c0f08c93087a445a0f0c0472c7e15ec1b48c43084a445a0d8c07f1ca2091c016813903ea06c42028047036e324c6d68c690b1e18cc295873b0e7e08e415a834105e106de12388a5107a206c0fa840507520fbc9d6857b06d200042128061017e5a342c78011286a464c10c80828363053c0998fe100222d720bbc02f005a01fc7328cb70cd5051e03f802f02ee0ea4016804707de051c0d88e471c8a52b441e86bb190a09f4722917b080a0d5c0db91a48363051c0bb81b1005a0f7c45288450fb60744202802f005a01fc04b8e890a9657b41ae8e34836f0f7c260813326c6177c8898f0d266106c60a3840503a200b41ef802f008e01fc65d8139035b113c1e58c4682ef05dc017807f028e06b40d886bb1c8d06c6017802d22f60c442e480152a3e113c15981b1044e1564352802d008e229441e8879267630ca0d8c7150c8a11441a78beb176e07441638096835b051c0bb8015005a011c03f81ad190a311a0d6c14702ee0054016802f008e01fc62381d1197505de01683df028f01fc01780c3157100be01683e5008e00bc31b80e5a3de51fc2c385810df23f62017c02d00fe0d8c04a83a907de0d5c206884310761fbc01783a907de103441e87cb005a0f9403f8379097e05d4072880d2c72389a072c02d07ca0de425f8175097a12a42a583ef0752103441d882509b621143ed883510861fbc41e87cb008e01fc1ab81470ffe0514acf963910ce148c22c8c8b190e)))) (q (q (ReplayFast.packedGroup 6 0xfd40118c5b18be0d5c04a84451b8a295c5e481151e9612d43d89239000e20943ff857d0aee0e1c2eb9272887f482c6f9443d805610f40348091005600041bf83e50bb252c404a8657077e3adc0d98a1f062241fc4678155143a3dca21ec3a7087700048af87a903b255a4388800e886b133c0154431802a10ea1c2c3370aa605b2101c5451cfd00b6202813f00f61da4291402b86fe0e14000802b1e1e29542b88203005910b63ba94a4805752c4015402d8002003c2f281d3005900ae2f2802d00560004a75402b8bca00b41c2802b06fe29541d2c571040500ae0008ef7074a0004123842d1baa00ac011812327263ce491c867f0f6910b60918f39247210942ba80ef06690f7619b855317bd0f2e0488a5e866b091c56841a787c210142c485d90c0a0c6c8ff843723ca0cd40d34329919e41fc194438d82920534162838d22ed0f060a98151058a46741c6d5ff2a090e162f281cf00590e0602d805720050c7e1028bef1b362fc2180c82b23a10b6604f809d09990b263b5934e857b0bc45c24249a52a0bda0cbc5472b61036e20c841d0939033e0bd83012c6e06241c080ab015e19e2030c0212575017605e91650cf1014e02d818c809307040bf83c0805b00b4000837f00a601241bf800100a607d47288e7b0116441469283bf0cae4fbc51480db197d012600084911cbe39446d88021005639dc1bf8657077e07d420286371e9229542b88203001e049402e8187031617fc0d586d90d8a4014024954f0f5239e442e94c080bb15c40c99049043e061404782c901562ab2016c02d00ba000403083e31d2630cc789406180ba000473d405d800217648ea83e1080a162460981430c0a18d4978831b0e2e328c13e402d800223fc000837f005a0fa441592f50492003c32b802b00c20fa4415800f217a04a497a85d9080a28fc02e86ef0c020c6c31a8b57200a2b440c680a7032e40a2030c1cd1ded01762ba8021070a0db440c8ff103663a6467e83a32c723c42016c00106fe390472f9583039a003c123802d008600ac15e91eb0aea1094845818d22da05e4814402d800239040e6800f048e0dfc72f9583193e39dc65184051b6200c4a17802d05b2033c0418081194e070402e926d063e44e4b178b1b2a5a39e43338e2e805b00046d88e41039a003c123837f1cbe560c73b802d2116063403080170356015c2a983370172566c56881131c5e1094258886109c2000c431885b0fde3fc410381c523c500b66d88e41039a003c64f8247285e39dc65185d9080a0dfc0169049071a0e8c1e58c1905e253cc9a843cb9946327c1d18e7906f2091ca1785d9080a18d42fa855f075618cc0fc807b079650ac04f84c9083250b48758b1a8797132c36a8e2f05e605145649103167e2d0c2da8b2a875710143108071064a436a1d1c379002a303a1c6c37f2092327c65185d9080a0d5c1e685f7183218b438f807b2d7238bc2588119071639e41fa81450a4621a43e58b35257d0e2e39d8389a30250aa029c82f261a39ec52a86a300a50e1601092e306d907fe1f1853d080a050c2c491ff0bb2475460992270dde106431a831b0e2e2dc466d818d031613340bc81ff04ba070a19ac8cf20fe05ec2b9859d065330fc0c542f184ca41247ea42bd8042470489a4249ac923c4c6ea8c411c81018673d87871cfd00b62a98547005a4bd473d8ce11cfd00b620283cf005a39ec73f8e790bee0922016cd2707d23dd2000c02d03ae0af40168001114e044c152802d00020eac1f7840d0fba20fa000c3a9005a075c00093b2805f52b470d4001805e000403082f124160ca426c42778aba09da194c83b005e00049058c7107be45ec0fe8add080a11041be858322e60bdc2e485e122262c5493381b71c363ab46e542f180c200bc1f782f1107a58940308001248e0ca49a3868686530fbc98442f1800200bc01683ef06ae0af470a8c7101fa372c15282bf813a07f456e8247050e58dc2c1936681fb1f2c3d9811d09624afc64781c9000603f215ec00107c216248f8800085671624ab0406185660004017802d2962073c6ed400180c20eac1f793d1000101fe2ee908880030af4030802d00fe453c15f8b5f057a000401683e502420454b768ea4857f01841d583ef057e1eac9a942bf80c200b48a78113075646c215eccb700c108ae20f847280c3018401782bd005e0184000802d045637ec16d8061005e37ec6978dd084570f9462a8c5106f212fc25e942b23de073c6e840618002018401681d703a6025c01683a30046549c41e80bb90365ac2030c00100c200b4017876f01760b6cab940bb805a0f948f7857529d10186016822b000302ec15f802d0002075c7be400181760afc000806105b61e247bf42bf805a3224000c0bb005e000415ec2b31bf1000601780bb1bea01841bf8657005e00b41f782db267e4c246fd800110760af452a40bb996e0ca41d18061005a00bc05d883d0f66206c9be93ff0d22044c0e984250aea587c6f340bb805e00b40eb8e152db60b6c2a585550efe385a030c02d05e2018405d82bf02423cc215fc061005a0bc405d802f024e37848ef880c80c332dc15f82f1005a00bc0308dd703b2379a030c12700c10bc601680bb066a0bc21c1c38d21310cd605d8113005a0e8c011961d103a20fca934329a9ca00b205dc02f005a0afc05d88a71be9) (q (ReplayFast.packedGroup 6 0x572c500917700ba04f404e80912ca610e4334818d051a17fc3798b6b04ea08b421a96f514d909d60078451192908b63628fc50ca902c61fe85d90162039e19095d2816302c41fe85d9276209d4b318241045a2e940be95ff01ce026c06b91d884eb00b404882748a43233c29081c284eb02c41fe85d92762331c1168275046745a450a40b1816217641fe864681630ff42ec93b1016203ee07d81bb0382052c13782332d8d052e01b814a81f758440c4801702f202e4076925a81630ff42ec93b101f6584405846478642095c132802d0c8e19ae01b8f4086430c94190862e8c8f070c9308189002e5a3405c807508b114867f2864686d31a2c81d414b813611b4073952d01b903ee0168091142a45a404e80b9294240a2058c189002e05e4335402d87fa176431b93b103fa199466381f30dd204f404e94a1005a02dc058824b048248545d283610bfe00ac0a594f7243219a437990510ff500b6374813d013a07cc1fe85d90c6e4ec40fe86650d96199cb31802c80c348e41b48e77256639e2016c6e9027a1b2c0168113198e07f433283fd0bb218dc9d88587242a02740f98667030a004c1e885752942003c92381f501f642447a4821f027e45dc0a4871f204e0a3c02e84250a420e840308e5f1be63dc47b99319201e12e2030d2391cee39e40308db08a4315d487f84550df21c3c72f8df31ee2148443893188e1f15d46c8958a8df3157c16a8203247217aa365c6e9027a0274a5081f307fa176431b93b103fa1994abc91770055080e73b82031cf107ce31b83fd03e61b2c84846f183ea087a085d21502151bae0e98e5e8dd30ff42ec8637276207f433286e904ca095c0f9909122ee0602374c3fd0bb218dc9d881fd0cca1a04374850b03fa19941fe85d90c6e4ec434080b900ea010492f46e983fa19941fe85d90c6e4ec434082c303011b2621c942a8d8b0ed41d78de08d8730ac613875517bd1aae31b81f31e921ce482d469b95764e64591424d805202342a4824c8cfb580c33e469787fa18a41c8853e8d03004400b809b2dce0614120826f2d6646a233fd4a104de2e94236925f01b919f605c9367017e11ec03a83988ce711a429f42c1973a1a5c5d382c1177119c62448d208cdf0274a5082750cd7497c05c414b813a55e40a5802a8ccf06f45d282fe85ab2eac16a8bfe85870b0c2ff46338c6e07cc319464da2da50b48754435a4be193405e96530912123c21c86690caa10d47e2465594720b541608a7110ea2912326ca3505aa0b045318875148518ce7a48319043d142eb438360871353dc5d290fe84eb02741258241242a28c49248ba506c217fa016c02d027a06060fa90910c6e0ff47a483252d5617649d881fd0cca060439d8239071255e20c0c32502aa035ca96818102fa17fc13a821e805b18dc1fe81f51e92424419296ab1ca217649d881fd0cca491c0a79177029206f410f834728122e040c685750a16027405c805d0c66044c2128e1f0c960fc40168db3279637d2016c4ab005a4aac270464b83a636d2319d6ab07fa176431b93b103fa19940fa909122ee06f410f83471e920c94a0481491702053c2858327027e027405c805d02261094319864b076a0fc4b5583fd0bb218dc9d881fd0cca07d48489177037a3d240a4821f1702063492381d30aea373c730464b876a30e2319c63303a63a02319c55124560ed485f450b83ea424431b83fd1e920c940a796ab1ca217649d89247005254943198de10a16379a319c3f1076a102c857809d0172017408984251872453c72945eb97f23de22ebd4ad27a658e22e3c477073d16f638686048b6b044c35c430987d2176420082f7002a18dc9d883088b634054a4682ae8b2700f42c945998bb218d444f911e8b27319423e839e8ae70ebc6e84309861215ca2bcc3b7173d15ce30090692add159e90a92408a3307f433285188ab3187458745219ee23dcc25585470a4114760d98a248a370244259451987fa176431b93b107ca29542cd91630c05142e2558543075e142a28bc83d0f662f22285c3fd0c6e07d48488f49027e1c7c26e450987e2534227ac3b1167513761f890cb0815136e299839e89b304742588b82805b00f431b81f526f600b484844d788aa1472269c0910abe2882259c4f5010112b61d0911489230eeca20448587e2152ca56959f0742115487f445988f643fa22bc5550a963e92229d0490c5510fe2a184ab224a5092019c1bf0066455a184c5d908020c2417b443d8bb218b47a485710e72035c7f2442d806a028c00e433986364012188c5752dad039637d84cc805717fc99692fc800f001c0fe86650c6e00ac1f280e481f718dc0fa814f0859001e00393230055014681196b7147e014419c409586f2505c2774007800e0d8c01540078056001c0008c9f194617641f280952d7e16042c3917306f1025600380011cf2025471784b5028a327c720800f14ea0a7407d8ff10fa656b41888e7e886b1bcc398878e86230f941bc84bf0bd618d42c085871fb1001e0e7800700560004188918f1ded0c460008007005617641f283111e2202548668e99001e2f241c3d09d2c71001e00085d9000e37541c38ef7074e00ac1f283111e22025474c8bc9022a3caa1c3d20b0055032632b80c8800f10d4015806900020dfc21e8091087e0d9472b83bf000217641f283111c16) (ReplayFast.packedGroup 6 0x1d42ff8101012228fc02083fd0bb24ec4055943500260e6408780d10965043e12383e9163611e43648299054e11b481e410180820ff42ec93b103fa07cc33286810cce50d400983990de20d041c4826f01a2476205fc02d00ea091c08082f905f60c4c05f86370bee536c84582b5119e0a340bc903c817f00b40808075017d0406016824707fa17ec33e40bf87fa176401682472a620bec0c0866f017d01d6123959b013a04aca90807508f62e7a01fc05715a100b60168c41007d014631085b0807f04042c3802d07d2490485e9023198e0ff401f8051007a55ac1d185670506043c31a85f515f608b424c855f0582052c007808d2a4a0442116c621189e2e120a5c50d28e241bcaec927e821f0fa4ab583a3007a49041fe85d90c06039c18d82d90d9252841c783610fc100fe0808587005a0fa466383fd0bb207f431b947f0cca4ec418d866920d2027c01f824106c21aac5d2403f8b0e0fa41fe947f063607f43328cc70bb218dc9d88669013e52849208419017a00fc17f863324bd00fe1fe85d90c6e4ec48118013007e0614b73820b0e723d22080c02d07d20ff42ec86ef23de180418d863506724744802818b02f240a456840fb87fa00dc12685c5003a09fc92040afa50e0ff401b824d00ca43fc0bf80d52bfd01761a490f125d900b6057802d256e02bc1fe805d005a176496583490382598a057c0fb00ba02bc0c1966281f7017407d8037015e04f40d2817f2cc503ee02e80af0b0e040431a828920de331c2c383fd006e09342fb806d0ace18d48b4837907460aac141855f059e03ea080c05d285e0a24080822f008e0b3c007410182960ff401b824d0bb2039c137405d805a017431a834f020102feaec80be820355ac057805d020217dc0368587198e1c52080d56b092202bc02e85f50bee18d40368587005a331c2b3822d013e4904a1586cf02025764a38810e845b331c057858700ba17dc0368567092217d431a802d017e0406828916905a228645058b03142d02fe05f80750172010481481850026116202ec02d00ba17641fe92cb21e202bc51f81010e1e0f42080c2330bb20ff4016805d147e19bc05592cb276202bc28582330bb20ff4016805d147e19bc05594a12ade024496590f1276202bc0c280bd00261b2409e92cb069e1cc431786d702022bb2055c0ab2bb10176119802d147e0174055824107fa17649d880af0b0e331c1b0822d1749017602e802d147e08cc66380af0b0e0ff42ec93b10bf61c5202ec05d05821244119836902790176ab7802d147e124411980af0b120ff42ec866b00ba136c1b4c1011fad017608983fd0bb24ec40169577027a0c8407f94a12e4a0da4212925f00b91266055836087a30ff42ec93b10b0e331c2fd83d109320c6c16c86c901791c562b3813c8e1f09042ec83fd25960d22337d07f051a1482119c0af005a28fc33782328df3027c05f841907a119be1fe85d92762161c6639215146219ba119c4910465191e1fe8081194e191a087c0f7021d1ba653f888714751b2e8598ad709060102168ca0b05a22862345ca8114fe1d6c52743398bf20ce40c6438980820e2233fc02323b919ae362800e86d30da4007464d883a106425045b1979a08045c544dba02a52345ad4491805a024207bca8901ee333c52842ab87fa186c2484071864a01c20bec1cf1e31043e89482d28217131477140b787fa186c26d40b394c21d3453240b1829a3d02057c10b016202dc31a80b30496598c0be8eef006e015caea801d0abe02bcb6c410b816e00dc059810b021e04f2088cc311b3230b43a88be082170ff405b8037049a02c431a80b320a20904125806d005a331c08885b102160aacaff45b187fa436c93682ab813619fa126c6a52ab5044612080370c8e090403696630376016c1c4410f834a05f4b3140b3816e02cc33580b3021e053409e410f816e598c77780572c0602e207dc24d001d02ceab580b7006e02c403680fb027a02740d294a10c9a02cc087966323b257fa087c0b100da02dcab580fb027a0274a50818d03820eec1c440b7807a02c431a85b120a2092c016809100da331c345826920fe043c085813d015602dc90a8111055633ea085c10b0d95043e016868b20fe09a405886350b624144125809100da331c2ec8325063a043c5ea80b715b617e436b8cfa821f1b2c04e9215021d1a2e05885b1005a02443458fd68d9745a4503468b848200b4048864689a7157c04884d3040a2932323c06d07fa4d6c7c6861d29f916c601e802d012216c47eb410b813a042a2d8c18d0b6202c22e3ca4d040228aa2d8c02d20fe024403683fd2ad64d6c7c6861d16da31941cf847700b902c605880370bb20ff42d883211e8116c60588eef07fa17649d880b1006e16c40dd81c100b643fc23685c504dd16c6b3180b086d320340148c390b8d08b609e83212762044415585b0816302c4081c5d901cf0ff407340b1805a08b405883fd0bb24ec46638369020602ac323813c8cab2bb4317464784965b3c08845c7839e394a21ac03d0b8e31921b4c02d0162040c09e822d07fa17649d88241015652848bb422d84c208b213ac3fd0c4e0da420b839e820700b40488fd7005a02c409e809d294208b41fe85d92762497c081422d84aa070cb08410387fa17649d880b1027a0274a508103244e04040168091198e))) (q (q (ReplayFast.packedGroup 6 0xb405f80b7002201b42348ad70386536a110c5d9276217fc0f9c70d172101b601680b700da02fc00882592a0a08f481493670ce20cd205bc0bf002200b40f9806d017e00441fe85d9079a17dc05b92cb04420d443bc8a8a844317641fe802d017e08c4337806d002208f4aec943524fe004c33840b78bee0fa41e68011016e11a401680bf04620ff42ec801104aa0244110425586421cfc29f422195ae0ff49d892dd04dd02de1f480bf012200b42fd823d0bee01b40088469173e12543458a7f150219b4374406d802200b466385d9016e0884300860500da1c3437d82552ad619a212ac4c315b5088600880b7005a02fc0f9c2312ad60e8a085c4c3181102de05f8011005a0f340858787016e06041a88317113106061469504816f042c01680bf07d208c400890c3079a06040f980b720fe536a0f9c3fd047a4d9cb13861d28c1060605f802d021608c400890c3079a331c1fe85d90bfe1c3437d866908de14dc19081810a42536a0c0c011079a0ff4861802d017e0fa4118810b0bfe1c3466386fb0cd211bc29a8ad701221e1c1109505047a40a49b384a104ea07cc0c082d2816f0ff45d284690a6e02dc29a4221a0a21b2c0c641f394da29fc3af8a4e821700b405f82310022430c1e683fd02160e2c29a410b88d2004205fc011198e17640fe86370cca088400881fd0cca02fc1fe85d90c6e4ec40168cc7079a042c2ff95390e1a1bec334846f15ae07cc5d2826f0ce2028c211410b802207f433280bf07fa176431b93b1005a07cc12a8341174a5a0c2348671092e2b5c137810b0e7614bca1580a323b1042e1a083fd0bb218dc9d88ad704de17ec1e6869701a6108ca15810b05be19e212ac1f307fa176431b93b103fa1994340827e817f00442ec863703fa199466380bf044347bc2c38430817f00b400881fd0cca07cc1e683fd0bb218dc9d88cc7044217fca9c870d0df619a42378ad70a6e09bc06980be844300441fe85d90c6e4ec401681fd0cca09541a0828303e60f34340866708d20884b3490b6850707f4332820f2d5a424212ac1fd0cca07cc1e683fd0bb218dc9d886f104fe05fcb7380d301aa14da119c3fd00823d1403a4011805a20ac0168283002209541198ce107fa00f4850851a850708cc0168011198e0ff42ec81fd0c6e101c8f7947f0cca4ec42c382ed05d61be43344233805a0044670855f00220a0c12a802d19c217641688283005a0044670825504660ff42ec82d9063a1bec2fa84cd21ca108420c85a110560b4c12380bd2052134c18fcfc518a50c7601680110506095416c824705e61b5411682b485b300449204255805a331c2ec92412ad613242658231242a50ac2de42318462095413081c3286908ce141802d002233842ec823305a31804302870d0df6080492084cd083a2b5c32690292a0a063488782ef217a024432342aba2925a74666875f150d08ce141802d00220ff42ec82330df617d451f93b12856490421094a1007a039c1b0925f07a108ce1198283005a004467092411056091c17986d5208a024426682d9055603dc20c904c859f414483782f304ae1b5415a42ab94c629643ae8a4a84670a0c016801119c20ff41d08f4505561bec51f942b2482107420c83a10466512424f42ab87fa0e847a28587050600b40088ce126a201b4920882b048e0bcc36a9045012250ac16c80f7083249fc837428986c20bea141c3fd0bb218dc9d881fd0cca00448f7802d080e50ac04f827f87fa176431b93b103fa19940f986670de108ce1d0849c8403414435a818c81a30804068854f0a92073c740422f838a2912116c31d2ba5080e0888b0d04020c7c1028d990eb22fca100c2010a8a153c78842019e3215247874181949e0804516414b8a964a12087ca7f15061d345404101985630a43a88bde81a3073c1014075974a4b24137401187d200b41fe824700ea004431b85f70122536c9b388cf0965004601683cd198e0ff42ec93b100221c3437d85fb211655ec00b866908ca02fe21c842280230ff42ec93b1005a02fc089824707c20fa41e685ff0aea03441d0810f147e004416f92cb0cde02aca1a94a124be45b421284890d921b5c398818080230fa401680bf021e024451f83e101a20e842ff85870aea044c1e68075048e331c1fe85d905e608b4467907f0a42055412c80f1052a0044212814b16320404536401187fa17649d88247017a33ec00886d10ca908b6016824705e60fa405f810f147e0f8406883a10bfe161c2ba83fd0bb24ec408983cd198e02aca1a94a1002608b4212850d02962c640c0c101030108b6123916d19f60a9c92f410f87c203441d0802d0bfe15d41fe85d9276202fc08983cd048e0fa40fe81f30cca1a04a50866724be50d4378916d05be0d041a284250d9211dc24486d7216e189c55b81019f8a01842f540d1805a17fc1fe85d92762091c0208101147e043c965866f286a004c1cc822d22da0a3c068826e845b0ff401685d90bfe040451f810f0cde50d4009839907d2024423c8a5f14fe16fc5124181812229b2087c02d017e01d42ff8101147e01042c38247198e0ff42ec82f3021e233c83f8521216640a40c08011013e02b41cc901d206e4e9c3c8855e8303161c1f48cc707fa176417f8b1b02961e648228629072a3bc20a5c55f0f2210e481b410f805a091c17983e9017e) (ReplayFast.packedGroup 6 0x1e62031c0d300ee00b431a85d929ba4ec42ff8011279a08f4398942b05e20fa4ab78063006201940528799091a12040798066814b50ac14b8493090e019e21180eb014a49b40aa90da80c7018c033803481a717640168635182600441df80db00ee4f341f483ca8173027c3fa40a38516027c01a836080ef00b431a85d929ba4ec42ff8011279a08f4398942b05e20fa4ab78c9701a6405405186f1068e07d452a916f2132412403b826b02aa02943fa40a382fe5b9c0c180d70146032cabb80b881a718d42ff8011068a0256378803f83262952016c02d264600fa040d051022100fe01683e503de004400385d90c0a16042c38230805b0254620802d012a07bc00880070bb218142ff82c52a060f84018803f0106329c04090410c4208bc2af825502064a1c02f8d672bfe04440699653040100fe04a8031005a07bc01f834f03022aa41a883171fc100fe003801103de00b42ec860507c2025401f90452b7a012201fc10304aa157c088905104020634342803e80b306340cd9051074203dc13f404980b20122030d1991ce9012640681cf1c9d00b60168095080a00c47c68083194e020403086a1250e012402f4061812a00b42c385890022001c030855f04aa2af40814061a8e241bc30380f3246100b601690450b0e16242c08575012a07bc00880070bb208b420280310abe09540818203175a3d1c3a28351069e3ffc850865f03820a14239806505f20e8408984a1084a01847b28f67087e3da2101c5f70755040e121827e817f4eac0328285225501660e681d31c7d00b60168095017e016402d858900220e8411e857503de001c1bc855f0c9a09fc101834f214211cc25084252d92044c057928900c336440308e6f187239b2057cf031c7e3c1459d8ef4805b161c5bf9051000e00442ba8589017e0e84016823d0b02176408180ae817f004411e8589012a001c2ec80bf26a210142af82550442090c13a81110326359a110c22104ff3e5c7cf8e7516763dba13ad65f0129097e66f8f2c81cb107c072424dab92352a121d1611f2d08f62ec83c90bee306205fc58728e241bc079803100c9025600880bf241607bc06d83bf012a0f942ec82430c0902561f28011000e4f9485e834f06f20254275869f0d4208f46c04243802202fc0f780070b0e16041f2823186f245cc117cc9b039e33e205fc011017e07cea5883be817f004406d80bf03e5081624791fe817f176405f86ef045d036e1d092010cad02fe00880070aea16241df8657017e081411883e90abe036c12a837916fa088206dc2310abe0fa49a88007002215d42c48205017e195c1df823d0d420c1436780db285508f616582211b322f4a081c379242a040a059c0b314c508c611780110b12195c1df81f2845f07bc048422198022ffc3a68bfc840b3e5c7cf8e071ede306c7d24103880a411436a82b504ca07e4626402d9936352c6b48d6d005a35c2057c2f3058202ba05fc0110b12195c1df85870b0207bc34f905116fe51c405f85f706f248542af8255059e2d8416a8bcd040a203205fc5d9165a161c5bf90510022162432b8575000e1764a6e8c19208a02fc08141ef8022001c2ec8637248e51fca6e85ff07d20f949d885750b0e0bc460c90450442157c12a822d045e00cc118862c806707bc1078032846316042d38259074a0d32117cf471f2e3e7c73a8f6f1f4a008c1d794e2845b41445bf80bf05e6003c7278f3d00523cb40118cdf29c5088692380110cae0efc31b947f07ca157c12a8bfa83e7157c12a8a5882070bcc05740e581aa11ca05fd05116fe0b02057c00f1c9e3cf40148f2d005b008ca714011805a0d7c2ec83fd198e004401683e5006e09348b18adb097e12f4a158604814f428483f828d1fca359a016c0af147e00441f28cc707fa1764ab59163002255ac66380af0bb200b43778091143645cc25f83e50bfa4224053803d0c8d00b6ab58cc70b0e00b2057c5190021029e35882430d2900b68b98a1a8023004495c802d014e1e1c008855f04aa02bc0c080bf29b606fc881835114560c4c11740bf8bb200b405380af017e06043c3801107fa2aa4a6d81bf01ca03ee18b90da817f42f417686ee815f00441dd802d014e1e1c12a855f002202fc1188103037e0ff401b825f2af60934663944121fe03ec0574103806e016c87f81f3083a088408185f9248107ceabd83fd006e093466381f3044308b4ade40bf814e0044abd82c507fa08f40e080be815f17fc057861d0b8e0b4a072d57b07fa00dc12695ff038206fc66385d900b6510487f838908e2088430e90db07d2336c37780e52481097e008802d014e55ec162878707fa4144100870d0d6202fc11682f281f71c3437d950a815f17fc30d8110814f004495c8011015e00b467083fd0bb2157c07d8275037e060c0e0817f06a2097c1898319259617d417c858707fa00dc12685d9077643fc232942b0dae0e3c05380ad2db109d607d823d062e574a12ac31f0aaa1534b7b423d80225adc04cc3fd006e09341dd8041013103ee01680af002208c40c1817f047a03ec37d82a705e508f61af81bb03820ff405f4231acc6004205fc037049a0eec03a40b7957e309a057c011005a02bc01b85010bf60f341fe824d0bb20eec020807521fe1194a15873d05c502be008806d84ae096401b850107fa09341dd80ae8023)) (q (ReplayFast.packedGroup 6 0x13c31a85d9007e47cc9d8889f03ea1bc40de843d21310176065805c80a3049c8ee404f800e0044580802d00a20b3403083e9204642f4176834f15f6491c94b91ef042a0efc027807706990186a58800700222c04016805100c21c44032834e80c72c041df805597ae0154517942b013e023a030c051000e0044580802d00ca018c03080a3000e0044580802d00c601840288065080a0b342ec83bf0106029c0504063800e0044580802d00a201942028063012a0284146844c812b10142ec92cb012902860c682eb0671020e33793a880cb10142ec863703ea4b2c9d89011171e18bc10a934f031a01862ec85810b0e17d42fd843080b73ffc05f405783260824315405180ae02940288363000e0044580802d07d2100438090bd16e2062c0bc8017031a47bc18092f525d5015e02880a500ae1e5c1b1920107420f841b79247000e00445808859034e469c62c8cf92cee326c66a813f0366136202bc05106c6014420080a5000e0044580802d0bb2015c032803100c256bc041805b0bf200541bc84c30376070458080c9019e0282064cd4b1ad259dcae48b3b1935028611c8669208257f202dc1bb038200c4ad78061080217649d895ff233a08e496e805b111615c431380d5265a14fa041c4010106536c19c4083944e1b4a032c05700a21004052800700222c0401685d9077e02842fc870105ee130c03288cf20fe03240678669012257f42ce9041187e4d9c04140cf8e1a0122064c25d04da070a050c01101b60f2a030d0512106063202bc0510802176431b93b1000e004458081f514aa1bc40ce8b79037a08e2028c0a50bb2032403083e9204642f48f780512402473c02d81fe80a3018405283e9217a13bc0528061217a044c1f491ef000e0044580802d0192420c36c855f0142014406d83bf20fe4d3c12a80ec80a3001c0088b01005a1b640309023217a044c2ec80a501a602841f491ef01d6157c064908300b6095402b80cf00a203b2067c25f065e2f742dc8be080af018412a90230192016c0038011160200b436c90bd0226176405280d301420fa48f780eb0abe420c38686fb05de062c0bd805700a203da050cf971f4a1ae47cf4061a9620294030800700222c04016871107ca47bc0244061819e001c00880490abe034401880c90382001c0088b01005a1bec38680cf00c2420c07985f906f2095406e8103003a108426680a1020e3124117926c8207001c0088b01005a420c0bd82ab01ef016c02b80ec81e7095406e86c281a3001c0088b01005a033c03080c9210641fc9a7855f077e036c06880ec80af015c02d824d0cd20e0420b84a681db2ff45e687550595033e00880c9037e0efc0528637000e2c04016908311161fcc328865d074a1c5a064c0a5000e0044580802d019e06342fc80c9217a0bbc20284ef067103ae7818f070d723c12064c0a5000e004405794db0091019606d83bf0122019406440cf815e02940038011160200b42ec80d3080a4ec406e90571e9218a42d381f9019d03769a7832506463122069c3e90c0102be31b86f0814b001c0088b01005a17642c085870bea17ec218800700222c0401680638bf617d4031406789f2157a031c5d9080a0de415e8c1880bf352c6b48d711936008ca66405986c202f201fc011007e00440038b01005a17d4378402d80221764016840100b218d439b8c190f0e018c2ad859880b3176402c80670c090166033947f00be01640168031074656bc12e835080cf017c02c802d00ce018c051c0312b5e02561a7818106a1019e0168011047a1a841c540638c6e17fa02fc01101b600b42ec805f0c0a0d8c00880070aea162404a405f80b200b420080110bb2018c02c802d00be18dc2fb818d221e0a14ad7835080bf00b42ff85d908024ec4008805e80c7018c31b80a680c717643378209037248842ff4059805a016431a8a4080b300b403380a30bb2018c3778011000e01643028637079a08bc0dd81c1006256bc20095ff0472467423586210a7d01662ec80630c0a001c0088067005a176403186ef014618dc1b182e5006256bc20083cd014a1a849e290c500f60162052c049058a4a1c90b803107825414989826e814717fc031c067005a00440038e510146100403140a38bee0e8c97a822e80cf00440f9802d06c6004406d80070bb2480403386ef014618dc081809114960cdc05740a38bfe019e900802d06c6004406d80070aea019c2fb8095874631646a58d692cee3604010854f2a31019e2c38581005a004406d85d908620fa403383ca80ef096402a406780220252032ca5b031a41442dd8a6080c717649d8805f8716306202ec0d50949013e1328319062a114a016c02d0c6a00442ec8c970bfe4f34ab794dd07d208f49d882f10e6250ac03b80d300ce013c02f834904b20a1482495d9030a18b40098aa500ba01ecabb80ec80bf00b431a85ff279a1764a6e93b100220bc411e87312856034c033956f00c62c6402f879908fa486202fc0670146120caec8422809f00b431a85ff279a1764a6e93b100220bc411e87312856034c03380650ee61de41a1804f00be005c072841b0941017e9d882f100ce00d402f83610fea50bc316826f00f6119c06e404f809e4a1a033c1c102fe10b4aff4065805a18d42ec94dd276217fc00893cd047a1cc4a15956f00c62c6490c847d0906) (ReplayFast.packedGroup 6 0x37641580d10e96157c0e1800703920374390854d01aa0cdc78781b11c8103762a680071f623c54255882b1cfa048c06e93930db21edc3ec967b070a3b4409f956f2d7107262a6874b1dee3ddc19b81c78e4203520e1c74b0abe1534068800703821c847d88f77038620ac73e41c389561c842a6802302462c447288e0f263247743db87510fb204ac0b681451da107063a580d518560c9c83c94931e8e43dc10f41b19d463d3a06ec02324b10346068932301b9069eab58d7c8327069c0a140dd81ba03440fe85490e96058e2af810d9056050a084caa9062a44fa068c0dd07e2042408694231086220c0688721100d055e1f2802326fa044c2ff956f29090346a1188450fb620ec41a81fd066e00041f283f10a921d2c00381cf1ce60ffc0ab8163069e396452795ed012238dc1dd84c1173e2f4417b847f08ea034478f85f31875058e03b83e5000e1c44b2b809107762e7c22a84752b3e18c471b41578e9603540a18bdf0e3e1c44b9980b71c6e0a440a28351062e2d02086c0dd0212001c0008047021a073c0d8410d80020f947338f6d1ac20ffca1188450fb659ec75f84c1025a00d460b82f6821303740fe85490e96001c2af814302ae29b43908091039e3a144eb876703fa091ca1781c703922e54aee8bc281ef073c73340dd81ba042407b93230219056e5a98bec821b001c72483f10a92000420781811c7d03de084932301ba04240868e5102b6011c0b182db0326001c3908e5107e215243a5840f030203da0c9c3f10a92064c727416387e2001c66187951cb2028cb8880010aea20f473987cb036a58e45e78e3682b755842ba80a31886015a0abc5490e96058a086c10901ba011c3a5800702ae1c840e08e3d19e2056c09d834f08a22fb48fd93e9167204340a28e94827751dc09d93211dd5070600380dd0212055c16d8bc503630fc42a481931cb9069e1f28b1c82af4c8c733410981ba15243a580070abe056c0848143056e069c3908c2b01aa1d1c8fd93f50e8241e40ab41a7905639220a1c34f08a22f7a084c5490e96069c2a4814307e21524742879500420ec40518109081e15d441e85ff10361b642da961c82b715243a5815b1c7a3bfc1f4872116a630aa0adc5490e96056c0d3c72102c730ac06a874723f64fd43a090790662055e195832517861adc7a381571681056e0a18e6682af05140ad82a300022a5c40484870926214c60f8891183904262a483f127fa20f442e81090287022c53641099d0a342472c40dd87e21524003810901ba008c0a18157016a000420781210302203467c805682af008c687950d0242015c406414380460fc42a480071ca2058c16d8cdd016a103c0a181210302378c0ab8ea68327103c0c0c3ff007a1c841f885490325058e01183f10286543409081150f163ac40abc3110145037608483f10a92001c06e8eff0e4200042078ef5107600f41ff818081bb0fc42a4874b000e39440ab872105b6103c41e883b0f6620d406e81a7007a0ffc07981631a6d069e7968df1033704848a740dd85b60f940038b53185603746a58056832720ec0c0c0f31a6e20d40b1c1e30b1e4244292839e82af35846fd801f2a1a048402b8f368287008c207950d107a044c40d956129063baa084c5490e96001c2af81090e42044661593f520f203060608f4682130fc42a480070212008c08887351e39044601183f10a92103ca86883d0226093c091881b0d0e0ec4b0e41099dfe3dfc72881231bf6007ca86410386aa174c1d7945081ef0efc32b8c1523f64fd483c8bbc81e70ffc01e854907f21c84421883b1a6e220c41a858f232a0e7c1e284d681db00046e940eb80023bd206ecd3701b7163c03b40d598564fd45ef40518dc60142069d1ff18261b1c8e840d197ce0d9c5ed40cf8d86033c3af87571879033e3618bed0ea62fa2065cbd118221d5460a40c9838a2f0a060c7470e82095c327906e817f081490040bd8ab60fb205cc40503f21af2057d56b2cd9029e2008156814b28240d840a387621aa202bc66100ad02861fd8a8a813f12fc11d409588061b72047c14304f9020e352816280f30f946b7401184c2004203bc3ff0b25019631c968080c70f9429d40618b02204a02fc44527ad017634e927280af04e4557404f87e656a201ad56b220d00ce0039222805b1d2c32c401184d60422003c04f0c6a17640038011160200b4383803501a600cc0244055a2da03040d2813c807f127ca16822b017900d60038011160200b402786f30e0a18d436c85d90cea00d485e811300aa064c02b90230c6a1764202862d007e01e417f4055806a1764008804f0c6a001c580802d0bf6162437987070e0a101497a8c19077e1ef402a4059813e10e402c40579ad235c435c8d6c807f027ca1540358022013c0038b01005a00cc38380488067001c0088b01005a013c37986350bb2491c01980d3252e0efc01a8055059a02ba01ad247002200cc94b83bf2046001c580802d009e1c1438383090bb218d4069817f0326082cb40827b0c565b9c3de82c900b900ce0038011160200b402786350bb200fc3b6803323e618a47a485710412061a019c04f007e001c0088b01005a1db416692470de618d42ec85750cea015c03180550742017c027800700222c04016876d0c6a0d1c19f86f3285600cc01a80b90c5500fe00380111602))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c05f80c100ae157c388918f069e02442288a4e80a7001c3a580bf20f203042a4805700a6050c85e82ed0105014e003854914da1d2c05f90790182015c048803102861d2c06480cf05d6162402992008193420c81f829721d103060648057017e482c3a580d2817f001c02b854910b202de3a580d101821c7c05b8291017d03463a5811081831d2c06081008193152402b874b000e032439081c10566157a064c05707c21d2c0038b530a92011c00080c90e2251dcab081f32ade53742c2844103ce034461d810f06760d0410781a7246e4264a7d8aea81a3125481740c980ae0f843a5800716a6157c2a48a6d0e96020c1a0820f172a02fc05b82e1019102fe5bf903f0b0a17fa041c549017e1b0a02bc74b01a2020c02b80f51e220cdc082813b069e56cc0038fb71d9a00a40f4829d0205041612a816281eb015c0418105027656cc02b8083020a04ec0688029039a015c082874b010615540c9813b08a20d3c068802907d2001c74e8efb022e0a745728bb709f213ac94f96410bfa30ec17b849528e20ffc5e8911901e9041602b80830e96157c2aa874b0219040e5db94791711015e04180d100ae39e40e78f1081f7210c062c58f2bd5015e0688083000e03ec02b8029018a021c0e68e44810f04841044057800e034404180fb010e1c4408182e9107a1ecc40d81571966015a081c0d10106031207dcf23039e3a2a043c0830e96157c2aa800701a2021c0818143038e0ba4536883d01221ecc095809d1e764e140828e451d020f741a88aa901f504169c9817c820715543a58e8b1f86048c0c78142810f020c2aa800701a2021c1f980c5020a3a0471984b1020503168678e62810f1d2c2af85551f0a3c8c7458fc307ba539453690a11f460ffc01e8aeb0212021a041c0c52646020a06ac5752911020e06880831cf2035406880831cf23dcc6c380c52ac2064476681151ca215d4a9f923881070314068800702b615540418029066206d40e181c902425b5c2ba83f303fe39446da41ff8042080a0e4c0d1000e03140ad8083005206d42aa833103860ba442287db2c9605b20e1c0291d16008c09081ff00d506d619885551cc63e1417488450fb60722041c1fd0cca1c44a3b956103ce0644a6e85dd0bb6020c3519701072e00046b8419183fa1994102415b818a07f433280d1000e0644014815b038606d409081171c6506d61f982091ca236d46598021076200049c094d31cde10942ba932d243606d2104c0230169070e0e98e8a82b7398c7c2812102b506460628191022611147754191800e0344062819103860b6c02b956b1ae1080e1d894d283e71c4405b869f01b9070eab0857527963a2a0c8cd5700ad05c69be81618f66057641e92d481bb0f9438894772ade1642062cbc50e96157c12a80d102ba03147d68e79038603560e98028818b05743a5855f04aa034400380dd02c200a419880d503a63a0465686e31852194c0928b110e460cc45ef874b00020ba453682b1107a211410a820f095221743ed8b6f172a487c7e8822902e2183c0c8825b04e20a441478425018a30949d3909b183d058600380d10e9609542af815d01ba07040f9812b16223a0438f874b0abe09544eb83f300020ba45368e6f107605841078b950c1a07143ff8bc309aa0b8461441f381a21d2c12a855f02ba001c06e81c703821c7c01180b5000229b40918f9902c208541078b950c1e30941a9943482c32f7c0678161152e121c24d8b9e838f398c7bd81c38246063e0958b1082bb1d2c2af825501a2057458f813d1621057600380d10e96157c12a815d1ee63eb473c95370246008c0c7874b000e4fd458882ed0bfe2d9c05b418f800e07040918bdf0ea247720aec0dd07e605740828e811c6604642588e511b6a00841d893fd29a620f42ba885d1029041601180b5024604120aece631ef6048c0adc0b5003e39446fb40dd9f0a3a2c7e18023262e1ecc41e815c81a3037499180d082771c445cc813b0d3e0822068c1c3038e0374068874b04061c840c781f3069e11441f2874b000e056a104c74b04ba09a43508351187507ceb9981e70e96122c504871107ca001c5a9820504e630ea0c7c0d101ba071c0e182030e420f943a5800716a6063c1a7845117d9063ea3b85c903e60fe439083550a9a063c0e78e988407001c73e80071e2a080c7688d8f1b1a543c102c3e50e22079c09994770bfe0c2c3479236840759ec82f8bc8838f037499181c683ff1edc3ec81c9ac9656020e3c0dd01a2070c0e48007038e0f9410196230b6507be22280348393071c53a8007001e07241fc872106620f942a6874b16a607fc1018e2f096a051429181ef10d2468c3e58ae92a6a13e41638bf28407071ca7541ff800e2d4c0078be523462d140a281d31c5d07be1f28b53155613e43018b512c820b1c59b41c98662153473e812126fa1edc3ec9581027e05147598ed0838f5584a3b85db0bba17240fe86650a9a071c39083f905b607240f741f39946015a0f7c355031e336402b41c983ce5c040419089173e35a20c7c4b5028a063a0e3c0071b1e015a0e1c0dd2646034406e81c30dd6003a0e1cd4f00ad03762a6874b0abe03740a18bc50386034406e800f06621d2c2af854d000e071c2a680071f6239f425581250dc619fa0e1c0d101ba003c198874b0abe153400381c71eed) (q (ReplayFast.packedGroup 6 0x71e6fb84b1029e3702072c49709022e7a058c6650aa200040fd8e5d007a0ffc0588e6707e6174ca8e883d1076217407281c71c5503962588119230e462c271813f05361b647eb9091041e56f2058c0011cba00f40fa8fe1027e5aac6d6813b0aa2091c56182051c5602c40724205908a1f6c41e87cb10ba0464adc941502d6109496141fb8aa2048c0fd83f30406174ca8e883d2a1a001408480fd1bee50c46e0420387e653420fdc1c91bf607ce00381d71bf107266759318838f54840d28353086906a60d4914e816f05942af80b6838700c40a79725034a1a4c669419f880600c41f480892582446c75481fb223a45440cf82e68383131cb9341bb80023c120c1c543095604120bec0011cd90476258811d273e4dfa0b2c645000e190a041c001010639ca07ac3cf064100b63a5802d0e3230a2069c57b2a3102f62589698811f0f6c05e9112810700046be81d9011e3d0a01fc059007e020c78980011e121d241c9408380b200fc78980011e12020c85d83928107016401f8f131c8e000478480830a960fc478d84ab01a6376c048931902224c6a069c059007e3c4c0008f090cca03d40698efc81eb3c4c00080f51e11043e0b2959e807f016401f80c90a7a04d435d40c981060164169803f03060324087854b07e219940618cf11df215741f3803d284620ec41a817d1d2a12d4acf815b08aa3bfc09b93c92c5505f6678817c821f043c0644183807e016404181830191064e1da965083070fc43d6883d10ba45fc406883f0f5620ec06185430956452c46e89d7011237441da89a909125912087c0c301d503260618ef680db0ea41d78ef4807f0164041810f007e01b40488da9018638f400080c91c7d01b62a583f1000238fc207883b106a210c4418665077603d471e878d01ce31940f1858f248a01b472440f587a63bba01fc083021e060c02c82d3007e02440dd80f503260edc0da94bf1bad064e1f881b5032506ee00081bb01823c120ddc0010a12374a01fc08300b20b4c0c1810f0cca030c018803f01a6030c0da80c11df106d6091854b07e2543435c85e9021100fe0008ef5231e0ef4332803e8327598477c4191800238fa087c059021d063e1fa914a8307016435d417f8d460e72087c1d71c81016602c810f018607447c580c10106016408780c303a23dd404b817f0b563af20bfd5b3157105f626083e707fe0bdc2ae8237166215bc21a416382423cb20adc9d70c1504eeab58d4a813357fc04c40a5813a58dc052410f80b2020c0e880c31efa3dd408780011ed600f46fc854307e206cc86883b5107a20fc422931b10ba1eac3ed8e650096037c09d8ebd028a4444adc809702af1094b22413bab3604a404b830d024a2aea087cf7500023dac1dd8f7d0a860fc4255840f107620d4a3380891571039692f959a80b3016496d810e80b303940e8808300b2055c0ad91270b064f9404b80011af23ea4701854b21a2211411b87db0275056e0008fa907e200047388e03003e223c41e87b303b201ac04b811304ed055e08780e503a2020c02c83e307e23a4c04b854b00023e6c3d688450a7a1f6c094813babda3b1a087c0e503a20164000810d839e39c2072c749217604340e880e4821b04340e88083021e0162088c7b1074234ca087c09107e2103c41d83b7106a519c52f84ab076a3852086c05903a2020c2a181cf1d0504260028766820b3f74a6f8425074213b207ac55d0a9629b2073cb9f2c5a424204dc37b1352301421287670bce137a02cc1d101063ef402c83e309e2362c04d8faf0882027c893855d235a12f413c409b87c63a4c0078e55032e3b3a02cc1d11cf63ef404d90bb1f2601641ef84f11b16157422093f90b060aec089915c813707440418e7b1f5e3ef404d8f932656383401884f1077a00fe22491c906f60f341e7803e8137026c072c4f101a70ee46328037206601b42248f572169026e7d785471cf6048c2558e0d0122007c98c8a6d076e47743db86d90fb24034aac84251fae4d6c03b8b9f06f604fc80b862708fe14440b64059a31e383202ac6f707a900fe2c58583206603bc6ca81bb05fe060c0bf805901ca026c01f80550946157c34f877d0ee219a4171826e817f007c92c40b784aa29b2041c0b702b2020c05b80bf01a600043a48f0681a737641da80011e0e024407340bf9e4202fc00088311e0d02fe72280011e0e42ec3328f19029602fc09180011e0e01b479183f32a3a543441d80052c32144c74e40b781a6020c00080b71f421d2407a40b781a604140848083018637dc08680b71ef504361da81b31586154441e883f10ba1eac0ed804b0052037cb22959b084a56e475d410981a604140418001018602247778f68820b041406940b7a7ca02da082c3e303b63a4c014410388ea11ec54b40f581863e0a073c3b714bd034e0e881cf1d1103461a1833d046503261db94be80eb1b64ae7406d806e0ef487f846d08ca0ff47a2806d088e11ec8898f2f01ce57fa036c3bd07fa3d1402094a9216a0f3c03680e700e903062ae96de817f077c01440b783b600a2041c083016e3ed401481db1e2102de7da8f11147a077473c408381863dca033c0572416001c3a580830e42019a041c08300a6015c0038d8f0e96023c069408380ae001c2a680b680cf09540684053817e015c3a580530106019c29e408380a6) (ReplayFast.packedGroup 6 0x152c7e04045813601146e88103009e03b43328c4b042a04146ec80071bb604246de41059bb2001c6ed83f107c6531442e917f021d040e04d80451ba2013c6ee80011ba6040c1f18551020a376ca0c883d10ba21e4274810f99b62032082c0011ba613cc4068105024a0fcc2c48182809f026c0228dd1009e376c0008dd3020a06d46d4404f813601140278dd0820b52f46ec404f80024db46e940458136011402780eb020a00041f180071e12071c749880c8213173408841058002072471f404f808a026c075809b008a04240008cf719e63c2c1f98e551d2e12c40878f090b9604442a88119009e1eb4082835b06b220f4421883b0aea21e4441918b0bda5c7c15086e5038a203c0fd8614822350943b3883d00161f2cb18410f8002395474b84b107e6154408c8589020904260008f0b07e60004a688e3e808b026c02283ff021e001c77e8111076a042477d84692c52154485c883d107e21743d581d5101a064c74a81572b71064e1ff814f098e4244313853e8213001c77e83b5222a20f442e917f101a20fc3d584ab07e217348e181090012064a088c0450136072471e410f87fe00f4022809b1dfe0fcc088810f08d258a42a88b4b0b1e0d4c41e884310ba1f2c44182311d2a12c408c84e30db2095c09f94150126007212bc58f1dfe11a41f9909103c6405c31292450c2e3bf438f8b490a72156c321423187fe053c26390910a7e078ca13410f9dfe33bc77d82311d2a0514255854307e60ed45a584dd107a20ec8db872710ba1f2c41a85cf021d08c677d8eff07e60ffc01e8b4b107620d4118813f160e11541cf8353034908c601e82312121093e0c082e88463564434981a4819318fc0644111808a026c77f83f3007a38f40888efb2a264c6a088c045013638f400f8eff07e6150c2558091262e044499f4045813601141db8b9f08da52f41ff803d2ad61994440844901224d6c7eb8ca724da58bc93f41e19c9206047224045808a040e1db8b9f044222040484045a97a133c0a5820303c218fc01f874b0abe0edc6328b9f1fba2e6c5fd8f57020601145b741e184060f8c1ff956b0cca0edc0f0811f1fb9080e04883b72cb102c61f085dd23ce1eba04dc0b10136080c9868001046109366d5824383aa36da11ec6d92b7908c66d78231000e075c70142319c0a0504a588e0284530004702420381624c34058809b040652f4114422d8f661f2cb099316845308a40fa822d03ae00f47f0813f000e386c6e58237262e000c9d087cf0f962104118422d807a07d47f0813f000e36d46d38db707e217348db4229807a07d47f0814f000e55ac11482bf054a077c0da8028845315440038db51b6e0fc4207883d10ba45fc15f8daa840702c404d822d040636e4a5e84cf045238740da8e20840752f426782290476133cb798dc90aa2080c70d8dcb028a59d400193a10f9e2104a8e423b828236da116c0b1013608b4ab582be845b08ec9b6822c847705049b682a51b6d08c64348484845b36e40eb8e208427517c6e5420387e6182c002950c813702c404d8213040508ae84a822e84530edc5cf846d18ca52f41ff822b076e31949a5909103da08a2115c15504ca16948c28d15244d047e1f08585023d08a61f091f7230a1802109c3b7173e11b463294bd0c1211241bd856904263d840aa82650b49084e1db8c650c1211241bd856926ea4242105d017073d07861db81e084074c340a082db261a080ca588e70823f48dc124409b8162047c1058229039215441db94bd045a319498696d109560ed4561883d1076217441a80e728ce084c80b809a845308a4115422da97a4c34745422ba61a08aa114d4bd0a1208b2105c11f016200040e4930d1ce5047e05886650462047c0e4823b0aa207d4848813f007a530cab583b7297a2e7c2328ac308920dec0ea91ad00520aa412382051c65047e05881c9046208a40008551048608f498680011c5a39bc2588ac3107a2174b91811f09c639d41058e4e84874c340008e6f2862178a114c3f100024c342e682291c5a05148db4229a61a000464d8228847b044c08c8d751c5908c60038231007a530c0e4823d047707d411d423da97a3a2211dc3b50aa20fc4a56883b106a0edc07342378a860fc43d887b3106a20f425680e68463001c00081c9261a39c2117c3f10a864822029c08d00a600a2116d36d1f9508ae9b68e8e84530afc2f14215876e2e6c7ee83e3238a005469441c78aa22b0c293883c8163071c0588827042908861ff803d08da11a4259421585b6022c1f984cf28ae11748118221096208547b580971fae174c14e813f055a231c8f691ae84433a940ea8ebc842b15441f985cb009e50648db88d5107a04fc0a2885d1fae5c8c7b4855b1edd071e0588665038d082e36c8b2e838f082c6fd808b28a6001c6fc8df106ae0fbc2a885cd220a195cb9f81c728a1082e105808b20460004a2a92a1079e0f241078f6d220a07d43818ac3029e3dbc41e8eb510ba5c8a107d45326b654ecb148353202e061a105cd250116408c00094550002022c1058f69077e195c2e688cd0ecd082e04594531fae508409f85cd03aa46dc79b812f1d7d07ee4599480816302c4332820b1c9a07ec73383f3000239741ff803d1926547441d945f1c5602740d294a106a610d41cf846d24fe2e32105c1c903a637820fdc00716bd))) (q (q (ReplayFast.packedGroup 6 0x3cf20f9c021076207cc96a8575107a1ecc40d937d022607ecb0e81210226559c127809d011a18ec16141fb822658748b441f380424e3a0f5d53b030d072600080211f8e3e6c1f9804f25aa4e3c41e85750f6654ec9be818d048e5b92027c0210762013c9fe883d0f66206c9be81132c3a5b92064c001008a002401083b10cca03240e481a71ce600f41ff81eb2da23a2c98494e3107a15d440d836b2af210940f9801702f20d4c1cf846d08ca1c745c68b1a83e7422c0d28e590bae38da0f5c3b1000239cc1ff803d004258a41a98469012a38dca9d801d286a061c0498e590aea1f24a1c41c9800200841d8835507e6072464d9309271e20f441d883f0aea1eac90e87a72af214ac2e98ea3257e39bc71684032aba2e320e4c3f300420ec41aa956b007a0ffc0e4855127fa20f441d881b06da15d42e98ea3257e38ccabc809d034a52841a98b8d08da0e7a0e4c3ff004258a4a9d8353233e4e3a0ddcea31cdd032600080211d0a39b4741803d07fe4b549c7857501923a1c0c08e81030754ec17e40c99d0a0fcc1d8802127024b5441d83550ba61ffc20a84a9271e15dc2be8575000239b46528ca901923a041299274819318ec2ff8de92a760324050813d22d22f0434d40c9829e0704848920f0bfd02d62ba8b170bfd011600481d7181a3a1400cd01321622b0a004c009003237440228dd7000242ec6e940198012032400380b51dfa006402281c91df1032605a800901d6002405a80451df200640648efd0cca33c40e28efb1dfe152c1da841103020b4c09b878481933bfc2f294631df6093c0644019801202d400c80071571006605a80091c7a03ac0228ef919e2199477f8b4b107a1ecc8a7811300323bf40e28efb03020b4c382855d00f24844a8a4019816a002477f8b4b01d6011477c85e50c7e00640f58efa803351842e8846900f6006205ac009016a060c00381bb2176000478481c9a7ca1aea0ddc009008a06ec3a480b4830702d49918009008a000478281c91e3a000478283b50bca4d1c31f81831e3207ae0c0803e838f093c01f41ad87be06b205ac1c7001207ac0008e3f03ae02d20f5d0bb038f002402280011e0a071c0e4d36d1e35071e004804503ae390a0c1c001297a3c1205ad20b1e1100260228009016a37d462e8009016a060c0008df0830702d40048dad008a37d433281f318aa37ec0e38df9038a37dc1278182838f05046fd4183a01237f205ad30d001202d40c18001000e06a670181d71b5d060e0228009016a060c11482db0282482c70141838002380205ac7490012011485d80b4827708ec6dc40b5816a001c081ce1503ae36ca05ac0b526da385205ac1411c2d0026004808b008a4c3480f85b6801302d400380090002040c33280450276075c7b5413b800e04ec0eb8f7d1f062ec40f78ebc827707d4848803d000204ec00384692baa2b5c9e4919d03ae3df40ab81778e7604462ab918124be40e2081c0b50012000400380450cca040c0c18f9b02ee3e845d881111d8d060e0eb800882ef10142ab84bb2182499a081c1f5076e0104081816381ba02ba081d4bd000e075c85d8ed717623f02004c0b5000e011433281031cc239940008e5d076a058c73185cd001207bc7154009a95a20fc3d5883b0bae55347268005001213420b1c0b5008a040c3328e61000239740fa9091080a324c304850f2c52155c23481572baa05440a7859b044e1cec30d8e2b211239a42aa8c1f172a3074209845b2dce215415a8b6f0fda2f0c0d7829f03d5040e0038665080a040c1ef90bb0002326c738844122f60df42c1917326c6444c0ea8b151c9d044622783df02ed040e0fa8665195600047369091076a0edca5e8041173e3a04935845507e252b441d88352b3e38c48bb80dd88925a8205ac0450cca040c0e38001039202d47b68b4b107a1ecc8a781d71ed60f940b181150e22060c75a40b5800204ec1ff80b5076a075c7c483e5038a3e145d894ad1d7e20f42608bcf0f660bdc91b914f0e16110c0898a7c816b000409d8111038a06a406e80b503f60856b80973321c2079a05ac01f1762045405a8f8683f73aec1278ec081bb18ec2ae80dc83530f941f983ff000204ec00f81a909822f3c17b85db0bba48dc844870b14fa2b1408985412a1906a67ae81a8838b0f941ff81c4822307ec10a81411f06093c088421587e6007c0a08f83012e152c090950c83f70fcc1ff803d2a2658a40ab840d0b1e1c7ca218842839300047bf8f6707e600f4447883d0f66453c089882d0282048404e90c71efa3cc47bd824f1f021c1c6f483450511071e7308c931cce0b6c0a08e5d1cca0ed40e38e630a9610440c090091cd1071e1f283ff1926071625d870105ee176c2ab8469211219243a74183888a568a0bfc71f02af155ca2d411181823e2a081c0450cca040c0888157241600041ef844106fa160c0bf8fa70002069c22083df24ce3e8c5d881df1d922b2c7a1417f800205046bc8b4b107a1ecc8a78121022a025c1438ec682af044490580011ce205047394111822200040eb94b11f35044673682db1d09040e02290bb0205043e13586c082130fccb324105897611bc296834b0e16140a00ccb9f0742338c00c410381da52f4ab5810326da559400f8fc1009e2ec476b950d057e5b92081d36d1d0503b60eb81411d09026e352817e809f) (ReplayFast.packedGroup 6 0xfa4003800100421994201870102de059c1f98d0f1e1605de01e8469028f46041cf8353028d05bea5c8403000e00047508e9708d200f41cf8353271e15d418790bc82cf20ac406812507d2100c38080070cca059c6878551230250ac0744167905620342a8971527f9051e85e942b061d03ce7518ea081a7006400483b101a603cc7218e45018652b4003883b1d463922079c01901a6002401083b101e63c64a56883d0f66206c9be81130242587440640f387620d940a3800701e64c6a0a3c3b1004e4c6a069c019012200240a38e430aa2059c0698e4682cf006400380011c7e05661fd96572c51051e27a8147000e030a0a3cf1d00023c1401e96b525aa145c74d40f387e20562013c3f307e23c8a00cc01918ba009a046c4bb0b46100c079407f8c761c14b98855d0c0655bc50985030ad601fa013c019001200841d88665004e001c1f290f500020234439814708ae4ff441e884310761ecc40d8883106e20d41b5836d084a15d40b3937d1792044c09096bd23f23a9a0b3c00108ae001c4398e6f1ce639d439096431c5a079c72783310ec616b45674147800e21cc000863b02ce39bc64d80a30aea555a046d0f5000e00841d883ff02de0664046856102ba0fc4a8d8425028e033476f415d87ca001c1d893fd107a55a43d9871126fa2f24090835d1d6102361d8808d049e021c1748d050051023601083b102ba1ecc40d937d06d60db40898121084a15d4b5e808c82df43d400384cf00420ec41aa96d10332187c9fe81ff270220f441d867b106a05dc7458cbd0aee05bc02e81ef1c6d017602e959e82ef001cb68861f27fa0ec4010938103fe109400396d1019a06e40c081771c7106e633d8cad196238cc2bb84b701e10666ab5900882ef12d407841678e0a0ec40b385411e524ff2079c55700c60c0c86092368177001c01ad56b0389009e00480210762009c000803501763e8473894ad107a1ecc40d937d02260484b0e8096817700040eb960f1cdd00d633280090032009c1d880f3006a05dca56883d0f664df40908097004202ea0bbc0190012199401083b1028e07bc76e414797921ed440e81d32d6200a201ac3b100423a24a56883d10360dac21280352d6238d42eb809681e7583c0eb80d30c3e03040ea802881e30d5479f92d4807303cc9a34027803200240008027007239c400080210762547c7638bc90f6a2074b5882a4807300040eb80d303aa155472780c11ce9009e01c86652a7600640138445028e0a92013c0390cca54ecab58403003200240788e8f03ea5aacaea82392c52166c01340f1aa3e38d465c8cb5007a100c01083b106aa18241f984452c520d4c0a3938f0aee15f400e809714ee4e0425b80931bc900e60a081d70cca54ecab58403003258a407881f52d5657542cd803881e30d4c0ea94351cb100e611c802782ae11a40bb4025a042350200cc027001200841d883550002006401c8007220a4504a618d731aee04fc7cd802501e23e841f885430956445441e883b107e206c2578803106a1eac1b585d50a3e4f7c21484271066031c42b845e81e344140009141000e022c1d88365029e3b1c9f78097055a066201cc019004e022c00483b10cca00e407881c9204600040dc8fa6839300e41ff808b1a4a04a406b41b980020b747d040f18072022c1d8835501e234948118fc1295a174c41d965502523b5a078d0231f8d00e6000808b076203c401c94572972408c04b8fa721ae476c76340f18116000401c90231f3500e6201808b041d006601380090cca03c400c81b92282441400083b106aa3e6401c85cd029a3b14afa94ac837344140008153003200e6a6180390026022c0fa91052cee349411a96e70c720614524821c81e3009c04593ef0012009c078808b07624a8469283c9181a04a400080d71f463b242eb8f4281af00f47eb822109660e7c1a980d681e3002400c84030002009c04580090cca59dc0dc80f1041e3e72078c02107620fcc9a381ff107e15d43d5953901e106e60458665000259dc37f802107620fcc9a381ff107e15d43d5957901e3487496f40e986aa4ff441e804f90ba12c4a6392be808b06e456a40278cca0024022802709ea001c0eb80e9009e0fc47e040e983ae001c1d880011f3607d48489677080a053c0a89629210a16849be919d0f6620f42348acd1f9218e42ad91cd204e1acc1eb40278012011433281f5000e00841d88355000203a407881c92122154409f80d3196a32e474483f129c644542be8577107a20ec41f881b106a1eac1b5822f02de109c419885708be009c07093de81a700841d880d28393000400383b11cde0fc42559115107a1f5c73840f1800e008474196331d0103a6000840503ea0d9400383eb00420ec400a81c903e632ec73895d5212258a42a8813f029e16842cd8e35047212c408c8861084a11a4078918101d219a47488245040a2f1a0f9c01903930004202800700420ec47418e6d2c5258fc809857b0b1e0f0c410951910f61e742a085550bda170474386d90d4e43220c1d73f1cdd03262558564808b0114004866501920ec459d800100420ec40e481f31f3a07ec2ba81831f8652b441e81d30f66206c7aa8227a6fa044cb0e418387fe00f40c141fb876248e40518113022a3f0c8638ed883e7000401083b103e64b5441e87b310364df408981212c3a)) (q (ReplayFast.packedGroup 6 0x3d52069c05d0032034c01090bd07d20ec40038f33039a3ac42a880f3022600f4003830f01d205ec0bc83f1255e00a2079c5752a31034e0248019014b001c0e68e5881470ffc02480070aea405c60d96291d150176051801907e601741d893471086220c41d83ff06aa3ccc0e68eab0ba65654b2a858f2c5200a2051c05d003201240d1405d80320ec49a3883b039a01747518028810f00f41ff8ca726b64e6c88e8ad480ff20ac742405d87624d1c421888307e600f41ff846918ae0e7a024c1cf003100be41e95690e220122012c035007200640048665004a021c03f802f1b6a152c1f88c43007a017425a80a51b4d00be03f83af004600bc41e87b31036089a03fc0a31b6a001c6dc83e5049e01fc6dd40a38e220ebc046c0072ad220f4a5693471c39021e012803500720064004808d014636cc6da8551010d028e0048019007200d4012808d020600240128019022e4e4a046c08d1b660ebc6da80071b720d54051408d875e008c003808d272642bc06940a3ab6e034a046ce131c2e093c7098e191e9a5332012c03900320024332808d004a11a456b81570e76174419286a1007a46749e48110804b00942ab8469007a4b4c09d951303ae38846e58517268d023601a80390032002433283af06ca02341f580a3230211a456b83fb2ad600f4aea81f5002a497c9e482390cd20d0411f86b12a760a62051c1030276008c0eb811b1c410236a188007014636cc6e38e17022a0232051c00708d20fec01e839f06a6001c0518db91b4e154407940a3ade648e42ba908a811b082491c8f4d1c3100d6051808d2b6600d2046c0010032041400381a9020a001c01a8039003200240468007007a07d43768243000e04849be81178f6620f41d7802f83ae00ba082c001003204146d781d31bc5041601c801902ba37b408280a3022e00d20aec0190072028c01a811703a604ea0a3d4231c39045e1f29622820b050404b40358072028c62e8019028e00d2046cb551b5500d600c8009006a02346df8dab19ba00a2046c1051b72373470e808d02b904161aa83f30ba6192c0828da7022e5d12082c54b07e6008c046950c806b00040518039003219940828de31bda050401a8096820b0004051803900320024332816721ea04120b3c035027602349be87b3107a075c96a8e208147059c05188270071059e00c800902ce36cc01196af26fa1ed440e816f000e4f3c70a416f9b66385cb57817082cf028c01c80190012059c00081f502de36ac6f19393007a08dc376802882df07d400380010aa2074c6d7803d0dda36d4043c3f1010d059e00c800906ca059c6d58ded00460fcc362933e82cf028c01c80190012059c0b787952da205de5088db482df006400493930f6620f41d780d282cf04940008403098e053c0e090150a7e059c2348dae82cf100c0a784c70a7e059c234822882cf008c42483f304124cfc0b3855b2d35059e201814f098e19ca082c2290282380a051c039003204140518de70116408c0ea8e148147041400c803900120004051808b0d32408c0b3914103aa380a0b3c16703aa372a0b3c16703aa38820b3c4b10aa200041aa83f30c16380c1098fd70fa6216c09f8b2902d905761c3937c820b002400c8105028f001c12681d7054904160828de703a636ca082c3af020a369c6e6802302370fcc99f41058aa203ccab98db881e70d541f9930f0815034e2a891152b76102a051c42b1bce045c6e3408d823613f2043c4ab00bb0ebca678db6807300e4991805c8073002406180191bae00241b280871bb215cc00c800700723772043c0190002374c23483fb00ba0fa438080071896199401e814680bb0174061800880bb006402e8dd7001236a401180071bba021c6ec96751b7a13041f280011ba602441ff803d049e0b4cb2b8705073e46840998250810f001c00c805d1bae00046e98c4b01e5017600c80091b52008c98b87b5103a01746ee8007279e376a02ec0190012539c6d4403985ba002200cc0190012030c01c80090032001c046836505a6190c02b403980720064003808d004e01740048021076204dc9c084250f0500e600c808d0002017400483b1007238fc78394ad107a1ecc9be956902421c4440640398032001c046802700ba002401083b1012200e404384252701021e2ae870526b600f41ff83e5000e2b140514039a6b6078c1ff8007004e00841d882d3007239242b0815c8073001c013934700724e0441e81e1084a1ecc5e480871d3a079c40640a3a56212ca046c05d0146168c2ee85db003212ec1f28007000219940698cf90aae023484492fe8147001c000805d0032028c78580071a1e03ce33281c4804b001c25d83e502ae1744b7c84450049028e00c809100ba00241d880a281a7017400386650069028e00380010cca547c0518e3f1d2e2fd408a820905a5028e25d83e508060bdc2ed956b1fae00f4b2b9321020a0e7a02ec0190012030c0698019001200841d88355000e03cc78e83f302ce052c78c93fd014620f441d881b06d63c640038f1d19fe01747998e9a80bb19ec41a83f32caa094c2b1805c82cf006407980d307d2000478283fb0e02001c681866502ed03ce004801901a6059c0a5882b101a3ccc003802727fa20f441d812502de03cc74e416f8f96001c0138355257e174c14e95351e45059e06980190012) (ReplayFast.packedGroup 6 0x20f431f885d0f9600fc3a5855f0286021caac9257049e1094a908ee0810f073c790405da6da00e4004805d10623a3a02ec029009600e400488310c7e071c7444053a4060022025ce51001100e60e885e500120ee401b809b1ca220c4632858f0052009c31f814b081e00fc0f080391e4606d478e4039801239440a5840f107a179401f874b0abe210c4418879008e172c0c081df0c26056c78c880d03c612c4b8f90911d3a15d41c64029a572002200cc5511d090036127863f007d002600c800903a200640048001001a00a47b5832d003200240008029001a0432014c029001a006400494b1000207344158f2c805352c4006801900120004944400d8052003400c80091bf20cb401c400da6da00e40148019001200349f28052801b006401480470072012c6fb8009000e37ec1f98df5217a044ca12843f0d72093c0f485d3107a210c33b87670f961f94441800d0016073440381cb24f61ca46cf4053839a3782025c019009602ec6fa404b803200240038dfb07e60ffc04387ac807300a400c80090072073c6db4039800e00640048039003200240e78dac806b1ccc050402980521d2401a40498e6e2a5431583db0722473201ac029217600a400c8009009207f4048935b009600d405b874b0ab20162025c03d07fe07f4653911d0c7e1472024d36d005100e60fe8202806b52f4014c053003200240fe802902d200d4012805921a2210c41f87ef0f560cdc1da81b30096081c06f81e3039a424404b93232b36091c09f8f7d040a3af201ac029007a0ffcab580530032002402380351f12575401c883d108620fc42e879d0f5658a4a8981b30b1e168402585c301be11a42ba819328c6557475e8f7d04de04642588551048213842128ad0807300640048029006a3e2401e81fd2a260e6c85c8048806b00641ff800907e6021c5a5402980a600640048047000e42f401480351f0a00e47bf882b02523cdc0cb8ebe80734f940988038806b006400390bd007a0ffcab580092c52544c0d9858f06a607147bf90b910861e742e18575061d00a602380530032002485e811307d200f41ff956b07e601745a58843110656542c78c6500c20e7c03b843508ca120c014808d0696161c3858034811b0fcc4218883100e1c7c3f781e91ef606cc0c081cd040e3e0479883270e0e1e4a014c03d07fe0fcc42188832b2a163c1cf8455100e07a441d8835107a1f9442e85d30aa20734014939d09720a040c087292b3e003433b8d9f039500a6415802880bb006402e800880a70064004805303fa2ae2029c0190012001c07b8053076a006400481e907e600f41ff81cf1cc606cc9a3884303021fbc4418e69040e56544038327039a163c38f8e4d18ca0e7c383847d21a9014e00383ff003200240fe96290122595a024d5df0d5900e679b85ab1d7d00d6a8a8502804b07f40b48f830a92016200cc049169e00e401a94570002006401280490351013e2229106803301245a780188093001c024804f04520234029951700a602349f280490002013c6e18daf02c22f22046c05310560124000804f1b5e008c00395631c02395c99f4053806a013c0008049039a378a027c04f1056014c00380491bda073401a405380a64c8c0274053809e20ac024808d01f2014a051cc5718c902360468049009e3ccc1d7855107e60d546e495be811b01740294087807a11a407d839e80bb4e941fd803d08d20e7c2c783a107e60ae2029c04f105600d2027c049000e00940fe8091009e36e402980a31bda1c4402e808700920232051c0070092013c6dc81d9004901760038049009e014c63b80470389014e0038049009e36e401281fd0122385c9c981230aa21edc3d987d9107a014c1c2816d02d63894199814706fe143c234855b14d2031c3e0846080a700940fe8091027e3f5a027c02503fa0244024800707e6014c1f2804f014620ec02e88351b561c440528db50a960ffc01e8fd72cae0e7c09f845501b2147c25984a901a704cc8d040a5804a014c051884311060fcc0bf880681470124027934728460e849d28db480bb0734012404f80a600940fe8091000e013c388805d010f0e84b2c4053804a07f4048800702b2014a03fc087007a082c9ad40538092014c1f981771b6501767949346809f013c0124053839e0092027c1fd04a101260249323009d012602980190092013c1f2800100420ec400383551ce60fcc9a39381107610940e68e4f0e22079c71685d32a9a3504737404f80a6006402e882b0002001c02781cd1e85013e1f4800107620fcc9a381ff107a15d485e81130146013c799807e8147073479e404f86aa1544027407f839a3a9a02ec0530092006400083b1000e0d547398e6d07e64d1c41e883b039a393c0dd94310d1a38b2029c07f1056028c03f803d07fe014c02e8049003207f41d880071d1602449ad94ad107a206ca0992b1084a079c25940a3aad6017402380a280ff0174991807e8147001c0e2407f80320124052805387e607fc2ba805d076200849c084251e2e00f41ff83b100324d1c4218883107a00841f99381084a01740fe800706aa07342e995951006163c254839f086611a4321805280bb0124003805d01a601fc02e882b01a600640fe800701224d6c051808681a70174415801907e607fc2ba81fd000e0244043405d8032001c02e80d3039a)))) (q (q (ReplayFast.packedGroup 6 0x4cb202ad68500a9035e1ff80d680cf143c033418387ee1efa008c259002106061f0824882ff100c11c417da53e07020bbc26b0b4a4eba000c0010e2505c6000953682df0004492416d800214520b4c00114e9059e00094ea82c30004897415d80023eea0adc00118c105660008d8a801f0004007414b800232720a3c0011cf9050e0008ca08277000473d4131800236c2094c0011c5d046e0008e7e822f00046c7411180023832086c0011f2504260008fb4820b00047de410380023c4a07fc0011ded03f60008f1481f7000478740f9800233f207bc0011ced03ce0008fae81e300047d940eb80023eb2074c0011cf1039e0008fb881a7000470540c7800237ca062c0011ee902ee0008f64815b00047b840a580023dca051c0011ef102860008f76813700047db40998002383a04bc0011f6102360008fbe810f0004788408380023ada03cc0011d9d01b60008ed080c70004766405d80023b2a02dc0011da501660008dc480a70004761404b80023a62023c0011f2100de0008dfe80670004735402f80023e3a016c0011e0500a60008d68804f00047cb40238002382200dc0011c2100660008dd4801b000472f400980023902001cca30003006c00480191ca2000c01183af0052073c000800d000e002478e8f0b267e4ae40134029803600340038019001239440018023006200a41ff92b90776511c00e8093039e003400380091e463d2ca5d8ea08053006c00680070032002472880030002069c1d78f0b0052205c0ec93f71a0a3d0a014c00d07ca011c003840300c612ec5fa8528800700247288019003600340038003039e3bfa00cc01b001a001c0048029075e00bc0198001005a349c00c8e850822073472c82472d9638dc102814525723a2a019c0091ca200340038c411c9100be004803100520ebc00d800d008e001c1f28001034e00b41ff8f3525720eecb688e8b173e3194a23840d0a961154232883b106a567c00e8e3709820bdc312923721221c2c07f91a0805b003400380091a4e39ca014c01b001a001c00180091cce000479a8f6c803700a40e780091ca200c4014800d000e00b4011802f07760ffc632944725aa4e3c41e85750f660b149be91850066069400d402f805a0ebc01480091ca201a40068b3b00024b540178f04805b0024728803107e60034003800300023bd495c83bb07fe3bec5cf94470a96508c22a883b106a567c0d28e94805300b40048d27005100b60048037005a00a41f983af00964ae41dd92c718ca03ec204404b80520ebc004803703fa00b41aa83f3001a001c0be8551081220f400085d3257e060c0e18e2c806f00a40048d27005a00a41aa83f3001a001c0048e511c860ebc2a88409107a20ec2e98ea3257e00da016c0290012349c016802907e6002496a88431106012c1dd80a2809700b40008009039a4334727402d805a1904004402d80123944018800d07ca00a41f98007075e00b441d8835000238fc95c83bb07fe39140f08b9f288e152c1698455003a1c142ae959f01e2389c2548ac5015a01e2016c0091ca2321400683e5008e5554a5685551c8a0b5c1694029805a000c025800900a600041f98e5d00520eec42180c518c9014e0048e510096003400380031df238f40cf8f351df601b477a87772229012e0168053000200341f283f30006002472e92b90776398c5cf8c650a9611542c7959510fe21acacf804b1c561c4426080d280a7133c00180091ca21e3479a80ea8097000c0e68e4c806f389c0e18e44805b003462080088053000400180092a3a508c7b392b91ef5003600482630019009609596a8801b003402380030012356c0b480291cca00dc0fe80011ed64ae47c18059004a508c3a588450fb659ec75e80ef009e566c2af802c806f000c0068507001100a6001800d0012000479a8f6a801b075c004826303a2003400480030002012c79a8ef4801b00240018e3d037e0004b318e5c800b04e4b5440038006073c0024003801200c40258005000200a400680470006001c6868f091e420ee487f918f283e115478d8037028a3a7c1438d30800b00a400680090096011c0018007000a133c00080530062101402e83b921fe026c457883108aa3a2401b9423027e210c84895d30fde078c30e803f0e960cdc2af820707ba06ac02d405d8006001c004800d00024b6c73840539e1220c4723402980124ae400180070096014c000802880a7003400480470006001c00092b9006256bc7388d7901121afa002c00d0012000c003800100a600340024053a31e20c4741403784565092006c1d703a20024001804b008e00348c78831006e0ee404d90ff1c86154495c846d1c8a0fc4a12883b106a039c0fc8098801b075c0064039827206b2006c00925b607440258190800b00240018007231e3e6a001c009231e000c002800d0002002401c8c411cd900e60048e51039e3c12006c001000600147cd80091ca2074478240058002002496d8009001a000c728800501063c2a006c001000a000c0048e511e163e9c0ee92db1ce5001600080030012003472883f30aa2103c41e883b0ec200140e780fd25063a5c0e18f068053075c0e78f08801b000c00682e50011003600492db0012394471f81d11ce1000e0298003009600a401c8fc7001a3f02001d36d0aa201740258029007204243b087ad0006) (q (ReplayFast.packedGroup 6 0x15d40e7955d005a55e4022921d04de46745b240a5814a08aa026c403097611047ad804d0d124fe2062d56b0afe405c0bb85a50cb64244132818102a902ee500929f109102b60a9956c8113177c2d34017802e05e494040878db6051a041c547008d01662a381c6809700a416d81168033133c728801b011a039c06480268003000409b90bc8003081400c804300b21994978800b06aa3ccc00383e902c22f1407d80f901fa012c00084b10ba6020c04384030e024604a15817b0aca19a4016824b2c520d4c0c5408387f25d0a018d18107f61c04a15923504960632011c02300623104131808280eb2194aac40318046022405680230032003cb658023018a0b9406882270246031c0058019001e0d7c044842500623ce46c8937d074215d43db900d2ab202ec1ff92b90a1a2e7c0f7817108da11d408e84e5047601d412a40bb80460b9406280d1044e048c0638019001e008c172800b0176089c0918089084a36442ba82c50b52018479c8f951ca207dc1d0937d06be00c421c844b1b2a19a437d95150bfe0594069919d0e665c2a069c7b7201a55643dd81710e36011a063c00b0112109406340d180460064866800e818f55acae48f38818b008c00c800f2d96008c00c800f018a433411340c5825202ec0a38023011210940cc84b1018a0eec95c8b9f01d211541fc84b9028a151c95640c5825212c401180c500160d5472880090176051c01983f71001031605080228177008c0448007015b098c224800a814b073c0ff402381a6008c00c800f00362bbc0ad800703920ffc04fc20f032e2c542c3834a8033027c00d81cd0032317404f81c4805355ac01440a38e021632050c4490111027e04484491ca2002c69381d3039a0022041d2db001500de090812501ed002e005800d006e3a4c005800d010603fc1f4823e8107002c0069457006f002c006800f006e03fc95083e90189002e06880c700164c6404f80ac8017074c00780a3001610943db900d010602ec222803d07fe02b4aac95990149020e05180a105b6020a068ce510105028e05180d128ae04d2068c0d103ae003209ac0d103a203fa051c09901a1027e222800b8016003404f80ff0146515c0079023018b0754062409f8016003404f8135006d028e045800b0019027e005800d03a242f4062400b8016020e0e780fe8017002c0418115013d002e0518175018a002c0918121015a079c007417580d20502051c0a103ae034204fc00b03ae0312005c16702ea073c07f800701420b6c05d85d30112031c00f806b0f62027c0518de90c76060c052800b2a42020a0c1c3ff18da58a4a9d90172d3d027e063801f00d61ec441a80ad000e028416d80bb07fe027cac49628813f001c05080a500ae0fe49a5813f03f102260448231013e001c131800d1ca203fc0ee80c481df015c073409f84623944077809f01fe098c0c1817583ce05d20c1c09f1ca202240b38008813f073c077808904622bdc006800304c60f940c18433013e0f6c25e942b039a5afc0074183811203bc118800d04c6394457b811b02ca43d402b40ef8086089c7288089046203bc07f800901fa060c02582430362021a121c5d31ca24ae457a802c830739440778089001254840b340ef839a003ca908243011207340078043044e073c0948199096203bc07492b9006637ac0c140ef811208c400685d307f206ec3e8824701de4c7493d42438112073c0a340898462394469380ff0112408c11fc1d1018908eeaff82c52a920632115c22b001108e62a380e8846f151c08442319ca24b6c8ff82310206075c0044231a3fe073c115c1d1027504c603682db00a504460a0809a8037006c069c22b0222031c06181d70262515c04cc1d5001d006e00d80d30806001c01181c908d200f41cf8353178a0714a94800e804700640118059905600de0e6800e804700640e78130803708ac011800701320fe425580c706aa174c1e387cf003604c4415800f2c723ccc02c401b8036073c00c401b818e001c04c81d3001e3a8c40c8037003618ec6f485750d2208be1d0865718ca405c7ab969e806f031c1aa800701320fe425585d3100621f41e3886b0a1e015c0fc813f159e4d2c2ca8036845708ac1178111000e4db40e4422f84564c340eb8130845752c408881d10031060e43e81828453077c007408f868a18e4381917d0d5e023a113c22701f6394401142278046089c0fe80c301e602b40ee92db01ed089e0e78c4101ed082610482f6843b20640df421387b6176c2ee85f12cfd05ee030817b0b021e9c2cf8329030d083e33186510b025c6a105d29f26e508263a78535098a1b3417b420789624a3cb9142059056003a101c3fb0ce507fe0eb810283f70eccb0e417587ca04e40ba87111eb107e6255908083e71c4402f41ef80b24ae403141e9886e494a0f1c465097a5a5a0f0c15d05b604320ecc13b0282051a0e5c14705b600ca0e4ce5101320b6c01b41c781360b6c02341c583a604c2005cf4b00165952068c007018901560688054838752dc07b41bfa02604ea0ddc355236906e602086390aba409ca3483d4836b1b8437380f083671b7c2f641ad89820bda0d4c3d905ed033626082f7264203320d3c11500b9068e8bf800e833f0f3c2f085df23ca0df20ccc119024604a20cbd6bf26423c5a0c9d6a7262d064626484cb2856) (ReplayFast.packedGroup 6 0xffc0a38025001e007408d83310032000c0fe8665029e03a42a6805727ce02ec3908be5006e157a02cc8270056009400781d5027501069a5807d00ad00de1f280cc805700940b34019804a0bd401583e1251607f4332801d004a209c01580070096010401b800f004604dc00c81cb038e1b8c25580be80830f84201814f098e07a40e082f7253e02a48aa80b0806f150412a8849029e05f2015c025104e0074015854101520952015c827004a003c00e80370056077c08d402b803a00940078827005600dc0da871903fa19941988041000607640fa80590abe52f40f486ed0076029c22491ad012a11f41bd405997c6086c6144041804a08a201bc025104e059c09d402b804a007438c800f104e00dc0118041005604ec08280f3016a0cc437184a91432294c793921f050a037c04e92a2808300742a0825508060212015c01d013a07f4332802b0abe100c0a784c725ba02b486280dd070500ae00e8025001e06d47af4025804a022c097806e804b010402c80070276019c005857b0b9a007408d8023037e208443d81b301ee04cc26081fd0cca07d42028003005628c4b73802480cf010400182be80b3515c033814f027e01640258041003a07f4332811b028e0764074854d0e420fe42e9808100160d5410a8089958e03da040c14701d20fe408d811f2e6603dc1db81f918ca21b42c7972a80cf01640258041003a07f4332934b1fae022c08d81d900fa03a402b811f00cd01f69a5909107fe007426396290102405c2ff40598082007472881cb1e66022c9918d1f0c7a0efc32b8d01011a00740e3854d0abe2fea020d65d28620104003899500b1013e24490e08083010403e804b03fa1994027407d80ca02bc02580410266022400e93e7098207f43328e5107ca5ccc38881e70616468422084890916110c0058b9f246e395c04681ad00fa02ca057c04109825ae2044c01d0806053c2ab820b21bd0106a1880408103100cb148203032a4242020c069003a157c12a80af00821b6404080f1012e03ac044872100ce1c342fa8a730402308c10c8c2f0b762dca040c0232632048c3db900d29b2139a020c0690096008c00f81fd0cca020407580412632039c3da800b103a04ac0fd408181aa02bc00e806904aa157c06880f10112019c9a580bb010253d2068c0d10045035601181c7026e0346a6c8074815f00749fa904520f256f2046c01d015e023201acc3b019e13dc01a40bb8422086c9ad40b5803e049c5dd8051020902be16d8026811303b4079407b880a1cc42f0862e80830444084401d803a010438486f5036d01960eb81e08083079400e402b84b6099c0a49098803b00ac31d8639003a209c0ec804100b3075c04480f2808318ec31c814f00824d2c0f0402b826a008c00e800b00420d540898065104e07f4332805901ee04ec07480070766051c16d8033013a4a0c40c836b084a00ac93f94a1015d016600e800b022601940fe8665004601640798007076604dc015909102920534b73821f2d3e409c00781790242467c91c40599ca2008c00e800b00420194044800700f6071c32b80590956048c05a923880f70074032808903fa19940898023001600ac8488149029a5b9c10f969f204e003c0bc812101aa061a015c1fd0cca064400381f103da02ec2d290170cba37a415780d12dce409c112921700f600aa068c1492b4902ee0f681f1007a0ffc03b839f08da02ea044c00b03fa199401181090766034498c81231e72027408687b1084a5284751927f02ba07d40574065803a209c02085e503fa19940118113001601940a4814d2dce075c07b80e9037e207c012900d0345019600581d706aa179401180f703b203a40df81f509562064848818f006501062f28c810249007600e813d03ea07f433280650082058a032c11d027a0074224837b06ee160c1e791930b4e15c401d81a4803b047409e83b700ca07d4202811303fa199400e8089068e06f410f4089a2ee426200ec1f5080a07f43328259007601140bc9099003a0dcc2c5810722e10196132889f0112019209ec135023a209c089813d1ec20764011801f038e04dc0f084ab0a8e048c5dd82bf001d047e1f083ff076e15e42328475023e0dd209ec11d02261d0a09bc09705b600ba08ec11d026b100c0a7855b1a21047631d8639104e0474092c1d703b1047609d80f302ba04241fc802303c208dc98c857926961ec422a813f2df9031e04580730792088c063411380520b6c27f811682170a4c14a84a0817709bc81386b323f902160a7808503ea02ea055d21301562c6a03ac01f00e903e6983909e81cf0f842c491ff23ce1812069c193294503461d9801f262e048c79540c982a2527a063d6e7044902a60a78849202a070201ac31b2015006e01480c7257211a420180010062006c048807e8063044c863819880374e94201803d08d20e7c1a984cf00024ae400d94bd0016008432d83a1019254ec01a811b0aa600c49a5814f025212c44308425230254a400e8187030a181c15680a9021650ac2fa85ef2abe1b5a018c001080600f4234839f06a6133c04a95290062061c007813d0bf6456201ad53b0c7646040188187079a00d4a1540c9a97a002c9d283a1247215d4201803d08d20e7c1a9865b03d5031e01484031602008c00080330246007c98c87b50f5652c400593bd2472))) (q (q (ReplayFast.packedGroup 6 0x1edc8069301084a07f433281f500263f84ad78151002d00460fe866503ea100c089801107b600743158025002615c47f095af08d24e940a885350912005a012c0110bbe178408981fd0cca001c00180190046009400581d7076601e408a92390aea4604334824b0315009600885e1022607f433283cf230246b48f8401d8022178408981fd0cca007401291812359009600885e1022607f433285df003a47941e7837c803b0044311873f022607f433280070806000c00c8e51001658a400a83bf0cae01e408a92392aba15d4b738172802307d40038403000601a48c98011004a00c42ba90490ad24244a5e93a521de0074297800b20560e841f593d5247100c60fa811303fa199405c80252af205fa012c40300221cec8c981f5152a044c0fe8665034206742ce91810cd2009482886830311009608981fd0cca464c2ce840300221cec0fa8259017242648c086690a6614bc012844b0939009608981fd0cca464c20180111ca207d412c85a10172426400e85330a5e14c40ce81a10076000c0348019077e0dcc1b8936309420b9c34d8031034d007620182f70a62004200ac1d7000500460fa862e8007007400a801102760264001801d002a004409d81d90b9a18e408d8405003204a407b972310c621ec0d980058aea091caa24003803a005400881d9080a000c0fe8665000a00e40054005803a0054008813b0b9a008c1b281bf0af6208443d85ed0db2091c09c8005042e0bea008c08b27de022c80d800b00e60f24008901f03fa199400c800f004a012404c8079053a013c0f0803d26b6011411092df041a0e7c1208b92809f003c00c8e51004618e488291410e3204141d983bf055a1b8c5df40498116407c00781d501e500960ea8158802b007400a8049004a0112024c049004a044c04581fd0cca008c80d8235001621cc0f08035280e0d54afd4049804a044c0fe8665008a08d40e34045811600648a080d6804b022c01293ef001d0096012808b0806004408981fd0cca02b496e826f0032008c15b901f20365b9c063824102da002cabc95d9068e44ac93f85750ada1094957815f03c200d409b881f036a02f201ac019026100aea5e800a804b044c0fe8665046900560128033002a03a400c81290046007409d85cd00560034756821c805707f4332801d0276009400a81cb080a00cc001802b00720262015c01d0276173407483f5003204a425a835701ee070c08c82392b56081c42d9743001e046c271829b068a08f200ac1fd0cca000c01281cb0056007409d8035002a165c2ef90890132155c25d81390a0900d600e813b03fa19940018025039600ac2ab83cf232602e404c9181088a017c09c86fd0b3a497c33c402b804a072c0fa801d0276000c0fe8665006a00ac08d4035804a072c01a800b003a04ec07b81f5003204a400181fd0cca5c8c431887b0b9a07540d9800f0aea54e4022817f033e02e201ac0f7003a04ec00c8129004600d408d972310be20740df4035803a04ec0fa800303fa1994015c08f0131009600e813b003204a401181d903ea0094a5e93a5001a06fc40f900d005603dc08c84b1228e046c2ad8048805700740ec8023004a52f400681bf10421e740fe866503ea4244001846915ae46741ff96290b1e04ec2bd803d27924e941d0855702ae1cec84485c102161a9c250828f043d009600e81d903ea424409f80190252000c0fe8665004603a4012802b009e01541d083b7001a06fc40c8ff1006a0304b1c800e806b006409480e9096a0074011800d037e207c3ec802101ee046411c886102d6109406f803480ab07d403d9091173e507c11980d908ca0cfc1928055037243e2027c02b003200740ec81f52122009409f83ff03fa19942ae804f01ca00d41db928b01ea08ca01ac0f7003a00640948023001a06fc58d881901264372015c019003a07640fa9091004a0ffc09d81fd0cca008c08d802b0abe52d42c7859b006a0edc006887703560754020c005001d00d602783ff00062e7c11981e308fe0c9418b8035019641c41d9800c805703a408d854d003a076400c81f521220094087800303fa19940158a972cf2497c19280cf207e0402015c01d0276076408d80e90a9a07d45ca814107fe050c0a5802303fa038c07080410c5e18ac61583cf0b1e1c94945802b0fd5010601180e101c6007409d81d9023603a42a681f5172a00648488025028200f41ff80030286052c0fe8665208a01c43bd8bc3079e0e241839193076e1fac2c7802b801a06bc43b402584b6493200ec1fd0002000c00381470cca072c16d83ff003a046c015802507ca165c0518648804b001c012402b800200ac074801d023601040078de90aea1c1c0fe800101ee18ec0018007028e1994728802301ce08bc00680211d463d8a020c001000e051c2e9802b01ee03a41fc801d023618ec00c8129000658e43e8874303760032015c1fd0002007408d80030cca402200ec0070002072c00c8129028e1d2c00e813f005603a49f3854d07f21c84b21886910da1f2c4419639159e174c007858f000e051c1fc807703e6277c044402b8e96001c00081cb07fe051c16d8469003603dc1f284bb0aae082200ec0070002072c0a382db2696007400385d1004b006c07b401da6da015a00cc01d104e0064015811b00b2001c0e580410056209c02c80070396) (ReplayFast.packedGroup 5 0x9e001816e804b000c061401d80064e6a00dc003012100660018102802f000c07f4015800603f2009c00301f50046001863e8013000c01640058012000e001801900260014036800703ae01e2002c01303fa19940088007022e005404d8403000a52f41f0870103fa19948ff87a700c2479200ac0150036003a00ac4b5028a00440018115004652c40124011800604540118017002200540848145096a006c007801d004b002c1d9800300462e0cb629238803b005400b80110212006c0078247028a05642028003022a008c0fe8665003e112401c80f300d608dc11687b10faa3fc4217401b8006008c1c3819a802f004c00a815c8027000c03480190c120504009801b003a005c03c401d876e319400c857908ca52f41ff804b03fa19941f080b1244e031483881a92a29005e0018013003652f403481410046007c00b810880371824025800300d2050401181fd0cca007c00c80050036042400b80788037000c304804b03fa199400280190026002c012801b00c604541ff81d3001e000c123801d247215d46f4954501dd009600183ff0096008c00f806900324c645e4806b00ba027c0b4401b8016182402581fd0cca001400987b90f62220c01283f900060d541ff81fd0cca00642e981b10ffe017425483e505ee176c2ee90890866016c02b87210426036c30840138c12012c001802303fa199400f80350026001400b81c6802718240098137000601a40a0920b03c1004e0018609006a01a40a081e105b6008c00f85d30026006c0e340258006008c00f80178ba6004e08a80f8800b00442018003000a58a41a9953b286a059a002c00300160044011801f00d2006401a8115006201943da87ab103a00141d396710e5e46fc91c81ab01be109487a8575015500160058011006a000c032800500621edc80687b5103a000c00985ff0db2009400795611bd200bcb6180268027000c7288023003e15d432b836c800b000c005800503ae004a002c0030016007401d8691002e100c002403b8006100c011801910461eec0cd93190062003c04f805c80632f24001401d8766008a00bc1670005004e00880030032078403c93a5269604541d08151247215d400b94db02cd004620181fd000e199400880130aae12ec06490c1003a005c020802583a6000a00ec0130aae100c25d90c1002207f43328caf0c3214d4231804c8027004c003800303ae0562009c00303ae004a00bc403043202b4b7340138006001c008863903fa1994011801f003201e408280f30aa64c6425880510f6a003c3d58013002e54eca1a40178046000c08683ad2c6a13ea009c007003201e400180232632)) (q (ReplayFast.packedGroup 4 0x1c012800b0006000400d801126b5003e003800d00060014017810d008e020c011931900ea077c3d887b7084a003c7f887d9048e54842178052801b001400080330046010c00d935b000e00940068003297a004622483b7006a31941bd874b215600b2003c001000a00440038032802300140e78009000f008c021803d07fe001c000801b1fae329c018801d2c5258bca5040038006199400a8017004a00140088008802b001400190bb0011004e0ee810c800700140018001039e00ca001c0010046010c00d800500520ffc0098003025a2e8401b4003800e0ffc0014013804a42ec005401187fe0004011804300360014014800707ca0334001c221000500060008015004a002c0078749000a00240ed810c800b00440098005003e000404c8018803f00440098005000200560128a3d0015004e00985af0046004401c80868027002c0128001004a001c0118021002240040a3401180d200e400980230022002c01283a70876008c008800b074e010c034801b06fe0efc01387a714b900460098023008601a400d837f232e482ca1f8011002a009c53c4015961207740ae40138076004c011801f227a2c2404b40138046007c00980d3002900ee0348039800e00e2001c00300fd00e600180a4806b000c05b40318006595a016c003007d) (ReplayFast.packedGroup 1 0xe0034002800100260022000c001000e00940154001800e009400580a1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46465 : (runProg 6 (evenMask 217) (s46465,get4 s46465 0) p46465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h52 h56 h71 h74 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s46465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3577,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1203 22),(R Z4738 u8 8),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u101 Z1998 101),Z5773,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2802 u86 86),Z6850,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3823,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u27 Z1403 27),(R (R Z4899 u8 8) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2256 108),Z6054,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2973 121),Z7022,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z647,Z4124,Z647,Z647⟩,⟨(R u27 Z1558 27),(R Z5161 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2375,Z6470,Z2375,Z2375⟩,⟨Z3196,Z7651,Z3196,Z3196⟩⟩,⟨⟨(R u82 Z918 82),(R Z4500 u56 56),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1773,(R Z5412 u56 56),Z1773,Z1773⟩,⟨(R u82 Z2574 82),Z6600,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3304,Z7758,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1250 u86 86),(R Z4792 u8 8),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u121 Z2109 121),Z5829,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2841,Z6881,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z443 65),Z3868,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1467 21),Z5060,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2272 108),(R Z6071 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7341,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4212,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1596 91),Z5184,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2405,(R Z6501 u104 104),Z2405,Z2405⟩,⟨Z3219,Z7679,Z3219,Z3219⟩⟩,⟨⟨(R u91 Z977 91),Z4560,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1818,Z5601,Z1818,Z1818⟩,⟨Z2639,Z6682,Z2639,Z2639⟩,⟨Z3337,Z7788,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3692,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4838 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u108 Z2154 108),Z5954,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2909 u104 104),(R Z6974 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z3988 u8 8),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u22 Z1505 22),Z5105,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u101 Z2311 101),Z6095,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3116 57),Z7361,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u16 Z725 16),Z4292,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1643,(R Z5294 u56 56),Z1643,Z1643⟩,⟨Z2435,Z6530,Z2435,Z2435⟩,⟨Z3258,Z7702,Z3258,Z3258⟩⟩,⟨⟨(R u82 Z1029 82),Z4616,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 Z1879 37),Z5671,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R u52 Z2668 52) u56 56),Z6769,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,⟨Z3432,Z7834,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3746,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u91 Z1384 91),(R Z4865 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2195 u44 44),(R Z6000 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2941 121),Z6995,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4040 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1530,Z5142,Z1530,Z1530⟩,⟨(R Z2351 u38 38),Z6286,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3173,Z7395,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z789 16),Z4432,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5375,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2490 57),Z6564,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3288 u56 56),Z7731,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u22 (R Z1121 u18 18) 22),Z4672,(R u22 (R Z1121 u18 18) 22),(R u22 (R Z1121 u18 18) 22)⟩,⟨(R u101 Z1937 101),Z5735,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2740 101),Z6829,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3593,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1232,(R Z4755 u8 8),Z1232,Z1232⟩,⟨(R (R Z2032 u38 38) u56 56),Z5778,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2806,(R Z6857 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u71 Z380 71),Z3835,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u91 Z1423 91),(R Z4903 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2260 108),Z6058,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2977 121),Z7028,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4152,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1565 27),Z5169,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2379,Z6482,Z2379,Z2379⟩,⟨Z3200,Z7657,Z3200,Z3200⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4516,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨Z1788,(R Z5538 u56 56),Z1788,Z1788⟩,⟨(R u82 Z2586 82),(R Z6618 u104 104),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3308,Z7766,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4816 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2134,(R Z5848 u56 56),Z2134,Z2134⟩,⟨Z2853,Z6921,Z2853,Z2853⟩⟩,⟨⟨(R u74 Z488 74),Z3876,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1483,Z5070,Z1483,Z1483⟩,⟨Z2276,Z6079,Z2276,Z2276⟩,⟨(R u52 Z3063 52),(R Z7345 u104 104),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R u74 Z702 74),Z4228,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u16 Z1614 16),Z5191,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2412,Z6510,Z2412,Z2412⟩,⟨Z3231,Z7686,Z3231,Z3231⟩⟩,⟨⟨Z985,(R Z4575 u56 56),Z985,Z985⟩,⟨(R u52 Z1824 52),Z5607,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2645 u116 116),Z6719,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3352,Z7795,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3708,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u82 Z1351 82),(R Z4846 u8 8),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z5982,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2917 57),Z6980,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4004 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u22 Z1511 22),Z5115,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u101 Z2320 101),Z6099,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),Z7368,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4308,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R Z1653 u80 80),(R Z5303 u56 56),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2443,Z6534,Z2443,Z2443⟩,⟨Z3263,(R Z7707 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u22 (R u21 Z1051 21) 22),Z4632,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R u101 Z1889 101),Z5708,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2700,Z6774,Z2700,Z2700⟩,⟨Z3441,Z7841,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z247,Z3752,Z247,Z247⟩,⟨(R u91 Z1389 91),(R Z4876 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2201 108),Z6010,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2945 121),Z7000,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4060,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1538,Z5147,Z1538,Z1538⟩,⟨Z2356,Z6451,Z2356,Z2356⟩,⟨Z3180,(R Z7635 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4452,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R Z1733 u38 38),Z5379,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u121 Z2516 121),(R Z6572 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3292,Z7736,Z3292,Z3292⟩⟩,⟨⟨(R u21 Z1152 21),Z4688,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1941 101),(R Z5747 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u22 Z2762 22),Z6834,(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1236,(R Z4762 u8 8),Z1236,Z1236⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5783 u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R Z2827 u56 56),(R Z6862 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3854,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1427 91),(R Z5017 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2264 108),Z6063,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2981 121),Z7035,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4168,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1572 27),(R Z5174 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2388,Z6489,Z2388,Z2388⟩,⟨Z3204,(R Z7662 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u27 Z941 27),Z4532,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1799,Z5548,Z1799,Z1799⟩,⟨(R u52 Z2595 52),Z6654,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3312,(R Z7771 u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4826 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2141 u10 10) u44 44),Z5852,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨Z2857,Z6926,Z2857,Z2857⟩⟩,⟨⟨(R u74 Z497 74),Z3882,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1496,Z5079,Z1496,Z1496⟩,⟨(R u37 Z2285 37),Z6083,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u108 Z3094 108),Z7351,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z706,Z4244,Z706,Z706⟩,⟨(R u16 Z1622 16),Z5236,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2424,Z6515,Z2424,Z2424⟩,⟨Z3239,Z7691,Z3239,Z3239⟩⟩,⟨⟨(R u52 Z1007 52),Z4587,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1831,Z5636,Z1831,Z1831⟩,⟨(R u52 Z2651 52),(R Z6723 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3372,(R Z7806 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z173,Z3718,Z173,Z173⟩,⟨(R u27 Z1372 27),(R Z4856 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u74 Z2162 74),Z5990,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2932 121),(R Z6984 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4016 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u22 Z1515 22),Z5124,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2335,Z6254,Z2335,Z2335⟩,⟨(R u121 Z3144 121),(R Z7375 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u71 Z768 71),Z4384,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R Z1657 u80 80),Z5312,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u16 Z2450 16),Z6545,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3268,Z7718,Z3268,Z3268⟩⟩,⟨⟨(R u22 (R u21 Z1099 21) 22),Z4648,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R u101 Z1894 101),(R Z5713 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2714 37),Z6819,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3449⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3757,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1394,(R Z4887 u8 8),Z1394,Z1394⟩,⟨Z2211,Z6020,Z2211,Z2211⟩,⟨(R u57 Z2949 57),Z7006,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4088,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R Z1547 u86 86),Z5152,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2366,Z6456,Z2366,Z2366⟩,⟨Z3184,Z7641,Z3184,Z3184⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4468,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1749,Z5401,Z1749,Z1749⟩,⟨(R u121 Z2529 121),Z6584,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3296,(R Z7742 u104 104),Z3296,Z3296⟩⟩,⟨⟨(R u71 Z1182 71),Z4704,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z1960 37),Z5751,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2781,Z6839,Z2781,Z2781⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1246,(R Z4766 u8 8),Z1246,Z1246⟩,⟨(R u121 Z2096 121),Z5787,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2834,Z6873,Z2834,Z2834⟩⟩,⟨⟨(R Z429 u10 10),Z3861,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1446,(R Z5047 u56 56),Z1446,Z1446⟩,⟨(R u108 Z2268 108),Z6067,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7335 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4188,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1586 91),(R Z5179 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2395,Z6494,Z2395,Z2395⟩,⟨Z3208,Z7673,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z967 91),Z4544,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1813,Z5591,Z1813,Z1813⟩,⟨(R u52 Z2604 52),Z6666,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3316,Z7782,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3670,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4831 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z5863 u56 56),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨Z2894,Z6931,Z2894,Z2894⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3891,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1501,Z5083,Z1501,Z1501⟩,⟨(R u37 Z2296 37),Z6091,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3106 57),Z7356,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4272,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1628,(R Z5264 u56 56),Z1628,Z1628⟩,⟨Z2431,Z6523,Z2431,Z2431⟩,⟨Z3246,Z7696,Z3246,Z3246⟩⟩,⟨⟨(R u82 Z1016 82),Z4600,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1848,Z5661,Z1848,Z1848⟩,⟨(R u52 Z2661 52),Z6729,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3378,(R Z7811 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z185,Z3724,Z185,Z185⟩,⟨(R u91 Z1380 91),(R Z4861 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2188,Z5996,Z2188,Z2188⟩,⟨(R u121 Z2936 121),Z6990,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4028 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u22 Z1520 22),Z5135,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2342,(R Z6264 u104 104),Z2342,Z2342⟩,⟨Z3158,Z7386,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z781 16),Z4416,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5369 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2464,Z6558,Z2464,Z2464⟩,⟨Z3276,Z7724,Z3276,Z3276⟩⟩,⟨⟨(R u22 Z1109 22),(R Z4660 u56 56),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u101 Z1899 101),Z5718,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2729 101),Z6824,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3472⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3811,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u27 Z1398 27),(R (R Z4894 u8 8) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2252 108),Z6037,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2953 57),(R Z7011 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4108 u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1551 u86 86),Z5156,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2371,Z6460,Z2371,Z2371⟩,⟨Z3192,Z7646,Z3192,Z3192⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4484,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1761 u66 66),Z5405,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u52 Z2552 52),Z6592,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3300,(R Z7747 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u71 Z1194 71),(R Z4720 u56 56),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u37 Z1972 37),Z5767,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2793,Z6845,Z2793,Z2793⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1206,(R Z4741 u8 8),Z1206,Z1206⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5774,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R Z2803 u86 86),Z6853,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3824,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u27 Z1404 27),(R (R Z4900 u8 8) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2257 108),Z6055,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2974 121),Z7024,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z648,Z4140,Z648,Z648⟩,⟨(R u27 Z1559 27),Z5162,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2376,Z6472,Z2376,Z2376⟩,⟨Z3197,(R Z7652 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u82 Z924 82),Z4504,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1785,Z5415,Z1785,Z1785⟩,⟨(R u82 Z2577 82),(R Z6606 u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3305,Z7760,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1251 u86 86),(R Z4794 u8 8),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨Z2112,Z5842,Z2112,Z2112⟩,⟨Z2843,Z6882,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z447 65),Z3873,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,Z5065,Z1470,Z1470⟩,⟨(R u108 Z2273 108),(R Z6072 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7342,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4216,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1597 91),(R Z5187 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2406,(R Z6502 u104 104),Z2406,Z2406⟩,⟨Z3220,Z7680,Z3220,Z3220⟩⟩,⟨⟨(R u91 Z979 91),Z4564,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1819,Z5602,Z1819,Z1819⟩,⟨(R Z2641 u116 116),Z6702,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3339,Z7789,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3694,Z141,Z141⟩,⟨(R u82 Z1348 82),(R Z4839 u8 8),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u108 Z2155 108),Z5956,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R (R Z2910 u104 104) u116 116),Z6976,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z512,(R Z3996 u8 8),Z512,Z512⟩,⟨Z1507,Z5108,Z1507,Z1507⟩,⟨(R u101 Z2313 101),Z6096,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3118 57),(R Z7362 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z727 16),Z4296,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1645,Z5295,Z1645,Z1645⟩,⟨Z2437,Z6531,Z2437,Z2437⟩,⟨Z3259,Z7703,Z3259,Z3259⟩⟩,⟨⟨(R Z1040 u116 116),Z4620,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1880 37),(R Z5689 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R u52 Z2670 52) u56 56),Z6770,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3433,Z7835,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3747,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u91 Z1385 91),(R Z4866 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2197 108),Z6005,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2942 121),Z6996,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4044 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1532,Z5143,Z1532,Z1532⟩,⟨(R Z2353 u38 38),Z6288,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3174,Z7396,Z3174,Z3174⟩⟩,⟨⟨(R u16 Z790 16),Z4436,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5376,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2493 57),Z6566,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3289 u56 56),Z7732,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z1148,Z4676,Z1148,Z1148⟩,⟨(R u101 Z1938 101),Z5736,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2748 u85 85),Z6830,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1233,(R Z4757 u8 8),Z1233,Z1233⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5779 u56 56),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2817,(R Z6858 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u71 Z382 71),Z3837,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1424 91),(R Z4917 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2261 108),Z6060,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2978 121),Z7029,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4156,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1566 27),Z5171,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2380,Z6483,Z2380,Z2380⟩,⟨Z3201,Z7658,Z3201,Z3201⟩⟩,⟨⟨(R (R u82 (R Z934 u66 66) 82) u86 86),Z4520,(R (R u82 (R Z934 u66 66) 82) u86 86),(R (R u82 (R Z934 u66 66) 82) u86 86)⟩,⟨Z1789,Z5544,Z1789,Z1789⟩,⟨(R u82 Z2587 82),(R Z6620 u104 104),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3309,Z7767,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4819 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2138 u44 44),(R Z5849 u56 56),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2854,Z6922,Z2854,Z2854⟩⟩,⟨⟨(R u74 Z491 74),Z3879,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1489,Z5072,Z1489,Z1489⟩,⟨(R u37 Z2278 37),Z6080,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u52 Z3070 52),Z7347,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u74 Z703 74),Z4232,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u16 Z1616 16),Z5201,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2414,Z6512,Z2414,Z2414⟩,⟨Z3233,Z7687,Z3233,Z3233⟩⟩,⟨⟨Z989,(R Z4576 u56 56),Z989,Z989⟩,⟨Z1825,Z5610,Z1825,Z1825⟩,⟨Z2646,Z6720,Z2646,Z2646⟩,⟨Z3353,Z7796,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3713,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z4849 u8 8),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z5984,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2924 57),Z6981,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4008 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1512,Z5116,Z1512,Z1512⟩,⟨(R u101 Z2322 101),Z6100,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),(R Z7371 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z763,Z4312,Z763,Z763⟩,⟨Z1654,(R Z5307 u56 56),Z1654,Z1654⟩,⟨(R u16 Z2444 16),Z6536,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3264,(R Z7709 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z4636 u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1890 101),Z5709,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2703 37),Z6776,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3443,Z7846,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3754,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1390 91),(R Z4883 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2203 108),Z6017,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2946,(R Z7001 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u108 Z600 108),Z4072,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1539,Z5148,Z1539,Z1539⟩,⟨Z2359,Z6452,Z2359,Z2359⟩,⟨Z3181,Z7637,Z3181,Z3181⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4456 u56 56),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1734 u38 38),Z5380,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2519 121),Z6578,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3293,Z7738,Z3293,Z3293⟩⟩,⟨⟨(R Z1173 u7 7),Z4692,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R Z1957 u104 104),(R Z5748 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u22 Z2771 22),Z6836,(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1237,(R Z4763 u8 8),Z1237,Z1237⟩,⟨(R u57 Z2067 57),(R Z5784 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2829 u56 56),Z6869,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z406,Z3858,Z406,Z406⟩,⟨(R u91 Z1428 91),Z5020,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2265 108),Z6064,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2982 121),Z7332,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z671,(R Z4176 u56 56),Z671,Z671⟩,⟨(R u91 Z1580 91),Z5175,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2389,Z6490,Z2389,Z2389⟩,⟨Z3205,(R Z7664 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u27 Z945 27),Z4536,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1801,Z5550,Z1801,Z1801⟩,⟨(R u52 Z2597 52),Z6655,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3313,(R Z7773 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4827 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z5853 u56 56),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨Z2858,Z6927,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z498 74),Z3883,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1498 u85 85),Z5080,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u37 Z2290 37),Z6084,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u108 Z3097 108),Z7352,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z707,Z4248,Z707,Z707⟩,⟨(R u16 Z1623 16),Z5237,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2427,Z6516,Z2427,Z2427⟩,⟨Z3240,Z7692,Z3240,Z3240⟩⟩,⟨⟨(R u52 Z1008 52),Z4588,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u52 Z1834 52),(R Z5649 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2655 52),Z6725,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3373,(R Z7807 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z175,Z3719,Z175,Z175⟩,⟨(R u27 Z1377 27),(R Z4857 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u74 Z2163 74),Z5991,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2933 121),Z6986,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4020 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u22 Z1517 22),Z5127,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2336,Z6258,Z2336,Z2336⟩,⟨(R u121 Z3149 121),(R Z7376 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u71 Z770 71),Z4396,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R Z1658 u80 80),Z5330,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u16 Z2451 16),Z6546,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3270,Z7720,Z3270,Z3270⟩⟩,⟨⟨(R u22 (R u21 Z1103 21) 22),Z4652,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R u101 Z1895 101),Z5714,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6820,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3469⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z3763,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R u27 Z1395 27),(R Z4888 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2222,Z6022,Z2222,Z2222⟩,⟨(R u57 Z2950 57),Z7007,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4096,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1548 u86 86),(R Z5153 u56 56),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2367,Z6457,Z2367,Z2367⟩,⟨Z3186,Z7642,Z3186,Z3186⟩⟩,⟨⟨Z830,Z4472,Z830,Z830⟩,⟨Z1750,Z5402,Z1750,Z1750⟩,⟨Z2537,Z6589,Z2537,Z2537⟩,⟨Z3297,(R Z7743 u104 104),Z3297,Z3297⟩⟩,⟨⟨Z1183,Z4708,Z1183,Z1183⟩,⟨(R u37 Z1961 37),Z5752,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2784,(R Z6840 u104 104),Z2784,Z2784⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3633,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1247,(R Z4771 u8 8),Z1247,Z1247⟩,⟨(R u121 Z2100 121),Z5788,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2837,Z6875,Z2837,Z2837⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3863,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1447,(R Z5051 u56 56),Z1447,Z1447⟩,⟨(R u108 Z2269 108),Z6068,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7337,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z679,Z4200,Z679,Z679⟩,⟨(R u91 Z1590 91),Z5180,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2401,Z6495,Z2401,Z2401⟩,⟨Z3209,Z7675,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z970 91),Z4548,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1814,Z5595,Z1814,Z1814⟩,⟨Z2632,Z6670,Z2632,Z2632⟩,⟨Z3317,Z7784,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1332 u10 10) u18 18),(R (R Z4834 u8 8) u56 56),(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨Z2148,(R Z5869 u56 56),Z2148,Z2148⟩,⟨Z2900,Z6971,Z2900,Z2900⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z3976 u8 8),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u22 Z1502 22),(R Z5084 u56 56),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u101 Z2304 101),Z6092,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3110 57),Z7357,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z717,Z4276,Z717,Z717⟩,⟨Z1634,(R Z5273 u56 56),Z1634,Z1634⟩,⟨Z2432,Z6524,Z2432,Z2432⟩,⟨Z3251,(R Z7697 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R u82 Z1018 82),Z4604,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u108 Z1853 108),Z5667,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2662 52),Z6730,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3380,(R Z7815 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z186,Z3742,Z186,Z186⟩,⟨(R u91 Z1381 91),(R Z4862 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2191 u44 44),(R Z5997 u104 104),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2938 121),Z6991,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4032 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1523,Z5138,Z1523,Z1523⟩,⟨Z2345,Z6270,Z2345,Z2345⟩,⟨Z3161,Z7387,Z3161,Z3161⟩⟩,⟨⟨(R u16 Z783 16),Z4420,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5370,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u108 Z2467 108),Z6560,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3277,Z7725,Z3277,Z3277⟩⟩,⟨⟨(R u22 Z1110 22),Z4664,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u101 Z1901 101),(R Z5721 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2732 101),Z6826,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3475⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3816,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u27 Z1399 27),(R Z4895 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2253 108),Z6038,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2954 57),(R Z7013 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4112,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1552 u86 86),Z5158,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2372,(R Z6462 u104 104),Z2372,Z2372⟩,⟨Z3193,Z7647,Z3193,Z3193⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4488,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1762 u66 66),(R Z5408 u56 56),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u52 Z2553 52),Z6594,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3301,Z7754,Z3301,Z3301⟩⟩,⟨⟨(R Z1196 u85 85),Z4724,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1995 101),(R Z5770 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2796,Z6846,Z2796,Z2796⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1212 22),(R (R Z4747 u8 8) u56 56),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z5775 u56 56),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R Z2804 u86 86),Z6854,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3830,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1421 91),(R Z4901 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2258 108),Z6056,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2975 121),Z7025,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z656,Z4144,Z656,Z656⟩,⟨(R u27 Z1560 27),Z5165,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2377,Z6474,Z2377,Z2377⟩,⟨Z3198,Z7654,Z3198,Z3198⟩⟩,⟨⟨(R (R u82 (R Z930 u66 66) 82) u86 86),Z4508,(R (R u82 (R Z930 u66 66) 82) u86 86),(R (R u82 (R Z930 u66 66) 82) u86 86)⟩,⟨Z1786,Z5417,Z1786,Z1786⟩,⟨Z2584,(R Z6610 u104 104),Z2584,Z2584⟩,⟨Z3306,Z7761,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨(R Z1253 u86 86),(R (R Z4795 u8 8) u56 56),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2117,(R Z5843 u56 56),Z2117,Z2117⟩,⟨Z2845,Z6883,Z2845,Z2845⟩⟩,⟨⟨(R u65 Z450 65),Z3874,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1476,Z5066,Z1476,Z1476⟩,⟨(R u108 Z2274 108),Z6077,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7343,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4220,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1598 91),(R Z5188 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2407,(R Z6503 u104 104),Z2407,Z2407⟩,⟨Z3221,Z7681,Z3221,Z3221⟩⟩,⟨⟨(R u91 Z980 91),Z4568,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 Z1821 52),Z5605,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2642 u116 116),Z6704,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3341,Z7790,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z161,Z3696,Z161,Z161⟩,⟨(R u74 Z1349 74),(R Z4842 u8 8),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z5966,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R (R Z2911 u104 104) u116 116),Z6977,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4000 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u22 Z1508 22),Z5109,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u101 Z2316 101),Z6097,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3132 121),Z7364,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z728 16),(R Z4300 u56 56),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1647,Z5297,Z1647,Z1647⟩,⟨Z2438,Z6532,Z2438,Z2438⟩,⟨Z3260,Z7704,Z3260,Z3260⟩⟩,⟨⟨(R u22 (R u21 Z1044 21) 22),Z4624,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u37 Z1885 37),Z5691,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z6771 u104 104),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3437,Z7836,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3749,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1387 91),(R Z4867 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2198 108),Z6006,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2943 121),Z6998,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4048 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1533,(R Z5144 u56 56),Z1533,Z1533⟩,⟨(R Z2354 u38 38),Z6449,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3175,Z7633,Z3175,Z3175⟩⟩,⟨⟨(R u16 Z793 16),Z4440,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1712,Z5377,Z1712,Z1712⟩,⟨(R u57 Z2499 57),Z6568,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3290 u56 56),(R Z7733 u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u21 Z1149 21),(R Z4680 u56 56),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1939 101),Z5737,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2753,(R Z6831 u104 104),Z2753,Z2753⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3599,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1234,(R Z4758 u8 8),Z1234,Z1234⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5780,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2821,(R Z6860 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z385 71),Z3840,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1425 91),(R Z4948 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2262 108),Z6061,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2979 121),Z7030,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4160,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1570 27),Z5172,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2381,Z6484,Z2381,Z2381⟩,⟨Z3202,Z7659,Z3202,Z3202⟩⟩,⟨⟨(R (R u82 (R Z935 u66 66) 82) u86 86),Z4524,(R (R u82 (R Z935 u66 66) 82) u86 86),(R (R u82 (R Z935 u66 66) 82) u86 86)⟩,⟨Z1797,Z5546,Z1797,Z1797⟩,⟨(R Z2588 u116 116),(R Z6622 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3310,Z7768,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4822 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2139 u10 10) u44 44),Z5850,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨Z2855,Z6923,Z2855,Z2855⟩⟩,⟨⟨(R u74 Z492 74),Z3880,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1494 u85 85),Z5076,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2281 37),Z6081,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3075 u44 44),Z7348,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u74 Z704 74),Z4236,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u16 Z1620 16),(R Z5204 u56 56),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2415,Z6513,Z2415,Z2415⟩,⟨Z3234,Z7688,Z3234,Z3234⟩⟩,⟨⟨(R u52 Z996 52),Z4580,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u52 Z1828 52),Z5616,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2649 52),Z6721,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3355,(R Z7803 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3715,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z1363 27),(R Z4852 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2160,Z5986,Z2160,Z2160⟩,⟨(R u57 Z2929 57),Z6982,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4011 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1513,Z5120,Z1513,Z1513⟩,⟨Z2325,Z6246,Z2325,Z2325⟩,⟨(R u121 Z3142 121),(R Z7372 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u71 Z764 71),Z4372,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R Z1655 u80 80),(R Z5308 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2445 16),(R Z6538 u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3265,(R Z7710 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u22 (R u21 Z1097 21) 22),Z4640,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u101 Z1891 101),Z5710,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6777,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3445,Z7847,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z288,Z3755,Z288,Z288⟩,⟨(R u91 Z1391 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2205 108),Z6018,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2947 57),Z7003,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4080,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1542,Z5150,Z1542,Z1542⟩,⟨Z2362,Z6454,Z2362,Z2362⟩,⟨Z3182,Z7638,Z3182,Z3182⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4460,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1735 u38 38),Z5381,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2523 121),Z6580,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3294,Z7739,Z3294,Z3294⟩⟩,⟨⟨(R u71 Z1180 71),(R Z4696 u56 56),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z1958,(R Z5749 u56 56),Z1958,Z1958⟩,⟨(R (R Z2774 u38 38) u56 56),Z6837,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1244,(R (R Z4764 u8 8) u56 56),Z1244,Z1244⟩,⟨(R u57 Z2070 57),(R Z5785 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2830 u56 56),Z6871,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3859,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1429 91),Z5024,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2266 108),Z6065,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2998,Z7333,Z2998,Z2998⟩⟩,⟨⟨(R u16 Z673 16),Z4180,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1584 91),Z5177,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2392,Z6491,Z2392,Z2392⟩,⟨Z3206,(R Z7665 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u27 Z954 27),(R Z4539 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,(R Z5568 u56 56),Z1811,Z1811⟩,⟨(R u52 Z2600 52),Z6656,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3314,(R Z7774 u104 104),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,(R Z4828 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2144 108),Z5854,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2887,Z6929,Z2887,Z2887⟩⟩,⟨⟨(R u74 Z501 74),Z3885,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1499 u85 85),Z5081,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 Z2291 37),Z6089,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3100 u116 116),Z7353,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z714 74),Z4252,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u16 Z1625 16),Z5251,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2429,Z6521,Z2429,Z2429⟩,⟨Z3241,Z7694,Z3241,Z3241⟩⟩,⟨⟨(R u52 Z1009 52),Z4592,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u52 Z1837 52),Z5656,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2656 52),Z6726,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3375,(R Z7809 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z176,Z3721,Z176,Z176⟩,⟨(R u91 Z1378 91),(R Z4858 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,Z5992,Z2170,Z2170⟩,⟨(R u121 Z2934 121),Z6987,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4023 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u22 Z1518 22),Z5128,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2339,Z6260,Z2339,Z2339⟩,⟨(R u121 Z3150 121),Z7383,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4408 u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5361,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u16 Z2455 16),Z6550,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3271,Z7721,Z3271,Z3271⟩⟩,⟨⟨(R u22 (R u21 Z1104 21) 22),Z4656,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u101 Z1896 101),Z5715,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6821 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3470⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3769,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R u27 Z1396 27),(R (R Z4890 u8 8) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2250 108),Z6023,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2951 57),Z7008,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,⟨Z1549,Z5154,Z1549,Z1549⟩,⟨Z2368,Z6458,Z2368,Z2368⟩,⟨Z3187,Z7643,Z3187,Z3187⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4476,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1759,Z5403,Z1759,Z1759⟩,⟨Z2541,Z6590,Z2541,Z2541⟩,⟨Z3298,(R Z7745 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u71 Z1184 71),(R Z4712 u56 56),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u37 Z1969 37),Z5758,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2790,Z6842,Z2790,Z2790⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3635,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z1248 u86 86),(R Z4774 u8 8),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u121 Z2102 121),(R Z5798 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2839,Z6876,Z2839,Z2839⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3864,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u21 Z1455 21),(R Z5053 u56 56),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2270 108),(R Z6069 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7338,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z680,Z4204,Z680,Z680⟩,⟨(R u91 Z1591 91),Z5181,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2403,Z6496,Z2403,Z2403⟩,⟨Z3210,Z7676,Z3210,Z3210⟩⟩,⟨⟨(R u91 Z971 91),Z4552,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1815,Z5596,Z1815,Z1815⟩,⟨Z2633,Z6672,Z2633,Z2633⟩,⟨Z3326,Z7785,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3690,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z1344 82),(R Z4835 u8 8),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u74 Z2150 74),(R Z5870 u56 56),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6972,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z3980 u8 8),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1503,Z5085,Z1503,Z1503⟩,⟨(R u101 Z2307 101),Z6093,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3111 57),Z7359,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z721 u80 80),Z4280,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1636,Z5276,Z1636,Z1636⟩,⟨Z2433,Z6526,Z2433,Z2433⟩,⟨Z3252,Z7699,Z3252,Z3252⟩⟩,⟨⟨(R u82 Z1026 82),(R Z4608 u56 56),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u108 Z1859 108),(R Z5668 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u52 Z2663 52),Z6767,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3403,(R Z7816 u104 104),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z187,Z3743,Z187,Z187⟩,⟨(R u91 Z1382 91),(R Z4863 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2193 u44 44),(R Z5998 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2939 121),Z6992,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z560,(R (R Z4035 u8 8) u56 56),Z560,Z560⟩,⟨Z1527,Z5139,Z1527,Z1527⟩,⟨Z2348,Z6274,Z2348,Z2348⟩,⟨Z3169,Z7389,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z784 16),Z4424,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5372,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u108 Z2473 108),Z6561,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3280,Z7726,Z3280,Z3280⟩⟩,⟨⟨(R u22 Z1111 22),Z4668,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5732,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 Z2734 101),Z6827,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3509⟩⟩,⟨⟨⟨(R u71 Z335 71),Z3820,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u27 Z1400 27),(R Z4896 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2254 108),Z6040,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2955 57),(R Z7014 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4116,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1553,Z5159,Z1553,Z1553⟩,⟨Z2373,(R Z6464 u104 104),Z2373,Z2373⟩,⟨Z3194,Z7649,Z3194,Z3194⟩⟩,⟨⟨(R u82 Z911 82),Z4492,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1763 u66 66),Z5409,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u52 Z2555 52),Z6596,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3302,Z7756,Z3302,Z3302⟩⟩,⟨⟨Z1201,Z4728,Z1201,Z1201⟩,⟨(R u101 Z1996 101),Z5771,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2800,Z6847,Z2800,Z2800⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4752 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2016,Z5776,Z2016,Z2016⟩,⟨(R Z2805 u86 86),Z6855,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3833,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1422 91),(R Z4902 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2259 108),Z6057,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2976 121),Z7026,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z657,Z4148,Z657,Z657⟩,⟨(R u27 Z1564 27),Z5166,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2378,Z6481,Z2378,Z2378⟩,⟨Z3199,Z7655,Z3199,Z3199⟩⟩,⟨⟨(R (R u82 (R Z932 u66 66) 82) u86 86),Z4512,(R (R u82 (R Z932 u66 66) 82) u86 86),(R (R u82 (R Z932 u66 66) 82) u86 86)⟩,⟨Z1787,Z5529,Z1787,Z1787⟩,⟨(R u82 Z2585 82),(R Z6612 u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3307,Z7762,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4796 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2122,(R Z5847 u56 56),Z2122,Z2122⟩,⟨Z2850,Z6920,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z486 74),Z3875,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1477,Z5067,Z1477,Z1477⟩,⟨(R u108 Z2275 108),Z6078,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3052,Z7344,Z3052,Z3052⟩⟩,⟨⟨Z691,Z4224,Z691,Z691⟩,⟨Z1606,Z5190,Z1606,Z1606⟩,⟨Z2409,(R Z6504 u104 104),Z2409,Z2409⟩,⟨Z3225,Z7685,Z3225,Z3225⟩⟩,⟨⟨(R u91 Z982 91),Z4572,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1822,Z5606,Z1822,Z1822⟩,⟨(R Z2644 u116 116),Z6715,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3351,Z7794,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3707,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4843 u8 8),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u108 Z2157 108),Z5968,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2915 57),Z6979,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4003 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u22 Z1509 22),Z5112,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u101 Z2317 101),Z6098,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),Z7367,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4304,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1650,(R Z5299 u56 56),Z1650,Z1650⟩,⟨(R u16 Z2439 16),Z6533,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3262,(R Z7706 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u22 (R u21 Z1046 21) 22),Z4628,(R u22 (R u21 Z1046 21) 22),(R u22 (R u21 Z1046 21) 22)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5700,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R u52 Z2673 52) u56 56),Z6773,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3439,Z7840,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3750,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u91 Z1388 91),(R (R Z4872 u8 8) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2200 108),Z6007,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2944 121),Z6999,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4052,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1536,Z5145,Z1536,Z1536⟩,⟨(R Z2355 u38 38),Z6450,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3178,Z7634,Z3178,Z3178⟩⟩,⟨⟨(R u16 Z796 16),Z4444,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1726,(R Z5378 u56 56),Z1726,Z1726⟩,⟨Z2511,(R Z6570 u104 104),Z2511,Z2511⟩,⟨Z3291,Z7735,Z3291,Z3291⟩⟩,⟨⟨(R u21 Z1150 21),Z4684,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1940 101),(R Z5739 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2758,Z6833,Z2758,Z2758⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1235,(R Z4761 u8 8),Z1235,Z1235⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5782,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2824,(R Z6861 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z391,Z3841,Z391,Z391⟩,⟨(R u91 Z1426 91),Z4988,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2263 108),Z6062,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2980 121),Z7034,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4164,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1571 27),Z5173,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2382,Z6488,Z2382,Z2382⟩,⟨Z3203,(R Z7661 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z936,Z4528,Z936,Z936⟩,⟨Z1798,(R Z5547 u56 56),Z1798,Z1798⟩,⟨Z2594,(R Z6624 u104 104),Z2594,Z2594⟩,⟨Z3311,(R Z7770 u104 104),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4823 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2140 u10 10) u44 44),Z5851,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z2856,(R Z6924 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u74 Z495 74),Z3881,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1495 u85 85),Z5078,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 Z2284 37),Z6082,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u108 Z3090 108),Z7350,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z705,(R Z4240 u56 56),Z705,Z705⟩,⟨Z1621,Z5228,Z1621,Z1621⟩,⟨Z2418,Z6514,Z2418,Z2418⟩,⟨Z3237,(R Z7689 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u52 Z999 52),Z4584,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u52 Z1830 52),(R Z5621 u56 56),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2650 52),Z6722,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3359,(R Z7805 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z172,Z3716,Z172,Z172⟩,⟨(R u27 Z1365 27),(R (R Z4855 u8 8) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u74 Z2161 74),Z5989,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2931 121),Z6983,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4012 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u22 Z1514 22),(R Z5123 u56 56),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2329,Z6250,Z2329,Z2329⟩,⟨(R u121 Z3143 121),(R Z7374 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u71 Z765 71),Z4380,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R Z1656 u80 80),(R Z5309 u56 56),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2449,(R Z6540 u104 104),Z2449,Z2449⟩,⟨Z3267,(R Z7711 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u22 (R u21 Z1098 21) 22),Z4644,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R u101 Z1892 101),Z5712,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2712 37),Z6818,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3446,Z7848,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),Z3756,(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,⟨(R u91 Z1393 91),(R Z4886 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2207,Z6019,Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z7004,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4084,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1545,Z5151,Z1545,Z1545⟩,⟨Z2365,Z6455,Z2365,Z2365⟩,⟨Z3183,Z7640,Z3183,Z3183⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4464,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R Z1737 u38 38),(R Z5399 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2525 121),Z6582,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3295,Z7740,Z3295,Z3295⟩⟩,⟨⟨Z1181,Z4700,Z1181,Z1181⟩,⟨(R u37 Z1959 37),Z5750,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2780,Z6838,Z2780,Z2780⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1245,(R Z4765 u8 8),Z1245,Z1245⟩,⟨(R u121 Z2093 121),Z5786,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2831 u56 56),Z6872,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3860,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1430 91),(R Z5038 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2267 108),Z6066,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7334,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4184,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1585 91),Z5178,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2394,Z6492,Z2394,Z2394⟩,⟨Z3207,(R Z7666 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z964 91),(R Z4540 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1812,Z5587,Z1812,Z1812⟩,⟨(R u52 Z2601 52),Z6662,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3315,(R Z7775 u104 104),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1330 u10 10),(R Z4829 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2145 108),(R Z5857 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2889,Z6930,Z2889,Z2889⟩⟩,⟨⟨(R u74 Z504 74),Z3886,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1500,Z5082,Z1500,Z1500⟩,⟨(R u37 Z2294 37),Z6090,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3105,(R Z7354 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z715 74),Z4264,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u16 Z1626 16),Z5257,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2430,Z6522,Z2430,Z2430⟩,⟨Z3245,Z7695,Z3245,Z3245⟩⟩,⟨⟨(R Z1010 u18 18),Z4596,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u108 Z1846 108),(R Z5659 u56 56),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2657 52),Z6728,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3376,(R Z7810 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z184,Z3722,Z184,Z184⟩,⟨(R u91 Z1379 91),(R Z4859 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2181,Z5994,Z2181,Z2181⟩,⟨(R u121 Z2935 121),Z6989,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4024 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1519,Z5133,Z1519,Z1519⟩,⟨Z2341,(R Z6262 u104 104),Z2341,Z2341⟩,⟨Z3155,Z7385,Z3155,Z3155⟩⟩,⟨⟨(R u16 Z778 16),Z4412,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5366,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2462 108),Z6552,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3274,Z7722,Z3274,Z3274⟩⟩,⟨⟨(R u22 (R u21 Z1105 21) 22),(R Z4659 u56 56),(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨(R u101 Z1898 101),Z5716,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6823,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3471⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3799,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u27 Z1397 27),(R Z4893 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2251 108),Z6024,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2952 57),(R Z7010 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z621,Z4104,Z621,Z621⟩,⟨(R Z1550 u86 86),Z5155,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2369,Z6459,Z2369,Z2369⟩,⟨Z3188,(R Z7644 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4480,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1760 u66 66),(R Z5404 u56 56),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u52 Z2544 52),Z6591,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3299,(R Z7746 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u71 Z1193 71),(R Z4716 u56 56),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u37 Z1970 37),Z5760,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2791,Z6843,Z2791,Z2791⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3637,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1249 u86 86),(R Z4789 u8 8),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u121 Z2106 121),(R Z5819 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2840,Z6877,Z2840,Z2840⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3866,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u21 Z1461 21),Z5057,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2271 108),(R Z6070 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7340,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z681,Z4208,Z681,Z681⟩,⟨(R u91 Z1592 91),(R Z5183 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2404,Z6498,Z2404,Z2404⟩,⟨Z3211,Z7677,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z973 91),Z4556,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1817,Z5598,Z1817,Z1817⟩,⟨Z2636,Z6678,Z2636,Z2636⟩,⟨Z3331,Z7786,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u74 Z1345 74),(R Z4837 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2152 74),(R Z5871 u56 56),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R (R Z2908 u104 104) u116 116),Z6973,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z3984 u8 8),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1504,Z5086,Z1504,Z1504⟩,⟨(R u101 Z2310 101),Z6094,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3112 57),Z7360,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z724,Z4288,Z724,Z724⟩,⟨Z1641,Z5293,Z1641,Z1641⟩,⟨Z2434,Z6529,Z2434,Z2434⟩,⟨Z3257,Z7700,Z3257,Z3257⟩⟩,⟨⟨(R u82 Z1027 82),Z4612,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5670,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u52 Z2667 52),Z6768,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3408,(R Z7817 u104 104),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3745,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u91 Z1383 91),(R (R Z4864 u8 8) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2194 u44 44),(R Z5999 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2940 121),(R Z6993 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z565,(R (R Z4036 u8 8) u56 56),Z565,Z565⟩,⟨Z1529,Z5141,Z1529,Z1529⟩,⟨(R Z2350 u38 38),Z6282,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3172,Z7390,Z3172,Z3172⟩⟩,⟨⟨(R u16 Z787 16),Z4428,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5373,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6562,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3283,Z7730,Z3283,Z3283⟩⟩,⟨⟨(R u22 Z1115 22),Z4671,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u101 Z1936 101),(R Z5734 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2738 101),Z6828,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3512⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z3822,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u27 Z1401 27),(R (R Z4898 u8 8) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2255 108),Z6053,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2956 57),(R Z7015 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z645,Z4120,Z645,Z645⟩,⟨(R u27 Z1554 27),Z5160,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2374,Z6469,Z2374,Z2374⟩,⟨Z3195,Z7650,Z3195,Z3195⟩⟩,⟨⟨(R u82 Z913 82),Z4496,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1765,Z5411,Z1765,Z1765⟩,⟨Z2573,Z6598,Z2573,Z2573⟩,⟨Z3303,Z7757,Z3303,Z3303⟩⟩,⟨⟨(R u22 Z1202 22),Z4732,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5772,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R Z2801 u86 86),(R Z6848 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46465 ok46465)
