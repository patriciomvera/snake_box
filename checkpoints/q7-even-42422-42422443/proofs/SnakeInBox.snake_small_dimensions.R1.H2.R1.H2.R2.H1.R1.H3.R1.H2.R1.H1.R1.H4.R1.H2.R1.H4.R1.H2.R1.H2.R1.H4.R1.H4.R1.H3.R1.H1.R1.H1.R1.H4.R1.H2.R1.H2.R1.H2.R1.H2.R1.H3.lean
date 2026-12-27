import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s28601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (node (lf 10773348923201055637508) (lf 8264852999531353325596) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 11953940565910847266882) (lf 693629114774667272) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 843877) (lf 8191345264005464424508) (lf 843877) (lf 843877))) (node (node (lf 13691617424) (lf 3293533) (lf 13691617424) (lf 13691617424)) (node (lf 61026049777679) (lf 7822320299542938452008) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731143) (lf 8707556835206096961550) (lf 7449731143) (lf 7449731143)) (lf 8657952877)) (node (node (lf 18143619768329) (lf 1008913529518686238) (lf 18143619768329) (lf 18143619768329)) (node (lf 2023615) (lf 9298185950421209350228) (lf 2023615) (lf 2023615)) (node (lf 16711852233) (lf 8191147086930162090010) (lf 16711852233) (lf 16711852233)) (lf 2039929)) (node (node (lf 52229017165839) (lf 1026943873429831776) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472877) (lf 1071955129416925232) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161129118) (lf 1062937480238071840) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9408965512754617893054))) (node (node (node (lf 106663500726406) (lf 3506485) (lf 106663500726406) (lf 106663500726406)) (node (lf 15503515783) (lf 9297933718055750565916) (lf 15503515783) (lf 15503515783)) (node (lf 7896134315035445444742) (lf 6936768480020026228744) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 598057) (lf 999906875724660804) (lf 598057) (lf 598057))) (node (node (lf 783713206245908614) (lf 3285391) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131404458745999) (lf 7084360466799689891884) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 8191147080333092323342) (lf 14698602707) (lf 14698602707)) (lf 1056817)) (node (node (lf 12416458905) (lf 900827139401121836) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 1112519958971924488) (lf 12416622745) (lf 12416622745)) (node (lf 6241869851) (lf 891797393983979546) (lf 6241869851) (lf 6241869851)) (lf 17114816747)) (node (node (lf 122606218043535) (lf 810731505474502680) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 1153024867290767420) (lf 12953575599) (lf 12953575599)) (node (lf 15101321437) (lf 8117414165925346115632) (lf 15101321437) (lf 15101321437)) (lf 8657838145))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 101166412513416) (lf 9298059818845317169180) (lf 101166412513416) (lf 101166412513416)) (node (lf 110514274869385) (lf 882780299124572168) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056427) (lf 1071965570347958342) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 97318390276241) (lf 9371954891426951331886) (lf 97318390276241) (lf 97318390276241)) (node (lf 1810645) (lf 8191246159524894654478) (lf 1810645) (lf 1810645)) (lf 1859795)) (node (node (lf 981886983818403986) (lf 1144021520219095098) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325083) (lf 990890334647713818) (lf 12819325083) (lf 12819325083)) (node (lf 68725987057749) (lf 6936768493214165762080) (lf 68725987057749) (lf 68725987057749)) (lf 141304224768221)) (node (node (lf 53330676293657) (lf 1026913083681701928) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862469153) (lf 108863664291910) (lf 70922862469153) (lf 70922862469153)) (node (lf 15369789603) (lf 8781541988576371720240) (lf 15369789603) (lf 15369789603)) (lf 3162371))) (node (node (node (lf 110511187435657) (lf 3342667) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094042157) (lf 8412471989217083588638) (lf 4094042157) (lf 4094042157)) (node (lf 1794243) (lf 1152996279988125704) (lf 1794243) (lf 1794243)) (node (lf 1135037413527748780) (lf 1153051255569743952) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 116558702772370) (lf 136352529252472) (lf 116558702772370) (lf 116558702772370)) (node (lf 11363716799950966136882) (lf 9372062987713613070400) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967038103) (lf 9445795893325266255886) (lf 14967038103) (lf 14967038103)) (lf 16712114389)) (node (node (lf 121508719730843) (lf 1135017070347386952) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311917) (lf 1112492473865175088) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976408625308) (lf 9445579730438756728864) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9335178535360133824700)) (node (node (lf 123708011454617) (lf 1144024266179592264) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695649) (lf 1153051258992459884) (lf 141300197695649) (lf 141300197695649)) (node (lf 134155788370116) (lf 9445804919216218685488) (lf 134155788370116) (lf 134155788370116)) (lf 3244303)))) (node (node (node (node (lf 155655) (lf 3277089) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 9371657643955939688476) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 8781343808202534502408) (lf 125908377215173) (lf 125908377215173)) (node (lf 991335) (lf 8707863105269526151228) (lf 991335) (lf 991335))) (node (node (lf 9961448981879698046982) (lf 3277151) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879702671) (lf 9150485872852442087464) (lf 11879702671) (lf 11879702671)) (node (lf 7449731087) (lf 7305631307199385174030) (lf 7449731087) (lf 7449731087)) (lf 909393)) (node (node (lf 10330428900450345598984) (lf 878300894658461736) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9076653869361316282518) (lf 806229004821676040) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101141145) (lf 7231970438291049119770) (lf 15101141145) (lf 15101141145)) (lf 17249018041)) (node (node (lf 86441664369572614550765582) (lf 1144037459110920203) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 7084401006900703232156) (lf 882808893070671932) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690051153) (lf 8707854082677108604960) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841345))) (node (node (node (lf 1105927) (lf 3424567) (lf 1105927) (lf 1105927)) (node (lf 2751782921) (lf 8264952078723155656732) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 8191147077034557440008) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 8191345268403510935620) (lf 7449976939) (lf 7449976939))) (node (node (lf 927837191354310790) (lf 3506547) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288719405) (lf 8264979109117012951084) (lf 3288719405) (lf 3288719405)) (node (lf 64327672045637) (lf 7305757407988951777294) (lf 64327672045637) (lf 64327672045637)) (lf 958547)) (node (node (lf 85232590831888008332066826) (lf 1035935128356700206) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 98415820800014) (lf 16711688377) (lf 16711688377)) (node (lf 16846135515) (lf 990876586591518746) (lf 16846135515) (lf 16846135515)) (lf 9372081034554964132026)) (node (node (lf 8191210140627843104918) (lf 864776900026302492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 1112497972765573188) (lf 12819325087) (lf 12819325087)) (node (lf 15101321377) (lf 9445579739234849751088) (lf 15101321377) (lf 15101321377)) (lf 141304358969569))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550791341) (lf 8265105201110486532124) (lf 12550791341) (lf 12550791341)) (node (lf 745551) (lf 8781532959386884407304) (lf 745551) (lf 745551)) (node (lf 68726792478821) (lf 8707863110767084290118) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1237139) (lf 3539325) (lf 1237139) (lf 1237139)) (node (lf 797232803100295312) (lf 9298023803242437673012) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832804037) (lf 990869989521752078) (lf 14832804037) (lf 14832804037)) (lf 8389599349)) (node (node (lf 51129505521691) (lf 1008913531800387648) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026805) (lf 1112485875721568288) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839366271999406669852) (lf 8117360113933724549152) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224719085)) (node (node (lf 10625756967207516209176) (lf 1135001673762045996) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228420168508112928) (lf 1112518863621029958) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1876069) (lf 1062946276331094064) (lf 1876069) (lf 1876069)) (lf 3416479))) (node (node (node (lf 900803498022609030) (lf 3260753) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12685025453) (lf 8412490003615593103390) (lf 12685025453) (lf 12685025453)) (node (lf 14832738501) (lf 9445723832432693313544) (lf 14832738501) (lf 14832738501)) (node (lf 7449927727) (lf 9445732885811436437596) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 878307490654584856) (lf 1237015) (lf 1237015)) (node (lf 466967) (lf 9371900862525073948744) (lf 466967) (lf 466967)) (node (lf 9076798001593970114710) (lf 7305631313796454940698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980549813)) (node (node (lf 12684894365) (lf 963886881576763476) (lf 12684894365) (lf 12684894365)) (node (lf 95509714830349899516968988) (lf 891809491229130800) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690001951) (lf 8191237162221244547104) (lf 53332690001951) (lf 53332690001951)) (lf 115457138711704186634747966)) (node (node (lf 8265006124671624773784) (lf 9297861658262689251352) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602264933595545760) (lf 7305550239107557474312) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449927779) (lf 9445615774628938547260) (lf 7449927779) (lf 7449927779)) (lf 3391763)))) (node (node (node (node (lf 548883) (lf 3195173) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 7895963154052764991516) (lf 11342766243) (lf 11342766243)) (node (lf 1026937276696404162) (lf 7231844327605877866504) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 991333) (lf 9445804925813288452156) (lf 991333) (lf 991333))) (node (node (lf 81605370723245044522893318) (lf 3440993) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131404458762415) (lf 8412679160297501147176) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845519) (lf 8707583856803861233678) (lf 16040845519) (lf 16040845519)) (lf 7449747505)) (node (node (lf 10805780631) (lf 1026927928699289640) (lf 10805780631) (lf 10805780631)) (node (lf 8120639541) (lf 891787497708085256) (lf 8120639541) (lf 8120639541)) (node (lf 1008923978503880856) (lf 8707709964190497603610) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 8389615675)) (node (node (lf 122606352326807) (lf 1135032463510175844) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592287) (lf 103362079621180) (lf 4362592287) (lf 4362592287)) (node (lf 53332689952801) (lf 8781650066171335786528) (lf 53332689952801) (lf 53332689952801)) (lf 8658083905))) (node (node (node (lf 1543626759) (lf 3440955) (lf 1543626759) (lf 1543626759)) (node (lf 3825541129) (lf 7379562406379015110684) (lf 3825541129) (lf 3825541129)) (node (lf 5436416071) (lf 7305757404690416893960) (lf 5436416071) (lf 5436416071)) (node (lf 16040960235) (lf 8707863109667572662340) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417992841) (lf 3408249) (lf 88520417992841) (lf 88520417992841)) (node (lf 4362477609) (lf 9298023798844391161900) (lf 4362477609) (lf 4362477609)) (node (lf 1531287651155091524) (lf 9445579720543152078862) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 2056437)) (node (node (lf 87421711769747) (lf 878307492533633076) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 792718204798894106) (lf 1531963) (lf 1531963)) (node (lf 14967070875) (lf 1153006175592775706) (lf 14967070875) (lf 14967070875)) (lf 70926889361469)) (node (node (lf 1318945) (lf 774706006990356510) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 990899682174271556) (lf 17114325151) (lf 17114325151)) (node (lf 141302345474209) (lf 8191237171017337569328) (lf 141302345474209) (lf 141302345474209)) (lf 141304224555201))) (node (node (node (lf 9740205143286557491204) (lf 3162439) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550791331) (lf 9150593952646429409308) (lf 12550791331) (lf 12550791331)) (node (lf 12175328519692063621130) (lf 8191246156226359771144) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13429788191944845590572) (lf 999920069864292432) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 483379) (lf 9371846811632964010042) (lf 483379) (lf 483379)) (node (lf 52232641470535) (lf 1152999578523009038) (lf 52232641470535) (lf 52232641470535)) (lf 8389566565)) (node (node (lf 10805813403) (lf 1135014321366990912) (lf 10805813403) (lf 10805813403)) (node (lf 33539064504365) (lf 87968916832288) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766869) (lf 9445525687243228184608) (lf 139103053766869) (lf 139103053766869)) (lf 141304224653501)) (node (node (lf 106113677910161) (lf 900818891184865332) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691323553) (lf 135805524607056) (lf 106115691323553) (lf 106115691323553)) (node (lf 893029) (lf 8707854091473201627184) (lf 893029) (lf 893029)) (lf 3178761))) (node (node (node (lf 122891) (lf 3490133) (lf 122891) (lf 122891)) (node (lf 15906349229) (lf 8412526032412612132894) (lf 15906349229) (lf 15906349229)) (node (lf 1810637) (lf 8781713103371979554824) (lf 1810637) (lf 1810637)) (lf 140203773255855)) (node (node (lf 10671562903) (lf 1116999920173121560) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 8486529204579442917448) (lf 1515687) (lf 1515687)) (node (lf 16711950551) (lf 8707583863400931000346) (lf 16711950551) (lf 16711950551)) (lf 991351)) (node (node (lf 1810589) (lf 1117009268907638868) (lf 1810589) (lf 1810589)) (node (lf 139101174472891) (lf 96765009854512) (lf 139101174472891) (lf 139101174472891)) (node (lf 105784551419033653416149022) (lf 891800692518862880) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358887647)) (node (node (lf 1368227) (lf 9150395792063801491480) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 8707502788712033533960) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 8707755018878469062716) (lf 6912794663) (lf 6912794663)) (lf 3490073)))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 9150341751067296202780) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 8191075019440519381000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8120999977) (lf 8707755023276515573828) (lf 8120999977) (lf 8120999977))) (node (node (lf 113810124972175) (lf 3178861) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819226767) (lf 9150611973642008690728) (lf 12819226767) (lf 12819226767)) (node (lf 1513262256791076936) (lf 7231916388498450808846) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8657936465)) (node (node (lf 12416393353) (lf 1144021519011135528) (lf 12416393353) (lf 12416393353)) (node (lf 3825541145) (lf 135798813491208) (lf 3825541145) (lf 3825541145)) (node (lf 1117015867118911640) (lf 8191237158922709663770) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 17114833147)) (node (node (lf 87421577519247) (lf 1144040762276560998) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 1062952874139287612) (lf 8523341883) (lf 8523341883)) (node (lf 70925010313249) (lf 9445804910420125663264) (lf 70925010313249) (lf 70925010313249)) (lf 8658067521))) (node (node (node (lf 10134560903) (lf 3309885) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222793) (lf 7822320292945868685340) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 8707709954294892953608) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943843) (lf 9445804930211334963268) (lf 16040943843) (lf 16040943843))) (node (node (lf 11879456905) (lf 3539321) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783081) (lf 8486529189186280128556) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804051) (lf 8781532962685419290638) (lf 14832804051) (lf 14832804051)) (lf 2056439)) (node (node (lf 102815008776339) (lf 1144021519816441908) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819341499) (lf 84667764465690) (lf 12819341499) (lf 12819341499)) (node (lf 1810525) (lf 8707863086577828479002) (lf 1810525) (lf 1810525)) (lf 114852675792889672121417788)) (node (node (lf 53330676293663) (lf 1008893187614048286) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222010401) (lf 1112518863486812228) (lf 35738222010401) (lf 35738222010401)) (node (lf 7181475939) (lf 891809488611885104) (lf 7181475939) (lf 7181475939)) (lf 9482770506747171569856))) (node (node (node (lf 84122371432583) (lf 3162443) (lf 84122371432583) (lf 84122371432583)) (node (lf 128655344124076) (lf 9298185919634883772444) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925325) (lf 990866690986868744) (lf 1925325) (lf 1925325)) (node (lf 1135037413930598572) (lf 1062971565098647632) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12147990681) (lf 107215269789760) (lf 12147990681) (lf 12147990681)) (node (lf 1532083) (lf 9150593972437638709312) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248573974) (lf 9445723835731228196878) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 7852564533)) (node (node (lf 12684861595) (lf 1008916280780783688) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860061) (lf 1112519960582537248) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265136760400524181660) (lf 8117414157129253093408) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139104664395965)) (node (node (lf 123705863938193) (lf 1135012668878323776) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197728433) (lf 999920075568562268) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081079493) (lf 8781650074967428808752) (lf 134706081079493) (lf 134706081079493)) (lf 3293449))) (node (node (node (lf 13758734481) (lf 3178845) (lf 13758734481) (lf 13758734481)) (node (lf 15906250925) (lf 9371954882630858309662) (lf 15906250925) (lf 15906250925)) (node (lf 6376005711) (lf 6493947546356924235790) (lf 6376005711) (lf 6376005711)) (lf 1144045712696787118)) (node (node (lf 14429708439) (lf 900827138327379996) (lf 14429708439) (lf 14429708439)) (node (lf 1466535) (lf 9150620998433449492552) (lf 1466535) (lf 1466535)) (node (lf 16711868569) (lf 7231916395095520575514) (lf 16711868569) (lf 16711868569)) (lf 2040055)) (node (node (lf 18144022454287) (lf 1035945575126450262) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557138605) (lf 1062946276330856496) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 8781541979780278698016) (lf 140202699579551) (lf 140202699579551)) (lf 9445881521099734106334)) (node (node (lf 6778363945) (lf 6420178592157042720796) (lf 6778363945) (lf 6778363945)) (node (lf 1728707) (lf 6493947543058389352456) (lf 1728707) (lf 1728707)) (node (lf 1108016365720846502) (lf 999902477678149692) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244315))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 155653) (lf 155653)) (node (lf 10773348927599102148612) (lf 8412426952121298173980) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 11953868501719538221060) (lf 8117261021547782684680) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121016421) (lf 8707854098070271393852) (lf 8121016421) (lf 8121016421))) (node (node (lf 112161730035856) (lf 3342685) (lf 112161730035856) (lf 112161730035856)) (node (lf 11142328850567662002214) (lf 8265042157312772997160) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5302181903) (lf 8781343811501069385742) (lf 5302181903) (lf 5302181903)) (lf 7449976913)) (node (node (lf 31338296188937) (lf 1035935127282958366) (lf 31338296188937) (lf 31338296188937)) (node (lf 1368215) (lf 9298185957018279116896) (lf 1368215) (lf 1368215)) (node (lf 14295834777) (lf 8707655920994969059354) (lf 14295834777) (lf 14295834777)) (lf 13872528070710259515448)) (node (node (lf 52228882915343) (lf 1035951072684589152) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472861) (lf 1112519961656279088) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918370892693662) (lf 1071944679627030560) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 2105473))) (node (node (node (lf 73733) (lf 3522869) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 7084333436405832597532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 7231916385199915925512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8120770601) (lf 1062957271447371844) (lf 8120770601) (lf 8120770601))) (node (node (lf 927828394321764486) (lf 3359091) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8781505959783715618958) (lf 8264952087519248678956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8043744303020015894674) (lf 8707655914397899292686) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 663601)) (node (node (lf 12416393353) (lf 1026927928967725100) (lf 12416393353) (lf 12416393353)) (node (lf 16711622837) (lf 806229005224329230) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 8117459189826991996954) (lf 6376087579) (lf 6376087579)) (lf 17114816731)) (node (node (lf 122608365592719) (lf 711654512695427100) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575583) (lf 1153057306910392380) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490653) (lf 8191201142220318539824) (lf 141302345490653) (lf 141302345490653)) (lf 141304359002361))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 828759099802173576) (lf 9371846795140289593372) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512009) (lf 8117450172732132589576) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 1153030364848586822) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 8264979113515059462196) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443416773) (lf 8707754993589701623822) (lf 16443416773) (lf 16443416773)) (lf 1859763)) (node (node (lf 981886983952621714) (lf 900827140743299136) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16845856923) (lf 1112510064575086618) (lf 16845856923) (lf 16845856923)) (node (lf 53332555767837) (lf 7231916398394055458848) (lf 53332555767837) (lf 53332555767837)) (lf 141304224768189)) (node (node (lf 10625612834976808796184) (lf 1134999474738790440) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 96718788228421268288241712) (lf 135802974240838) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15772475619) (lf 9445624775231123537968) (lf 15772475619) (lf 15772475619)) (lf 3195139))) (node (node (node (lf 110512261177481) (lf 3178833) (lf 110512261177481) (lf 110512261177481)) (node (lf 7315267629) (lf 6420241643651337650206) (lf 7315267629) (lf 7315267629)) (node (lf 1925315) (lf 8191345235418162102280) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 1153052355081388112) (lf 1957999) (lf 1957999))) (node (node (lf 116560313385106) (lf 138551552508028) (lf 116560313385106) (lf 116560313385106)) (node (lf 12685090997) (lf 8265096218100487585864) (lf 12685090997) (lf 12685090997)) (node (lf 14430036119) (lf 9445804900524521013262) (lf 14430036119) (lf 14430036119)) (lf 16712114357)) (node (node (lf 1319069) (lf 1144024264971190283) (lf 1319069) (lf 1319069)) (node (lf 68723570810925) (lf 882803945067020336) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 7305793446681575456800) (lf 1826911) (lf 1826911)) (lf 9445872510601273245884)) (node (node (lf 123708011454609) (lf 1008922874427998292) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197630113) (lf 5682236760618164142088) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008066820260036) (lf 882808886426894396) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260687)))) (node (node (node (node (lf 286727) (lf 3293473) (lf 286727) (lf 286727)) (node (lf 3154452519) (lf 7084306414808068325404) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172896167502018) (lf 9445426594857286320136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843849) (lf 9445732868219250393148) (lf 843849) (lf 843849))) (node (node (lf 9961593097067773902854) (lf 3318163) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16040468655) (lf 9371846801737359360040) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 720654011073822734) (lf 14966972615) (lf 14966972615)) (lf 909361)) (node (node (lf 10805780631) (lf 878307491728326696) (lf 10805780631) (lf 10805780631)) (node (lf 4362543157) (lf 1112473779482869768) (lf 4362543157) (lf 4362543157)) (node (lf 16711950489) (lf 7305757414586021543962) (lf 16711950489) (lf 16711950489)) (lf 1153058410315284664)) (node (node (lf 88521357615247) (lf 1144037463741677664) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697964) (lf 1112496872717058108) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329693) (lf 8781641058972081029152) (lf 70925010329693) (lf 70925010329693)) (lf 8658083961))) (node (node (node (lf 1006706695) (lf 3522871) (lf 1006706695) (lf 1006706695)) (node (lf 3825606697) (lf 9297969746852769595420) (lf 3825606697) (lf 3825606697)) (node (lf 44535120453701) (lf 8707655911099364409352) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742819) (lf 8707854102468317904964) (lf 7315742819) (lf 7315742819))) (node (node (lf 9731956873) (lf 3539315) (lf 9731956873) (lf 9731956873)) (node (lf 3288719401) (lf 9297996777246626889772) (lf 3288719401) (lf 3288719401)) (node (lf 12544308438262509879364) (lf 846754800640425998) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1007699)) (node (node (lf 85232590957989897477251082) (lf 1116999921649516590) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416524441) (lf 1062947927880466446) (lf 12416524441) (lf 12416524441)) (node (lf 14832853147) (lf 999883785980477466) (lf 14832853147) (lf 14832853147)) (lf 2072701)) (node (node (lf 8191210140627843104910) (lf 1008892088102420508) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 107764152664132) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490593) (lf 7305793455477668479024) (lf 141302345490593) (lf 141302345490593)) (lf 141304358969537))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 12550774947) (lf 9150548916650155622428) (lf 12550774947) (lf 12550774947)) (node (lf 876623) (lf 9445615746041636225032) (lf 876623) (lf 876623)) (node (lf 8389501029) (lf 8781713137456840015942) (lf 8389501029) (lf 8389501029))) (node (node (lf 1269907) (lf 3359103) (lf 1269907) (lf 1269907)) (node (lf 864788446912544912) (lf 9371846808334429126708) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16443482325) (lf 999877188910710798) (lf 16443482325) (lf 16443482325)) (lf 8121131109)) (node (node (lf 51131384569883) (lf 1026927930309902400) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026797) (lf 1112497970349654048) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441861148) (lf 8191147090228696973344) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224719069)) (node (node (lf 88521357631633) (lf 864786795630952494) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115691421873) (lf 120958292295760) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806341) (lf 1071953475720052784) (lf 6778806341) (lf 6778806341)) (lf 3514795))) (node (node (node (lf 900812294115631238) (lf 3342673) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1450157) (lf 9297933719155262193694) (lf 1450157) (lf 1450157)) (node (lf 15906480325) (lf 8707863076682223829000) (lf 15906480325) (lf 15906480325)) (node (lf 8523735087) (lf 8781713149551467921500) (lf 8523735087) (lf 8523735087))) (node (node (lf 2080579607) (lf 900827138058944536) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 9371909869724328706120) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868629) (lf 720660608143589402) (lf 16711868629) (lf 16711868629)) (lf 16443547861)) (node (node (lf 14832378013) (lf 1008922877850550356) (lf 14832378013) (lf 14832378013)) (node (lf 106115557187765) (lf 1112497971423395888) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701855) (lf 8707745996286051516448) (lf 69825498701855) (lf 69825498701855)) (lf 141304358985967)) (node (node (lf 8265006124671624741008) (lf 6346391613663047041048) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933595480224) (lf 639585919246123016) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913024071) (lf 891816085681651772) (lf 6913024071) (lf 6913024071)) (lf 3375385)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745435815) (lf 8264898035527627112476) (lf 11745435815) (lf 11745435815)) (node (lf 1026937276964839618) (lf 7305631303900850290696) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 827465) (lf 891820483728162884) (lf 827465) (lf 827465))) (node (node (lf 87420906365063) (lf 3490145) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221903) (lf 8412724196293774934056) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972559) (lf 8781370833098833657870) (lf 14966972559) (lf 14966972559)) (lf 1056877)) (node (node (lf 10805780617) (lf 1035935127954047016) (lf 10805780617) (lf 10805780617)) (node (lf 4362543145) (lf 891787500996575240) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867253227672) (lf 9445579727140221845530) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 8523833451)) (node (node (lf 105014166282383) (lf 1144039662764933220) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523358271) (lf 135802303152188) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329633) (lf 9445732852826087604256) (lf 70925010329633) (lf 70925010329633)) (lf 70927023611969))) (node (node (node (lf 2617368583) (lf 3522875) (lf 2617368583) (lf 2617368583)) (node (lf 335881) (lf 8265006121918684200988) (lf 335881) (lf 335881)) (node (lf 44535120453641) (lf 846751502105542664) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726115) (lf 8781650085962545086532) (lf 15906726115) (lf 15906726115))) (node (node (lf 97316511015049) (lf 3424633) (lf 97316511015049) (lf 97316511015049)) (node (lf 11215908654132681343016) (lf 8412616112101741101100) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832804051) (lf 882783597659455502) (lf 14832804051) (lf 14832804051)) (lf 2007267)) (node (node (lf 102815008792731) (lf 900827139937992756) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638710399003) (lf 846775146571595802) (lf 34638710399003) (lf 34638710399003)) (node (lf 14698569883) (lf 8191345245313766752282) (lf 14698569883) (lf 14698569883)) (lf 68726792364093)) (node (node (lf 18144022470681) (lf 783713206245113886) (lf 18144022470681) (lf 18144022470681)) (node (lf 1581121) (lf 1112510067393658948) (lf 1581121) (lf 1581121)) (node (lf 17248821409) (lf 8707746005082144538672) (lf 17248821409) (lf 17248821409)) (lf 141303956119745))) (node (node (node (lf 9740205152082650513412) (lf 3211591) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15772115119) (lf 9298167905236374257692) (lf 15772115119) (lf 15772115119)) (node (lf 1695949) (lf 8707754990291166740488) (lf 1695949) (lf 1695949)) (node (lf 139104127639781) (lf 1062970465587003472) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (node (lf 417827) (lf 9298167921729048674362) (lf 417827) (lf 417827)) (node (lf 52232641372183) (lf 8191345238716696985614) (lf 52232641372183) (lf 52232641372183)) (lf 8389566549)) (node (node (lf 103914654638235) (lf 1144021520621748288) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504349) (lf 135800424103968) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218653) (lf 7231970441589584003104) (lf 139103322218653) (lf 139103322218653)) (lf 141304224522429)) (node (node (lf 88521223381137) (lf 954862086713409588) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197744817) (lf 130853897093200) (lf 141300197744817) (lf 141300197744817)) (node (lf 827461) (lf 8781641067768174051376) (lf 827461) (lf 827461)) (lf 3211529))) (node (node (node (lf 221195) (lf 3359063) (lf 221195) (lf 221195)) (node (lf 1941677) (lf 8265042151815214858270) (lf 1941677) (lf 1941677)) (node (lf 1941709) (lf 9445795890026731372552) (lf 1941709) (lf 1941709)) (lf 1144045712696983758)) (node (node (lf 10671546515) (lf 1135014318682636312) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 9150611991234194735176) (lf 1515671) (lf 1515671)) (node (lf 15101255833) (lf 8781370839695903424538) (lf 15101255833) (lf 15101255833)) (lf 1040503)) (node (node (lf 14832607389) (lf 1135023667417153620) (lf 14832607389) (lf 14832607389)) (node (lf 139100906021045) (lf 135801497845808) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664121374) (lf 8117459193125526880288) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358756543)) (node (node (lf 1859747) (lf 9371846792941266337816) (lf 1859747) (lf 1859747)) (node (lf 581699) (lf 8781289765007005958152) (lf 581699) (lf 581699)) (node (lf 131407143526599) (lf 8781541995173441486908) (lf 131407143526599) (lf 131407143526599)) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 9297915703657241051164) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 8707583853505326350344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778593321) (lf 8781541999571487998020) (lf 6778593321) (lf 6778593321))) (node (node (lf 113811198713999) (lf 3195245) (lf 113811198713999) (lf 113811198713999)) (node (lf 16040583343) (lf 9150620980841263448104) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 7305703364793423233038) (lf 5839167571) (lf 5839167571)) (lf 8657936433)) (node (node (lf 1253513) (lf 878300894926897196) (lf 1253513) (lf 1253513)) (node (lf 8120639513) (lf 990890333439754248) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 8707745992987516633114) (lf 1794139) (lf 1794139)) (lf 16980599019)) (node (node (lf 122606218076311) (lf 1135043458626453624) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228243487) (lf 1112518862949941308) (lf 4228243487) (lf 4228243487)) (node (lf 70925010214945) (lf 7231970450385677025328) (lf 70925010214945) (lf 70925010214945)) (lf 70926889394241))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 828759099802173576) (lf 8265042150715703230492) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 4899512329) (lf 8781496930589865377800) (lf 4899512329) (lf 4899512329)) (node (lf 16846282987) (lf 990900775847329862) (lf 16846282987) (lf 16846282987))) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (node (lf 97318524493969) (lf 9150611975841031946284) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916741) (lf 9445615749340171108366) (lf 14295916741) (lf 14295916741)) (lf 2023651)) (node (node (lf 120409073901723) (lf 878307492936286266) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107355) (lf 98416626106394) (lf 12685107355) (lf 12685107355)) (node (lf 53332555817045) (lf 8781650062872800903194) (lf 53332555817045) (lf 53332555817045)) (lf 114852565098911132447113276)) (node (node (lf 35736342732825) (lf 1026907586123563038) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221944865) (lf 1071964470836232243) (lf 35738221944865) (lf 35738221944865)) (node (lf 7181492323) (lf 8117459201921619902512) (lf 7181492323) (lf 7181492323)) (lf 1157564759124213952))) (node (node (node (lf 92918464454791) (lf 3195211) (lf 92918464454791) (lf 92918464454791)) (node (lf 128655344107682) (lf 9150620974244193681436) (lf 128655344107682) (lf 128655344107682)) (node (lf 1695939) (lf 999873890375827464) (lf 1695939) (lf 1695939)) (node (lf 1067481769849749676) (lf 1071978764487606352) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14295670937) (lf 109964250185800) (lf 14295670937) (lf 14295670937)) (node (lf 1466531) (lf 9298167925027583557696) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 8707863079980758712334) (lf 14967038163) (lf 14967038163)) (lf 7852433461)) (node (node (lf 14832345243) (lf 1026930679290298440) (lf 14832345243) (lf 14832345243)) (node (lf 35738221977645) (lf 846773490995847216) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811344028) (lf 8191201133424225517600) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513900345131196)) (node (node (lf 123708011454621) (lf 1008916277358231624) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728417) (lf 1062970470351863900) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099008066820260036) (lf 9445732861622180626480) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3326217))) (node (node (node (lf 13758734493) (lf 3195229) (lf 13758734493) (lf 13758734493)) (node (lf 15906349229) (lf 7379472340983537303592) (lf 15906349229) (lf 15906349229)) (node (lf 7449747535) (lf 6936669404126758780942) (lf 7449747535) (lf 7449747535)) (lf 1144045712428351662)) (node (node (lf 14429642887) (lf 878300893987373086) (lf 14429642887) (lf 14429642887)) (node (lf 1466519) (lf 9371981927318366765128) (lf 1466519) (lf 1466519)) (node (lf 15101239497) (lf 7305703371390492999706) (lf 15101239497) (lf 15101239497)) (lf 2089207)) (node (node (lf 52229017165851) (lf 1117010368419266646) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557138589) (lf 1062947930162167856) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194702) (lf 9445624766435030515744) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881521099734106302)) (node (node (lf 6778429481) (lf 6641539521041959993372) (lf 6778429481) (lf 6778429481)) (node (lf 1859779) (lf 6936669400828223897608) (lf 1859779) (lf 1859779)) (node (lf 1108012517094375590) (lf 1062952873400860732) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3277083))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 286725) (lf 286725)) (node (lf 10773348927599370584068) (lf 9150296715071022415900) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 11953940559313576148996) (lf 8191047997842755108872) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040457) (lf 8781641074365243818044) (lf 6913040457) (lf 6913040457))) (node (node (lf 13691617436) (lf 3162463) (lf 13691617436) (lf 13691617436)) (node (lf 11879702695) (lf 8412616109902717845544) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 6493974567954688507918) (lf 7449862223) (lf 7449862223)) (lf 7449976881)) (node (node (lf 1261038684137005078) (lf 1144021518340046878) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 2023591) (lf 9372063005305799114848) (lf 2023591) (lf 2023591)) (node (lf 16711852185) (lf 8781442897289941483546) (lf 16711852185) (lf 16711852185)) (lf 17249018101)) (node (node (lf 52228882882575) (lf 1117015865977405536) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905971885) (lf 1153019922709741616) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371950412022486253726) (lf 1153009474127659040) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 8658083965))) (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 7084360458003596869660) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 792708306576998408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196221107966115880) (lf 1071964470836330564) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 927837190414786694) (lf 3391859) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1450033) (lf 9297969755648862617644) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9445525677347623534606) (lf 1744981) (lf 1744981)) (lf 8657707057)) (node (node (lf 1269787) (lf 1135014320024813612) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 1112477078420455438) (lf 12953526441) (lf 12953526441)) (node (lf 14967087323) (lf 8707755000186771390490) (lf 14967087323) (lf 14967087323)) (lf 17114816699)) (node (node (lf 7010483411371519295630) (lf 756690508969213980) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114341567) (lf 891820483057057843) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212065) (lf 8707709976285125509168) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002337))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 101166882300040) (lf 8412670146501176623132) (lf 101166882300040) (lf 101166882300040)) (node (lf 13490495625) (lf 8191237149027105013768) (lf 13490495625) (lf 13490495625)) (node (lf 7315742821) (lf 8707854103567829532742) (lf 7315742821) (lf 7315742821))) (node (node (lf 5570256915) (lf 3441021) (lf 5570256915) (lf 5570256915)) (node (lf 106114751733905) (lf 7379562419573154644020) (lf 106114751733905) (lf 106114751733905)) (node (lf 1745093) (lf 8781541969884674048014) (lf 1745093) (lf 1745093)) (lf 9224480056518695862450)) (node (node (lf 1286173) (lf 954870336271843392) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 1062947928685772826) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 7305703374689027883040) (lf 68725987057693) (lf 68725987057693)) (lf 139105067180253)) (node (node (lf 10625756950164884652056) (lf 864785696119324716) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228421268288241696) (lf 999907980940656710) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15504007331) (lf 990888681219424304) (lf 15504007331) (lf 15504007331)) (lf 3227907))) (node (node (node (lf 110512261243017) (lf 3211601) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477755949) (lf 7084324430306089467934) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925339) (lf 8707854069482969071624) (lf 1925339) (lf 1925339)) (node (lf 7449960495) (lf 8707863122861712195676) (lf 7449960495) (lf 7449960495))) (node (node (lf 116560313417874) (lf 878287699444989976) (lf 116560313417874) (lf 116560313417874)) (node (lf 1098981675520925874) (lf 8412670170690432434248) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 122609976631495) (lf 6493974574551758274586) (lf 122609976631495) (lf 122609976631495)) (lf 16980549861)) (node (node (lf 12684894365) (lf 1144024264971190339) (lf 12684894365) (lf 12684894365)) (node (lf 68723570810909) (lf 891809487940640816) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690034719) (lf 882793493264105504) (lf 53332690034719) (lf 53332690034719)) (lf 2089087)) (node (node (lf 7084274890716363292816) (lf 1026943870007279712) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 7121298999747529801888) (lf 5903597689503081414664) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 134156258156740) (lf 8117450201319434911804) (lf 134156258156740) (lf 134156258156740)) (lf 3293455)))) (node (node (node (node (lf 548871) (lf 3326241) (lf 548871) (lf 548871)) (node (lf 6912548903) (lf 7379454319987958022172) (lf 6912548903) (lf 6912548903)) (node (lf 954875284611965122) (lf 6493974564656153624584) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 843817) (lf 8781713131959281877052) (lf 843817) (lf 843817))) (node (node (lf 9961593105863866925062) (lf 3342687) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524477583) (lf 8265096200508301541416) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714439) (lf 8117288046444081840142) (lf 16040714439) (lf 16040714439)) (lf 8657952849)) (node (node (lf 10268893321) (lf 900827139132686376) (lf 10268893321) (lf 10268893321)) (node (lf 3825639465) (lf 1112477078017802248) (lf 3825639465) (lf 3825639465)) (node (lf 16711753881) (lf 846761397710192666) (lf 16711753881) (lf 16711753881)) (lf 2056315)) (node (node (lf 122606352326811) (lf 1035953271707844708) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592315) (lf 103359462211635) (lf 4362592315) (lf 4362592315)) (node (lf 53332690051105) (lf 9445723845626832846880) (lf 53332690051105) (lf 53332690051105)) (lf 70927023808577))) (node (node (node (lf 2617319431) (lf 3359035) (lf 2617319431) (lf 2617319431)) (node (lf 3288670217) (lf 8264979100320919928860) (lf 3288670217) (lf 3288670217)) (node (lf 4899528773) (lf 8781442887394336833544) (lf 4899528773) (lf 4899528773)) (node (lf 8255283307) (lf 8781641078763290329156) (lf 8255283307) (lf 8255283307))) (node (node (lf 10805715087) (lf 3252619) (lf 10805715087) (lf 10805715087)) (node (lf 4362477615) (lf 8265006130714777223212) (lf 4362477615) (lf 4362477615)) (node (lf 1531287651155091538) (lf 8191201123528620867598) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 111830139851395718072385586)) (node (node (lf 85232590957988797898440714) (lf 1144021519413788718) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622825) (lf 792718200235491354) (lf 16711622825) (lf 16711622825)) (node (lf 14967070931) (lf 1062934181703188506) (lf 14967070931) (lf 14967070931)) (lf 70926889492573)) (node (node (lf 8191210140627843072142) (lf 1026906486611935260) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 135802840023108) (lf 12819226783) (lf 12819226783)) (node (lf 17248821469) (lf 882802289357127728) (lf 17248821469) (lf 17248821469)) (lf 141304224751841))) (node (node (node (lf 40134926082057) (lf 3293509) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772000419) (lf 9371909845535072895004) (lf 15772000419) (lf 15772000419)) (node (lf 647179) (lf 891787498379329544) (lf 647179) (lf 647179)) (node (lf 7315693613) (lf 9445795924111591833670) (lf 7315693613) (lf 7315693613))) (node (node (lf 1728659) (lf 3383707) (lf 1728659) (lf 1728659)) (node (lf 864788446912512144) (lf 9298167918430513791028) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16443416773) (lf 1062927584633421838) (lf 16443416773) (lf 16443416773)) (lf 8121131093)) (node (node (lf 51131384602653) (lf 1035935129564659776) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026781) (lf 87966299349024) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788973043740) (lf 8707655924293503942688) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224719037)) (node (node (lf 106113677910173) (lf 837768496401563700) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691421857) (lf 135804450734160) (lf 106115691421857) (lf 106115691421857)) (node (lf 7852630117) (lf 1153018270220681264) (lf 7852630117) (lf 7852630117)) (lf 3547567))) (node (node (node (lf 900812294652502150) (lf 3375445) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 15906250925) (lf 9371720695450234617886) (lf 15906250925) (lf 15906250925)) (node (lf 1679557) (lf 8781650052977196253192) (lf 1679557) (lf 1679557)) (node (lf 140203773485231) (lf 9445795936206219739228) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838675991) (lf 1008913529116033048) (lf 5838675991) (lf 5838675991)) (node (lf 1515699) (lf 9298167929425630068808) (lf 1515699) (lf 1515699)) (node (lf 14430150809) (lf 8117288053041151606810) (lf 14430150809) (lf 14430150809)) (lf 16443547829)) (node (node (lf 121508719763613) (lf 1026937276360065108) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187757) (lf 96762392371248) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364418591) (lf 8781532972581023940640) (lf 69825364418591) (lf 69825364418591)) (lf 141304358985951)) (node (node (lf 8265006124671490523280) (lf 7084261376612771282968) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9445602264933327044768) (lf 8117206978352254140424) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449927751) (lf 8117459208518689669180) (lf 7449927751) (lf 7449927751)) (lf 3408153)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 11342766215) (lf 8412471988117571960860) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 720650712538939400) (lf 1630279) (lf 1630279)) (node (lf 827433) (lf 8117459212916736180292) (lf 827433) (lf 827433))) (node (node (lf 96216999387271) (lf 3514795) (lf 96216999387271) (lf 96216999387271)) (node (lf 11745419407) (lf 9298167911833444024360) (lf 11745419407) (lf 11745419407)) (node (lf 16040714383) (lf 9445453619753585475598) (lf 16040714383) (lf 16040714383)) (lf 893009)) (node (node (lf 12416458905) (lf 1116999921246863400) (lf 12416458905) (lf 12416458905)) (node (lf 4362543129) (lf 1112497968739041288) (lf 4362543129) (lf 4362543129)) (node (lf 1117010369560772760) (lf 882790194729222170) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 8523833403)) (node (node (lf 122606352326799) (lf 1117019164512288870) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341807) (lf 1062952873400696883) (lf 4228341807) (lf 4228341807)) (node (lf 70925010313297) (lf 8781713116566119088160) (lf 70925010313297) (lf 70925010313297)) (lf 8658067577))) (node (node (node (lf 4764852231) (lf 3178813) (lf 4764852231) (lf 4764852231)) (node (lf 3288670217) (lf 8412580074508629049372) (lf 3288670217) (lf 3288670217)) (node (lf 4899528713) (lf 8117414143935113560072) (lf 4899528713) (lf 4899528713)) (node (lf 16846266603) (lf 8781713136357328388164) (lf 16846266603) (lf 16846266603))) (node (node (lf 97317584773263) (lf 3449251) (lf 97317584773263) (lf 97317584773263)) (node (lf 97318524526761) (lf 9150485875051465343020) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916741) (lf 8117450176030667472910) (lf 14295916741) (lf 14295916741)) (lf 2007251)) (node (node (lf 102814874558611) (lf 1008913530995081268) (lf 102814874558611) (lf 102814874558611)) (node (lf 11585104751533025091634) (lf 882803943590625306) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846119067) (lf 8707854079378573721626) (lf 16846119067) (lf 16846119067)) (lf 114852675792889672658419772)) (node (node (lf 35736342749209) (lf 810734804009386014) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356162593) (lf 1112511166905303108) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564941984) (lf 8781532981377116962864) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1157564759124410592))) (node (node (node (lf 9740205152083657170950) (lf 3227975) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 102266259734690) (lf 9371954881531346681884) (lf 102266259734690) (lf 102266259734690)) (node (lf 1679555) (lf 8781541966586139164680) (lf 1679555) (lf 1679555)) (node (lf 139104127590573) (lf 1071977664975962192) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147957907) (lf 107213659177000) (lf 12147957907) (lf 12147957907)) (node (lf 417811) (lf 9298059838636526469184) (lf 417811) (lf 417811)) (node (lf 12618104422856248672278) (lf 8707854072781503954958) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389566517)) (node (node (lf 121506840682651) (lf 954873085252239432) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860085) (lf 1112510064977739808) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053717661) (lf 7305757417884556427296) (lf 139103053717661) (lf 139103053717661)) (lf 139104664527069)) (node (node (lf 106113677893785) (lf 1116991673299042356) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744801) (lf 140749501890640) (lf 141300197744801) (lf 141300197744801)) (node (lf 7315693637) (lf 9445723854422925869104) (lf 7315693637) (lf 7315693637)) (lf 3227913))) (node (node (node (lf 11611119761) (lf 3408215) (lf 11611119761) (lf 11611119761)) (node (lf 12685025453) (lf 8412616104405159706654) (lf 12685025453) (lf 12685025453)) (node (lf 1695823) (lf 9445804897225986129928) (lf 1695823) (lf 1695823)) (lf 1144045712696983726)) (node (node (lf 14429642899) (lf 1144021517937393688) (lf 14429642899) (lf 14429642899)) (node (lf 2023609) (lf 9298185943824139583560) (lf 2023609) (lf 2023609)) (node (lf 16711868617) (lf 9445453626350655242266) (lf 16711868617) (lf 16711868617)) (lf 974951)) (node (node (lf 14832607389) (lf 1144030866671910996) (lf 14832607389) (lf 14832607389)) (node (lf 139100906021037) (lf 990890336124108848) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862815) (lf 8191246169420499304480) (lf 140202833862815) (lf 140202833862815)) (lf 140204578824415)) (node (node (lf 6778331171) (lf 6198817663272125448220) (lf 6778331171) (lf 6778331171)) (node (lf 1614019) (lf 9445372551661757775880) (lf 1614019) (lf 1614019)) (node (lf 131407143297191) (lf 9445624781828193304636) (lf 131407143297191) (lf 131407143297191)) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 11745419399) (lf 7084324429206577840156) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 8781370829800298774536) (lf 127008023060679) (lf 127008023060679)) (node (lf 991305) (lf 9445624786226239815748) (lf 991305) (lf 991305))) (node (node (lf 96217938911367) (lf 3244397) (lf 96217938911367) (lf 96217938911367)) (node (lf 16040452239) (lf 7084333445201925619756) (lf 16040452239) (lf 16040452239)) (node (lf 5704933395) (lf 792711605111881742) (lf 5704933395) (lf 5704933395)) (lf 7315529777)) (node (node (lf 1515673) (lf 878304193461829676) (lf 1515673) (lf 1515673)) (node (lf 12953526453) (lf 1062947927477813256) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 8781532969282489057306) (lf 6376104027) (lf 6376104027)) (lf 16980599003)) (node (node (lf 122606218076303) (lf 1144050657881211000) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 1153024867290284083) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450695200) (lf 7305757426680649449520) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658034785))) (node (node (node (lf 13355786375) (lf 3375425) (lf 13355786375) (lf 13355786375)) (node (lf 101166882300070) (lf 8412616103305648078876) (lf 101166882300070) (lf 101166882300070)) (node (lf 5436416009) (lf 9445579717244617195528) (lf 5436416009) (lf 5436416009)) (node (lf 1958123) (lf 999907975236288582) (lf 1958123) (lf 1958123))) (node (node (lf 97317584773257) (lf 3219847) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751783057) (lf 9150620983040286703660) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832804037) (lf 891790796914212878) (lf 14832804037) (lf 14832804037)) (lf 2056419)) (node (node (lf 837756402579759250) (lf 900827140340645946) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845873339) (lf 84670381948954) (lf 16845873339) (lf 16845873339)) (node (lf 68725718605909) (lf 8781713113267584204826) (lf 68725718605909) (lf 68725718605909)) (lf 114852675792886373586534460)) (node (node (lf 53328528777241) (lf 1134993977180651550) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862567473) (lf 1071964475467087940) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504023779) (lf 8191246178216592326704) (lf 15504023779) (lf 15504023779)) (lf 1157564758855778496))) (node (node (node (lf 110510650499207) (lf 3244363) (lf 110510650499207) (lf 110510650499207)) (node (lf 128655344124066) (lf 9298275991627431346204) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794255) (lf 1062924286098538504) (lf 1794255) (lf 1794255)) (node (lf 1135037413930401964) (lf 1153043558988234832) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14295670941) (lf 125357412974692) (lf 14295670941) (lf 14295670941)) (node (lf 1466515) (lf 9371954901322555981888) (lf 1466515) (lf 1466515)) (node (lf 14430134471) (lf 8781650056275731136526) (lf 14430134471) (lf 14430134471)) (lf 16980582645)) (node (node (lf 12684861595) (lf 1035937878545055816) (lf 12684861595) (lf 12684861595)) (node (lf 35738221977629) (lf 846775148047990832) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811278492) (lf 8707709967489032486944) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445872513900345000124)) (node (node (lf 106113677861009) (lf 1026930675867746376) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115288670369) (lf 1112518865097424988) (lf 106115288670369) (lf 106115288670369)) (node (lf 134156258156770) (lf 8781713125362212110384) (lf 134156258156770) (lf 134156258156770)) (lf 3162383))) (node (node (node (lf 11544002704) (lf 3244381) (lf 11544002704) (lf 11544002704)) (node (lf 1433647) (lf 8412490009113151242280) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 7231817309306648477710) (lf 5436465167) (lf 5436465167)) (lf 9372022478413690945710)) (node (node (lf 7895918115861830975622) (lf 900827138461597726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 9372081006510169096264) (lf 1564839) (lf 1564839)) (node (lf 16711950549) (lf 792718202181648410) (lf 16711950549) (lf 16711950549)) (lf 2023655)) (node (node (lf 18144022421519) (lf 1135024766928781398) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472885) (lf 1062946277069520944) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 990879885126402080) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099733975230)) (node (node (lf 10773132750418941853700) (lf 7084261378811794538524) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 1613893) (lf 7231817306008113594376) (lf 1613893) (lf 1613893)) (node (lf 1108016365720617126) (lf 1071960072789819452) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3293467))))) (node (node (node (node (node (lf 90119) (lf 3244321) (lf 90119) (lf 90119)) (node (lf 10773348927599370633220) (lf 9297870667660967264284) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 11953940565910645915652) (lf 8707556831907562078216) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6913040425) (lf 9445723861019995635772) (lf 6913040425) (lf 6913040425))) (node (node (lf 1171471) (lf 3211615) (lf 1171471) (lf 1171471)) (node (lf 12819243183) (lf 8486403086197690269736) (lf 12819243183) (lf 12819243183)) (node (lf 6375989263) (lf 7231844330904412749838) (lf 6375989263) (lf 6375989263)) (lf 1056879)) (node (node (lf 1261038683667218440) (lf 878297596123529256) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2023575) (lf 9150621013826612281444) (lf 2023575) (lf 2023575)) (node (lf 16711950537) (lf 9445525683944693301274) (lf 16711950537) (lf 16711950537)) (lf 16712114361)) (node (node (lf 52231030431759) (lf 1135030264486920288) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100905971869) (lf 1153057306105086000) (lf 139100905971869) (lf 139100905971869)) (node (lf 1843297) (lf 8191345248612301635616) (lf 1843297) (lf 1843297)) (lf 70927023841377))) (node (node (node (lf 565253) (lf 3408183) (lf 565253) (lf 565253)) (node (lf 2751782921) (lf 7379508363183486566428) (lf 2751782921) (lf 2751782921)) (node (lf 8486466157489704943750) (lf 8117360100739585015816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1153029265336959044) (lf 1925227) (lf 1925227))) (node (node (lf 927837191354318991) (lf 3424627) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 35737416622125) (lf 7084387488397454164012) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995625029) (lf 7231970431693979353102) (lf 51132995625029) (lf 51132995625029)) (lf 1007733)) (node (node (lf 32437673631771) (lf 900827139535339566) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 806241099852414990) (lf 12953526425) (lf 12953526425)) (node (lf 14832853203) (lf 8781541976481743814682) (lf 14832853203) (lf 14832853203)) (lf 16846119099)) (node (node (lf 8191075032088930599054) (lf 810733704497758236) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 891820490371940420) (lf 12819325103) (lf 12819325103)) (node (lf 17248821471) (lf 8781496952580097933360) (lf 17248821471) (lf 17248821471)) (lf 141304359002305))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 11745468579) (lf 9150539909450900865052) (lf 11745468579) (lf 11745468579)) (node (lf 110514207752328) (lf 8707745983091911983112) (lf 110514207752328) (lf 110514207752328)) (node (lf 8389501035) (lf 8781641079862801956934) (lf 8389501035) (lf 8389501035))) (node (node (lf 10109185075051814371347) (lf 3506557) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 864788446912544936) (lf 8265006135112823734324) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 2007253) (lf 9445624756539425865742) (lf 2007253) (lf 2007253)) (lf 2007157)) (node (node (lf 33537319477275) (lf 963877535526600768) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 806241101060374560) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 792721500716531744) (lf 68725718556701) (lf 68725718556701)) (lf 139105067180221)) (node (node (lf 10625756967207516225564) (lf 1026915282704957484) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228421268288176160) (lf 1062958375723958342) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8634112179769926238370) (lf 999895880608383024) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3318163))) (node (node (node (lf 756688309946753158) (lf 3244369) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7315365933) (lf 8264916051025648255006) (lf 7315365933) (lf 7315365933)) (node (lf 1053962173398220994) (lf 8781641045777941495816) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8523735143) (lf 8781650099156684619868) (lf 8523735143) (lf 8523735143))) (node (node (lf 116560313417880) (lf 878294296514854936) (lf 116560313417880) (lf 116560313417880)) (node (lf 516153) (lf 9298113886230101524552) (lf 516153) (lf 516153)) (node (lf 122609976631447) (lf 7231844337501482516506) (lf 122609976631447) (lf 122609976631447)) (lf 16980549845)) (node (node (lf 14832378013) (lf 1144024269602144328) (lf 14832378013) (lf 14832378013)) (node (lf 95509714830349899919622172) (lf 891811144321777712) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825498701911) (lf 8117450185926272122912) (lf 69825498701911) (lf 69825498701911)) (lf 70927023726687)) (node (node (lf 8264866511433774596240) (lf 1144037460319125600) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9445602264933595545776) (lf 6936615357632695353352) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 8707746011679214305340) (lf 1892455) (lf 1892455)) (lf 3326223)))) (node (node (node (node (lf 286739) (lf 3178789) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 7822176177757792567324) (lf 6912598055) (lf 6912598055)) (node (lf 1026932878649893058) (lf 6936696422425988169736) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8121016393) (lf 9445795918614033694780) (lf 8121016393) (lf 8121016393))) (node (node (lf 9961593105864873598986) (lf 3375457) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131403519221927) (lf 9298113868637915480104) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 8191075022739054264334) (lf 13893165199) (lf 13893165199)) (lf 8657952817)) (node (node (lf 1253527) (lf 963877533915988008) (lf 1253527) (lf 1253527)) (node (lf 3825639449) (lf 806241099449761800) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253227720) (lf 8191201130125690634266) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 8389615723)) (node (node (lf 88521357582479) (lf 1117018065000661092) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592303) (lf 103366106153020) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329681) (lf 8707863089876363362336) (lf 70925010329681) (lf 70925010329681)) (lf 8658083937))) (node (node (node (lf 4764803079) (lf 3391803) (lf 4764803079) (lf 4764803079)) (node (lf 401449) (lf 9297996768450533867548) (lf 401449) (lf 401449)) (node (lf 40136939708425) (lf 9445525674049088651272) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960547) (lf 9445723865418042146884) (lf 7449960547) (lf 7449960547))) (node (node (lf 11879456911) (lf 3375481) (lf 11879456911) (lf 11879456911)) (node (lf 4362477613) (lf 8412580083304722071596) (lf 4362477613) (lf 4362477613)) (node (lf 1531287650685304900) (lf 8707709957593427836942) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 2023669)) (node (node (lf 85232590957989897410068490) (lf 878304193998700596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622809) (lf 806241100657721370) (lf 16711622809) (lf 16711622809)) (node (lf 16846151899) (lf 1071941381092147226) (lf 16846151899) (lf 16846151899)) (lf 70926889492541)) (node (node (lf 8191210140077751713934) (lf 756691608480841758) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 990899676335603763) (lf 17114325167) (lf 17114325167)) (node (lf 15101304993) (lf 8117450194722365145136) (lf 15101304993) (lf 15101304993)) (lf 141304224751809))) (node (node (node (lf 9740061028098481635332) (lf 3342661) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772115117) (lf 8412724189696705167388) (lf 15772115117) (lf 15772115117)) (node (lf 876635) (lf 8117459179931387346952) (lf 876635) (lf 876635)) (node (lf 8389500973) (lf 9445804931310846591046) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (node (lf 434227) (lf 8265006138411358617658) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 1071934784022380558) (lf 1761367) (lf 1761367)) (lf 8121131061)) (node (node (lf 10805813403) (lf 1116999922857476160) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311931) (lf 98417028759584) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 8781442900588476366880) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224653533)) (node (node (lf 106113677910169) (lf 864790094165835828) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744829) (lf 129754385449040) (lf 141300197744829) (lf 141300197744829)) (node (lf 7315693637) (lf 8191345257408394657840) (lf 7315693637) (lf 7315693637)) (lf 3383707))) (node (node (node (lf 900812294652559497) (lf 3391829) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1548461) (lf 7379508364282998194206) (lf 1548461) (lf 1548461)) (node (lf 15906611405) (lf 9445732839631948070920) (lf 15906611405) (lf 15906611405)) (node (lf 140203773452463) (lf 9445795937305731367006) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838725143) (lf 1035935126880305176) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 9371954905720602493000) (lf 1564857) (lf 1564857)) (node (lf 15101255881) (lf 8191075029336124031002) (lf 15101255881) (lf 15101255881)) (lf 16443416757)) (node (node (lf 1548445) (lf 1035944475614822484) (lf 1548445) (lf 1548445)) (node (lf 106115557187741) (lf 98418102501424) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424664186958) (lf 9445615759235775758368) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358985919)) (node (node (lf 1335331) (lf 7379508360984463310872) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 8190993954647226564616) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449927719) (lf 8191246184813662093372) (lf 7449927719) (lf 7449927719)) (lf 3424537)))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 8486258964412544385052) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 8117288043145546956808) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121000009) (lf 8191246189211708604484) (lf 8121000009) (lf 8121000009))) (node (node (lf 96217938927759) (lf 3309929) (lf 96217938927759) (lf 96217938927759)) (node (lf 16040452263) (lf 8486529186987256873000) (lf 16040452263) (lf 16040452263)) (node (lf 6510223433) (lf 6936768483318561112078) (lf 6510223433) (lf 6510223433)) (lf 892977)) (node (node (lf 1319065) (lf 1135014319756378152) (lf 1319065) (lf 1319065)) (node (lf 8120705081) (lf 98415418146824) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867253129368) (lf 8117450182627737239578) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 8255266875)) (node (node (lf 122608365609119) (lf 1135033563021803622) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341791) (lf 1062952878165819452) (lf 4228341791) (lf 4228341791)) (node (lf 53332555735073) (lf 9445795903220870905888) (lf 53332555735073) (lf 53332555735073)) (lf 8658067553))) (node (node (node (lf 9597689991) (lf 3195197) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 9298023790048298139676) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436416069) (lf 8191201120230085984264) (lf 5436416069) (lf 5436416069)) (node (lf 1941739) (lf 9445795923012080205892) (lf 1941739) (lf 1941739))) (node (node (lf 10805715081) (lf 3506553) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783085) (lf 9371846803936382615596) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745107) (lf 8707745986390446866446) (lf 1745107) (lf 1745107)) (lf 2007219)) (node (node (lf 120409073885339) (lf 1135014320561684532) (lf 120409073885339) (lf 120409073885339)) (node (lf 94905178124558541550665754) (lf 891811142845382682) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 8781641055673546145818) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658288700)) (node (node (lf 53328528793625) (lf 837756401773658142) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222010417) (lf 1062957276212330564) (lf 35738222010417) (lf 35738222010417)) (node (lf 6913040483) (lf 9445615768031868780592) (lf 6913040483) (lf 6913040483)) (lf 1157564759124410560))) (node (node (node (lf 9740205152083657170948) (lf 3342663) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128654538801314) (lf 9150611967044938924060) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794253) (lf 9445624753240890982408) (lf 1794253) (lf 1794253)) (node (lf 1135037413930598604) (lf 1153042459476590672) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14295474323) (lf 107214867136570) (lf 14295474323) (lf 14295474323)) (node (lf 1482931) (lf 9371846814931498893376) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 8781641049076476379150) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 7852564565)) (node (node (lf 1286299) (lf 963880284506996808) (lf 1286299) (lf 1286299)) (node (lf 68723570860077) (lf 1062947929088426016) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811344076) (lf 846764696245076000) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139104664527037)) (node (node (lf 106113677893777) (lf 1144013271063314484) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557105825) (lf 140754065293392) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497681093) (lf 8707863098672456384560) (lf 130307497681093) (lf 130307497681093)) (lf 3260681))) (node (node (node (lf 13758603409) (lf 3539287) (lf 13758603409) (lf 13758603409)) (node (lf 130304812916909) (lf 9371846796239801221150) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465223) (lf 5903651735997144842254) (lf 5436465223) (lf 5436465223)) (lf 1076488969238724782)) (node (node (lf 10671546503) (lf 878307490923020316) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 9371972920119112007752) (lf 1564851) (lf 1564851)) (node (lf 14430052505) (lf 6936768489915630878746) (lf 14430052505) (lf 14430052505)) (lf 974935)) (node (node (lf 1302559) (lf 1008923977362178134) (lf 1302559) (lf 1302559)) (node (lf 139100906021021) (lf 999897535378866224) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699612319) (lf 8707755003485306273824) (lf 140202699612319) (lf 140202699612319)) (lf 140203773386943)) (node (node (lf 3557138473) (lf 6346391615862070296604) (lf 3557138473) (lf 3557138473)) (node (lf 1630403) (lf 5903651732698609958920) (lf 1630403) (lf 1630403)) (node (lf 1108016365720846534) (lf 990895278289190972) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195163)))) (node (node (node (node (lf 1597603) (lf 3424565) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 8412490002516081475612) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489772093634) (lf 9445453616455050592264) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 991273) (lf 990899676335702084) (lf 991273) (lf 991273))) (node (node (lf 113811198697607) (lf 3309933) (lf 113811198697607) (lf 113811198697607)) (node (lf 131403384938639) (lf 6862999537914772619308) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 8117360104038119899150) (lf 14430150867) (lf 14430150867)) (lf 1056849)) (node (node (lf 10805780617) (lf 878307491996762156) (lf 10805780617) (lf 10805780617)) (node (lf 12416622761) (lf 1112518859460280328) (lf 12416622761) (lf 12416622761)) (node (lf 6241869907) (lf 9445615755937240875034) (lf 6241869907) (lf 6241869907)) (lf 16980598971)) (node (node (lf 122608365592731) (lf 1144052856904466556) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575611) (lf 1153024870713393212) (lf 12953575611) (lf 12953575611)) (node (lf 12987084341976450596896) (lf 846773492338098224) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 8658034753))) (node (node (node (lf 10134610055) (lf 3440961) (lf 10134610055) (lf 10134610055)) (node (lf 96768366002312) (lf 9150485866255372320796) (lf 96768366002312) (lf 96768366002312)) (node (lf 13490512069) (lf 7305793433487435923464) (lf 13490512069) (lf 13490512069)) (node (lf 1925347) (lf 1062958370958999622) (lf 1925347) (lf 1925347))) (node (node (lf 792721505079378056) (lf 3375485) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 106114751766697) (lf 9371846805035894243374) (lf 106114751766697) (lf 106114751766697)) (node (lf 16443482325) (lf 8117459183229922230286) (lf 16443482325) (lf 16443482325)) (lf 2056371)) (node (node (lf 981871590655615122) (lf 1008913531397734458) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 138001394393243) (lf 135800021450778) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398294557) (lf 9445795899922336022554) (lf 51133398294557) (lf 51133398294557)) (lf 141304224768237)) (node (node (lf 53330676293661) (lf 900812294115098664) (lf 53330676293661) (lf 53330676293661)) (node (lf 70922862567457) (lf 1112519962998456388) (lf 70922862567457) (lf 70922862567457)) (node (lf 15772459235) (lf 8707755012281399296048) (lf 15772459235) (lf 15772459235)) (lf 1157563659344150720))) (node (node (node (lf 92919001391241) (lf 3293515) (lf 92919001391241) (lf 92919001391241)) (node (lf 1417261) (lf 7379454321087469649950) (lf 1417261) (lf 1417261)) (node (lf 1925327) (lf 1071931485487497224) (lf 1925327) (lf 1925327)) (node (lf 9298226494919463764140) (lf 1071986461069115472) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 98966516727954) (lf 126456924602470) (lf 98966516727954) (lf 98966516727954)) (node (lf 1482805) (lf 9298185939426093072448) (lf 1482805) (lf 1482805)) (node (lf 14967038151) (lf 8781713106670514438158) (lf 14967038151) (lf 14967038151)) (lf 16712114405)) (node (node (lf 14832345243) (lf 1117002671837872200) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311925) (lf 846773494955343920) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298154428528259072156) (lf 8781496943784004911136) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445872513899808129212)) (node (node (lf 123705863905425) (lf 1035937875122503752) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197695665) (lf 1071986465699643500) (lf 141300197695665) (lf 141300197695665)) (node (lf 129757741859012) (lf 9445795912016963928112) (lf 129757741859012) (lf 129757741859012)) (lf 3211535))) (node (node (node (lf 13691486352) (lf 3277149) (lf 13691486352) (lf 13691486352)) (node (lf 61026184060943) (lf 9297933724652820332584) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989319) (lf 693632413309550606) (lf 6375989319) (lf 6375989319)) (lf 909421)) (node (node (lf 1253401) (lf 963877533244899358) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 8412724220483030745172) (lf 1564823) (lf 1564823)) (node (lf 15101239449) (lf 8117360110635189665818) (lf 15101239449) (lf 15101239449)) (lf 2023639)) (node (node (lf 34636831121423) (lf 1144031966183538774) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557073053) (lf 1112518862144634928) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194654) (lf 999887084515360800) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881518900173848766)) (node (node (lf 10773348927599370633250) (lf 7895918118056491204636) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 55531042054213) (lf 7305604282303086018568) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 1153024867290447932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326235))))))
set_option maxRecDepth 524288 in
private def p28601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1124698477788e214943bb85811dee1dd435b86e70ab2057c7e24fc788e23eac7e34e639e12398a7f4cd810d3636127f3cfe508ea18f47f34e4d9fd238fc3528e4c9fd31a6c34e8e429fcf1dc47b680970cf13f967ef8fe388ee3f8624086971cbd3f7e7ef8e3f08f6392a7efc6850d3a39027ecc531033a3f627eec3c10e5a27627edc3f908cd39fe16c8e7e90ff21fc450884a9fb304fc00a80a28e471c8c3be4fd785320c227eac03700cd0d1616c83a9068939f614e8e7c9fa714bc27a857a8c771af431d85fb0cf93f1e7e3855c9fa3057c0d24fcf8b32152a7bbc2d9068911267bb84489f9b0b7c0714fcb8b0e3e960b18fa49ef318f412c48a58b423de241ac5d11429113645286ac8893113422488349eb73d6c51b4fc982ae032c0724fc780ea2ac27d3c29d0c7a3e9a41ac36702561fd441a4f7786623dda7d5c4710e563eaa7e2c3451eed3f0e7dc86c49eef0a747bb4fc18992104a7dfc8a10fad3ef67be886480af06747af405580ae000402a4fbb85fe0f927dcc3fb0c7e119a7dbc6410c7e1b127dac29d1ef53ece3b88f6e9e5314947944fb1806e02ac035480d907620327d7c4671f5b18ec31c86c49f5705c42ae474d832a1d327d4c3bb038d3e9e12e801701513e9608b81e69f470c741f248a3802e0972437c8a310dd3bde2928f6d1dee16027d0c18d1f3f05447664ecb88e23b2a7cec0ff01c13e6e198825a9f3307cc12e474d8b561d323bbc7770b013e5e35986bd0ec13e5636e87609f270fec3624f918a4a3dc27c3c1511f0e01fa41bc8bd106d3e3e19383e49f1b162c2a54f8b85be081a7c4cf3d03d53e1e22b813e9f0b005c7b04f838a62050a7bfc0371efd3e0645088089eff02ac0524f7d917a21ea7bdc63d0cf13de626085589eef18f412e801f08cd3dd614e80a69ee73adc2a54f718c7a119a7b7c5a70b013db629287710b4616027b5c6e70eb53da601b80ab01453d9e0a6854a9ecb032c3b14f63806e02c40514f618c7a09727afc0cb1ebb14c409f4f5b956201d44ec4f5988e202b47654f578dfe1bec2c24f5588ae114c7a9c6ff0df615ea7a8c459052a07c412b4f4f88aa114c22188969e9b00240294f4b852602927a4c22d00a53d1e070837b01c51fee45087fa9e8b137c2bd474d8ee216023a1c7430e9a1b127a1c4c501c13d062628f3f8196038279ec3d507c20c2279dc2dd05b6008279cc29d0149206644588189e6f1dc43da4f3588e6021278bc4691e2d3ab62378eac9e67063c0c98308913f222c44f458388da02122bfc58308ba15fa798c45f08ca15f2772c6fb07563b923bec6fb0ef90dd61ba871f0eb53cbe19682429e5b01443eec7dd11761f42795c2f305de06ba794c5a50ab9218643084509e4f211c4324f25874a0f9a3eac8ad0fa9226e45e889a866f0b4409383369e470b4419b4f2185e60bbc0d24f1f907a232e46688ca8e171be4196870a9e3b148c0c181289e37075c1f54f198fbe211e45e88469e2f12f42064f1590aa22b43f04f1380960422788c11b00d1207e45a881e905b23344164f0f842e17ea786c0ef0936135a774cee905c13c2e37c870a9e131a9434d868f1cbd3c1e08f80689dc31be47704f0589be15f2781c4b30d8921ce37c832d1dc120be1d78676904720bc43947cd8f9a208a170c2cf05c13c0637d87190ef13bfe461886e9df33be40834ee78dfa3b9a417c8cd115d1f263e4882f06693bf641f88b3916a22ca77dc6e50eb93be63e588b69def1c643ad4ef5903a22c2779c3b1034906ae26080e4834f069c17f81aa9de322f440248418f9a2102771cee302111fbe45a87ee9ddf1be436f8ee705e21c2a776c6f90dc60c8c3854ee99dd20412451c8c30fd91f3e3e788a30d593bae76a87ea9dd320743f64ee78b7a17ea40ec8c310393b96392877c904b1f3c41282ea9d233a447414ee38fde22d441f4ee18dba1c2a76fc6bf06113b7638c86c48fe303f418447cb8f961fc276dc2d90df61c9436242e585ae0b9276cc11b00d93b5e1ca8711066b0b4419a4ed5919a21ca3b1c52b027d1d7e3b186b10ebd3b4e37287611da31af42ee45e58dce1d822efc6fd043617142fc43ef8bbe1acc2f243eb87de0bbc1f54ecf89921562766c0cb027d3b2e0b5807e9d931bac2ed4ec78656090a1efc16300fd0f4e1ef83d30611225e26f84208f8f1f1c44b4ec5913a212645688489d870bf41f344d98dee1362760c47102e201fa211c3f7084509162368080847f08fc17882449d7f087c2de85f89d7b028c052806b00d203e41d6832b1d013a6621a8e989d770a2c33b4eb987e2173c01284049d6f228443f4eb587e217542024eb387e2175401384049d63008c757c23300a53ab631b84669d5718c42334ea984e6196a753c11301bd3a9601383f1080a0814751c84d102b222c40a4ea18a5a1b1274fc27f01193a7629884669d37009c116842f1d3300bc029408d80e2023274bc027045e174c1004e95865608f2749c4d51d231ab443a8e8f91862292428c8bb10a13a3610080531d17204445e87d29d1300d40464e8791761f723fac8bb0fe93a163fb88bd0fbd204e4568812912722544494e8389361352740c6fd042e0c2273fc3ab0e4a0d1273ec495015139ee236840e9cf31bec3378e77843e17fa73ac6010c2a2a6a739c2170bf139c61858349078527c6185831513e1) (q (ReplayFast.packedGroup 6 0x41ce13c82449edb12047b650718b7a17e2837c45308be196a836c259015204dc825506b814600fc1845069898a104a833c6310cb53a7e2448e9ea0cb047c03344c3896a130c36250638a4204b2830c51d0a9141762e9842d20b9417e2e9843b080907e60fc8404a0bb10142f6884510a2106a82dc3a71eed416623585d90cbe1b9c209505788d641562629028a0a7058c6fd903f20694146220803d00d1413e3b8857aa09b39fc31d48a38c4e18a46fe8495053a119c05288a320971c9c1a25043804a1754131822d2085412607980f70041411e42290459d0e022a3fdc7fb0fc6022a821c207080e0b7c25280e6a0830bf411e5037a08200ac3e99036a083211c73d503f8176404a81ec01500d140ee05b83dea07309ac7df5037845a009421d8052a06b1a5c6cf4e9d89223a72819c7f90faa014c818c429205f1314206502d8ee2124433c502b8dd61772814c4450819409e01e8020a04b137c20f50239ff61012810c0e10dda407e19082e4a03b114c03f501b823e01ba80cc8790a91405e05d900ea02b3f94033501384d601f2808c46d00fd403e13582449d3f00ac74f500d88ca19ca805c5d10ca14026309861500a5401e28e8860a00b148409548d39066234a801c1ef04014006227854a9e7f053c79f4fed801e08027ecc03d088201aa7dac7f50a423ed409448d185d623427e0c6ef05c93ed600887e89edb17b420d4f4f9d9a343278ec6ad10660cd2787c3d11fd93c362348fc0822b00ac045410b821604541844f05891a108275ec0b5052612540534e83891e010c0544e7184fe3a22466c183114e230e004808a918308dc11c8308917b123c02180a2915b122c45648bb866222d624a8fa6915b149478248ab806e3af231dc6b90c7522a637b8f0c914f01cc78e48978916225a201c3f10805101e1f8840688030fc4200440587e2101226ac6f709a91c0e37b8e828de31bc438144d78dee135a3b4c6f30ed104be039812e825b01cc096412b80e604aa20dc3f3083504a60398128811f01c4047408980e20222048c0710121022e038808a88330fcc20c4895871a39c2445c4951f6922162498fd890b300f47a7484389223db2419c84310651fce42187f2907722d442c42eb916a0baa3ffc83b0ffd1f9e41d87e6905322f44144013917a004a408c8bd102121c644a8870889b230c22640c79186031a42fc8c31181200646688009073222c41c47c5915a1f1242ac8ad10a91fa645d87e88f8322ec3e0485d91762212356c8ab0d59216e45486ac90b3229c356445190ba1142414c85b08a1209e42f84508fd3216422842eb90520baa3e1c82705d5031e3f480c680271f0c00947c58f8a004a3e0c7c100253a2624180711d113afe37e8f0e9d731bf475f4e7b88763ae2213c3f7084d107e1fb841e8ef31bec3bc49f1862e27c23c0c6fb0f011dee37d877a89470fe4251440d87ea10323bfc6fb0efd17ee37e85fa9cef1bf473b45ff8dfa17fa2fbc6fd0bed39ce37e8e728bf31bf42fc45fd8dfa17f2212c3f7084910861fb84208b8f0fec2e3440b87ea102a209c3f5082510461fa8410881f0fd420744e98dfe13a214fc495053d22861fa8e7a91132284444424b8036092c0a04fff807a044c7fec44300d13fee42387d29ff316bc7674ff7891a119a224c52908913c5e1fb843f1e2d3b3e2348ece9feb17040104ff389163c127f8c45308ba1562146c28d06113f061fa8fc09e9712547a54fef88d20fd425e844508193f9e05d84711fcd3fb61ee8fe49fd71c7c12d4fe980e21f4c3ef8051011603fc0bb81e69fcb00e47f24fe784d6020a765c0b71d953f9601d8308902f02ec765428385d620a445a881705051f6e41d87da9fc70fd478b4fdf82aa1d8a7e3c2331d313f1638d875b8dca1d6a7dfc63d0516095a7d5c7330a9506760ce8fab1bf611d46f584811bfa1a6c6ff847f1f7e37e2747c2eb0d5a3a3c4134fab88ee1a746f8429f80820a7c0524ef787ca398e18e832701bd393618f80de8e9b055c06f44498a4e1b120cec19d08921d3423f89d98d2e39623a6c4490d2e38fa224c47708f21a74724419d88ea06740ca84491c9a11dc3a680a709020a74731444988ea1d340ce8195014e3f8c14e8fde833b1d3477b8e4d08ee3fa40ce814d1d823f120cecef71c9a1d347d584770902398c7f483bb054a0fac0ce875f13b106767f483bb08ea14947ba8177033a11c42244fab9dee39343a68fab08ea11dc2408fb51cc53eae23b8fc71f8a14942408e6308ea3dd42ba8faa9fc3200c0e34fdf9fc23f7a415c2eb108620aa3a6c0ad0e993bde23a8fe31dee3efc7f04f958f763e543de4ef788ea3bda7f1c47508ee3bde7df8fde8e9b1d341528ef71c9a11dc7f483bb04c23f147e3814d07d61d7c5588075146d3f1e39887331cc13f16729869b1cad3bde23a8ef71f7f1dc47da47f7917a1fda404c1c900aa3efc4044f999f32052c0a68cea9f3335f40a38d289def3f8c77b4f6f8c7e3e62778c30900820a54054487b9de221ea77bc4751fbe1dc477b8f6f08ea025c7bd4ef788ea11943bbc29d0cf11d363a68e4d08ee1a5c3508e608e9b11d429287770e9a3f923bbcfe7054a0fac72684771fd2168423b84811cc609841dd84710a4a11d47e3872b0eee05dc0ce8449028e34b434d8d308893098423a8ef70d3611246964ef788ea) (ReplayFast.packedGroup 6 0x7cc29986c502361bba2ddc15720a6355c0bb81811d9a14c46fc45b7811232ac3298de3072a34340ab80cb20a614ac3b181410752229428ac1ad05e603c47e0439580960fc403890531aae05e41ca8df9090e148c28a8df70b1a16dc3ef87e30fee20a47c088a7025607140e380c30e2e0e3418a81070fd620b419a45b7a0a6355c0bc83951bf214546fb858d0a46121c8678029001200d487a8deb0fee221c22191090ae2367c26790bf084114561ca8df902e214543ef87f7114e030486645159d8202e46cf8171010a097c8298d57072a37e4867800b001243d488287fc872b44dc6f58483006a22946fb85210ac6414c6ab817907e201c45c68b91011643943ef87e10006030c06287f7108e20a442a812b0e2e10b4141c403080a106420d84a90b6e3a4a106c4cb1e0502268298283195601c43298de31866414c6ab802b011237e42438181219e1f7c3f087d510aa1f8c7c085230fee04ac45380c101860314106888907e220a438b83951bee16342b881c709ae0e343e48874872b414c0b88fc51d81083601290531aae10bc20d805100a6083407f8103108e0fc48298d57171a2e444148403080a1c5c2dd84a50dae03843568171105637dc1c6858d038d02268298089050734340ab91268113414c6ab8cab02f222946fb85210ca6378c6198e911bd6122c1fb83f100e22e3c5c984df0112131c25b8395112e107c00b828309160fdc7d685f32102119a1cac4a50a42414c6ab8025085213ec28084031096452c75b84890a9215346fe85990e563cdc6ff42839bfa122408a87df0fee20a4095862722663e6a044ccab0ca6378c6198e911bd60fdc82988a51bee0a0c44b804709be148421d914b091202241528235017e26fc7638f2f0a290a0e290802b004a10a48a58489011208d402987d3108e4532044d0531aae05e40158025050645240444283a0a6355c0bc802b004a2e345c8914d108a213c3fa87db025204ac028805301860e540818229050545360129076a297414c6ab8179004a04548a4c7df2287211c82f4e91a0a6355c0bc8563005600941f88071171a2e442178483022a1f7c3f087f7108e1f5442a80510832106c08088a51bee14848728829080604ac06287170b7612a474848a58a4a05c445246538ca637e46559143228b41546195143898a104c8a18d0d02ae408606590211f91450e8298d57222237ac2438181022a1f843ea87df0fee450c4534653a0aa414c6559145017e01fc0ab8652a28b45148a3c157221d451688586539a1a194c888c4c52221194e619802b20a6355c0bc8b8f172637ac21a8483022a1f843ea88551eda37f424886531bee43948a1c0031f8d194e29281710ca545067b483ad1efd44fe24981a31ed13ebe2468faea27b09fc047513b8496008289cc0ab1157110c4555135a26a100a455c48f007a108c4558420a26f00f41fb8443112d44d643f9060a26718a48925131a0fa3a8c74b512f8b86109a896c4df0bf2109a895c55d0ab21b9c38d86c487571c941d5877aa2530ea40a0512780fe3f167e28084a24b09cc6fd51238172448613c8080a1b306042c690d8a23f14d4299911d8bae1764362511b8fa221447b65119a0c2433c88bc7e7110519063208466a22b05dc0474fc584d602fa329c3f508ce12f4767840d0826157c2d686531f89444e0bc8114a22310fc206510f88da44361358084a21711b4884c0b9220f09ac04050d390aa1fe2059c03701660a3446090d2a20b205474b50d382323f52091c12321a5406629090f50b1a1fd480c4ead8a4a3ab2146c0a3051a0292881c3ff12953f5e14a8fd6851b0eb41465101894a41862c69060a1ff032c0a044e789ce128a87ec0c1001e039416f8204a1f7212473d50f9838a43de0608f9ca1eb05ec879c523025143c62d6855690b712b4438885aa1df42b423350ed893613542568eff10e943ae06690c8a05f11ac81750e9905621dc26a87030a3e1522873c82b10ee135a872c52102f21fec09450e383e20c22870cfad1d39437e08e810f0611437608190db905621da84ac3f72129436686790d7838a43567c087e2a1a7043418450d1808e0c22867c4870302022a866c4c12197046c07050c989b6128a863c6311d39426601580509e9f414c6ab9099011605dc0bc8f4e9e2b106c78a808aa18b18f474e50c188e64302861c0ad07bd414e829816308e602141399052a18309cc04250bf891a122c6fe8df904fe42ea2e3c1f30b8d42f61428256a177121c0c1808e8ddf037c37780e0a1731c7c1a24f63832a124c7b150b78162125414f8f331ec542d605880371e73125479c50b38982039a858c5b10ab942be18f82e4a15b18d431986c49f83037c7e080e0a15707cc2f050a9883609f4848c5e70ced3e2e25283ff1f16039a0fed09103f9429e22486c50c6a119a852c6171431428e14e825ca14320a4443509f87ea11ac233505d8902417284ec5350686050284dc26d0cb54266292852b1bf23434844c4872111425e06684a2a12b18c47fb509388363c54744509185be039a847c63704da095a846c12103d9194e23585d70bb21024224855f0ca6119a845c7551fb71d142248fdb0d8942260c1808aa10f11cc05b908584e60202841c4951ed1420629786c4a0ff0cb411e507d885a41da83dc8c100cd41e64538d0ca0ef174c20250758176))) (q (q (ReplayFast.packedGroup 6 0x26c6f18025012637e48298d57226a129c04487771bf609cc04a848f008618dc1fb847308ce41b414e8dfd090a228c6cf81571a1a148420a817b0b1a2e345c882351d1a1f4c402888700aa014c0e385710202040c01683b521cd3a3604d8de31d1700948a14777a0a6355c0448095091e228c6cf81711bee055c68685210136378c0498df902f610ec01282351cf6211442787f50fb63d34094409b88da444404ac089013637ec2398095186619060559084812b026c6fd847302e237dc04a8deb20a6355c0498df90b1a055c68685210112009421782730c6e02040578d9f1d361f4c4238f7d080a152c2e4872b0cbd16de38f8f76813702242db8c33006e02ac04d84291e21026e04a809b0baa009c1358d9f011205c46fb80931bf237ac23f81571a1a414c6ab817b0b1a14840398405108a21747da86850ae6189c6fe8765092a1dda04dc0890b6e30cc6f5809b11463a3214cc2991b3d16de0b88df7012a024c6fc8deb08fe0fcc0ab8d0d0a4201cc04485b7092a026c6fe826b0c52367c3f487d11d35026e229809b010116de32080959bc611b482a8de308da37ac0ab8d0d20a6355c0498df902f605c46fb8521186600bc04a825f04e609ac6fd8d9f004608b48198129001e008c2e88fc71d16080204acdeb186600bc0ab8d0d20a6355c0498df902f605c46fb8521011202546fd8637004610d47e387d30fa21fdc428812b1eda0cc46fe829d04b1025612280931bf211fc1f981571a1a414c6ab817b02e237dc2908073011216dc00b809504ae09543138e928b6f30cc12281711bee02240578d9f005e11b41fa80931bf2055c68690531aae05ec2908023045a40cc09480c1004208b401784350ba216da04dc1711bee024c6fc847f07e6055c68690531aae05ec29080730112117c24a809b1bfa09643148e93866221843ff812a8127022404980ab1d2637ec781c47321093abe01391309d272e4c5c78089012644fc2498f69034202cc746cd9f1efe0a6614e86851bf9024e044849302ae024c1fb804309be109c74682991bf53a467518200853311cc24982730c6e0a0c233906d05320a747bb85df04b53a3604488cfa06a228e057826b1145024e6f588cf012637ea4d7c7db00a5024e23980931bc630cc012808904e602040578d9f1d36450c3e948cf8126378c61980890926190242cc1a1014519066f5842f004a216413586411b3d216604488591b3e02bc451c2890102029422c801704ad21666f58827885e0094320ce9b0baa408a153c5bd0d890a0e2978640812711b41fa808909262e3c5c984c50826024c6fd85d904a6119c87590ac84a714bc296911c812730cc23684c5081a08cc20985c922220fd412982a70c8637ac01784290112124c0b88df702ae34342908073015e01d46cf819d0b6e008404980950506095c73f84650b0a13bc2c045b783de008c1318e8c889b227c41342a78112055c686807302e237dc2908493186611b488884c5081a10a41198245054e190c6f5802f07e60fd4135823f1b3e008c4d7819d00a6228c3ed8860854f05dc053829d04d637f43458d9e84a7022423684c5081a08cc8888deb005e10a40b88df702ae343429080c104a605dc09480232065094e00d80150c8637ac23683f50926343403980a3015202bc03a8d9f033a0a6414182531eee14bc233428387e63e9c12d8dfd0c4e1f247b64089a0a6355c655808908e237dc2db82a70fbe1fdc7be8283089a37e483084a50236038406080cb20f1113614182a70fbe211c2db808908e637ec2368de3089a3434065811b01c21294315c0270baa101a226c283054e1f7c7be88470fee16dc655819f011211b46f183f108e637ec2388df700e2148409480c10006046c42c80e11bd61294241854d080e19244144283854e1f8c44487e110aa1f7c7be87f70b6e32ac0cf808908da378c1f884731bf611c46fb807120a6355c5c68b9102ae01dc03d8d0d0a4204a409580030012030c062833102360a0c6fc84870b1a41842b988290a9612a41cc87150c5218ac396844d119e1da2141c84708da378c1f884731bf611c46fb845900e22e345c8856310b237ac24188290c5a0a0c12d84290ca7005c03442a78112115c82982a71a1a055c0658ecd02820ea4329851491cb00d474942a78b6e32ac0cf808908e237dc8298d57024a3a443298df9034e163486790bb11ca002405c8079114e367c4fb87f5054e3f82749c48301153a4665580890b6e01dc32988e5a0a6355c6fc90cf005200d46f5887582363ff23e4c85508a1194e3e480890b6e32ac0cf808b0906194a3e4c0890b6e32ac01a865390b237aa271c4e3084116ee01284030a7a01422dbccab186600ac044839588da378c01284731bf610ec73d884f0fb63aba0cfd0531aae05e42dd8d0c811332ac8298d570ca6378c04483951a1a055c06585b71bee16ec3e487630fbe1f8c7be8f81033e37e42c69061038a14f62528f9c833f0e5468687c90ec61f7c7be815700fe02e404280cb20a6355c2988ecd033e14f42278627226637f474e811b11ca038406f84a50a9207047d188f68a7b211c44d825f07e201c441482731bf6009c2ea86510a7a101a3e4c4890906121c6fe8deb1bf20fdc86247638b76055c03f80b91b3e032c5c78b93011e022c13f8029006a37f46f5848d0c7a42741fb802108ce) (ReplayFast.packedGroup 6 0x44ce54486111509107637e85270a4a118420e82fb01f603d4898c44903e6008220ec4e9083a1462894c1770af9449e0218896a24b230c09451238b4e293a882c4eb0841158601a841a8ab7156c22b8560a1d701a403582131d29439e034806b0426048a86dc7670ae5106601a8418a17f09cc851c63704b5421643f854ca0db16cc1ed81ec9fcb1ffc44143dd82260f441eb83dd1f823f94064906ca10311cc03f507b8856355a83cc2e301bd41b605e907aa0a7116422b833b0282006c12d46498c92152a827c02f0831093e00a852b02be119c0a0824f0109407680e8f7ea08f032c19d8140a08b11cc8914661892a3dfa32cc65908b2198281ac21304791aa6076830f020a1fac3f68ed5103a135435482e08433008479d8219061140ce07581b702111c6e38d871d08cd40c621f902ea0070e743b442a18542064c0534f8d8856126277ec3f508d2119a702c47102d615626fdc39f1eed37b60ed837b07d13566021848f01493556369831506be0b82685c6e90e3e3ddc17782e4878b0e441e2478d8d9a1e3477e86f0826704cc1a24ca98c6219722b7c51d1f19040603881830a46040404544098a4a124423341cb839630846188447085200b413584770b06091405d80af181e2f9c01a8dfa8397111c214802d039636742048ded04d6160c12280bb015e3554654847d1aae218c743811502f2055c68544099fc2111a0e5c447085200b4204856f039636823e4c3f30f91072e01784770d12369c01186951f8e369434f87d10faa09cc6d4885110ce160c12284190932355c26785870b1235046d181cb186515be01686891b4e18f434a8da50d3e09cc32e874f1b51102601684471fc210a41358245017611dc3448e0520720a2c31e801b03e207cc12c85fb0d2a10240118fc70faa19dc43384910932355c2c88e00881311dc6ae8d5920b2419c01186750cee10247e387651db6117424887d10946356c42e84cf0b1214742b74e0588ee38146af8ffd8046355c6868fc69fc309ac0b88582971f16b45c74fd58c4e1cac32e4fcd9e6215ec1d8877a9f6b1f542dd4fafa2523b327d3c4650cb53e7629585589f3700fc1e94efd9dfa0f0a7b4c5a31d253d3e0b880849e6f12cc25f90ac9d7b14c475ac1571d993a6e06080e29d2f343424c4e938922413a746d0450fa137f62498195014537ee0b88157186a2fec6ab81791bf341144314df78b2e05e423e8deb093137ce3f3886a9bdf02ec1ef4deb90c63a1c08a4de382f2022a6abc59709311f267b686290f9134363ed886a8027004c655c0c70f8530ce3b8857e8233046420d4b939022004c10180c11f992e3e3a78556833f11f40cf476390aa219a1a0c5211051067e23b847908f635546f98d9d195237bc0ca8ebc8233181c74c4089a1b61352016cb93171e414c6ab802d028a0224619819f07ee00f43b1845308ae11c46fb81491a1a3b34065909d004205040f881f304a20d047bf8cab084203e418481ad023213946cfc6ef0d8932ae3b184731bf60224619819f005a414c6ab84711bee052468680cb028a115c01e83f70042092c03e80b91b3e098c0f7846d1bc610a415a4763811230cc0168145010a09cc6fd807f017240d21dac3f71f5d0ad601385d31d2e3a8c202419f811230cc016814520a6355c6f587631956067c1da8de302360ad423884731bee37ec0a48d0d01960384252862b108a3a1c47242b5811230cc6f58763056a0ed46f1811b1956009c0cf8429090600d40168145010a097c139808b1bf61f7c40888470c5612947c580e1044a2e4600a806c971b14c40d64763811230cc016814520a6355c01b80ab00fe01f422a845708e237dc0a48d0d019644ea15ac02d20a6355c65580350906067c15a8df7029234341da8de3004e1d8c2398dfb208e3ad23b1c027011230cc0168145010a1d8c13987df1bf6211c75a43b5811230cc1cac46d20a90ad66558483006a00b40a28471010a09cc7a78dfb0fbe211c15a8eb31bc50ad62389145011302242368de3087600b48298d57011211c46fb81491a1a032c2368de3004a11cc6fd845508a60ad42ea8405109a20541ca8cab1146010c6cf802104c608b48014395811200ac1ca42b5805a05148298d57011211c46fb845702923434766817708e637ec2368de308a637ac2ea80991956228c1da4299908e100a044c0891bc610ec14c802d028a01fc0578d9f010a097c0448de3004a09cc5c68dfa8533012c016814520a6449a080c7e710c102660128483085e045478c840481134444044409388ba026476640899bd600b40a284c50126408404d80891a1902ce37682e481131724829804b005a05148088089017e08cc262802f0b06097c6ab81491bee22946fc852302f6008c7e387d30fa21fdc408885121fa08047b6812f03de37f419880958c7a428a044c02d028a443a016cb8f172602240168095186602ac03f807d08a611cc7b48f7f228237ec14c80b3056a03c47ea4095805a025408048cf823a038204ac089012a123c4674b8d8baa08b4413c405109a213c40a87db04021dde0058052812b00b404a8101a18237ea04acdeb012a378c08083b5904e367a080c02d011202bc8094095805a160c04a9124813711b48184095811200b480880af2069024e2369068805b02245c78095005a44e4619402d8136378c21d81711bee)) (q (ReplayFast.packedGroup 6 0x381c1fa849508123bf4705851b0b2205ec2b987650ce547761fa852b1d3a3bf47058495219e32c28edc2730489476681884351be9475e31b8256a3ab11042064deb88fa37ac6ab51d182c64742825c4711a7d04ee09d904a9d233a4420251d39ac2474601690c11c1e40fc55551cf8b22126220cc42f0831473623e8d56a373021c70591b92397121c04549af935e213a7bbc4311ed9234e21a8f6c904718ec7bb44d9839e077a188c0ed0622208c26c467b87321c5419a88d30ed119d633d845f0ce94726065813ca38f13842be466d8cda19c423351c58e221cda36cc6d905c1470e2b48e96a383150c4d64ee381d60c5477183c4a37f1b5417051bd863a1d4e37482e482db05b43a951bb8d9e0c428dcccb10306382a8dbc8cb0ed13c7e78f83c48ea71d4c2ae51b587460fa28d9c483215146c61c2855e859b09f416651af90921142792c3290f563c927c3c18b02a23e1c03f801508a6028a873c3ad21cd46b636f870a842f085c11e50cd86fe0faa5c8cb91219946ae0b780e0a3530a7433051a782be02128d2c3091fae0ce412a504782b2411a8d1c15700fd45d624391749f230fdc7c851a18d8a3eb41fd8408a33f05d4238826f0109467623888a4a33718f433e5025891640928ccc4df1559406e05e901aa24f0a4c0578d58839303fc0e44fbd9f7a152a7e3c4630041228e13588a29f730fdc8934031806205f40454e8d9d1a01424eec3ef13b93dbe0118fc68bfb17dc2fe86bd1ede3ee417e85311eed465e2de85f6a32b14840bc812aa32700bc21a911b1d3146460b4827500f9463e0048128a31b09bc0b4807ca31705347d44fb389223eca7d3c4571f4d20ae1688397105546260c08aa4a30f05fc08a5185804a0466432886310ce211c42887d5023210128c1c33b04b145ee241917aa15300d4743885121520232451c0af0102114c45151818a420524094502988da40a27d5c14d0b1a14747d5517f804a10e4201517d9efe45068a090e6a2f7214474380350832022c2679128a2f300bc20d5171814607ac01f80411e7943b629884e501a6128a868c0ad032a22f27fbc3f7087e225a5c7c46f171d3e7618781049d2f03bc38144b18a821b4c258431186221bc2022c04521a10c8e371832305c939be236840c9a7f057c7ce4aad8a4a122c2bd4a35805611f4518ce9700a1289603a8aac9417006c07149ad893612b24d2c3f71fed1f76015847d022a1f748b247598086123c210432781de43b20efc32707d1074e3aa874b03be074c08d8c7283a734fc0ef81d30eb21d543a586e90dce1b944d68553134a39824d6c02522f238da4d2c58701fe26b467089a50b5e365a4d2ce0f036228c44d280af1bbe0fac1dd8a25146a07ec50549ad805611f473787d510ce3c3471b89a7887212624d2c9ad134e07ec4d24d3f83be1d643aa874b0dd21b9c372917b1a7e3b02737d16500a238dc21491709a7f31cc07f917d1b2e02b47028ce11cc21494295802b08fa39bc69f8183022a1f843ea8f0d22ca38da8bec0ff1c1e28c423881711f9215640728d3f0a4a030473790f502f61fd440181c50b2239828bdc11b03bd45e6234841283bf1ba437381dea0bf009c82f41d38dd21b9c0e981dea2ef120c20c517388fa12620efc17101cd074e3ac87550e961ba437386e502363b040e98f0d1c6d074e63980ff1c1e45cc3e88e8703a628c46cb81df1c0a02b4292852b19c239847378d3f08fa45d60c181149463051c7e48d3e83a703fc63991730faa219c3eb8f810fa23a1c70781d3085245d47308d9708e231cc51880af19c200ac23e808b219e12640bc8e6f0b0e34fc292815f0ab128c66cb847101fe377c0b88a30a2eb077c70280ad0a4a14ac6708e6f119a34fa518c3bb0392161c2c885590a4a39ba0e9cc73004a03fc8b9843b1cc2074c3ea88670fa23a1c05d82c5015e365c670802b08fa022c24c81b922e9074e7308c731c1e377c0e98ce1015a365c1f583bb02e228c20e9c0ff010e3cb405f81d303ba0ab45185175946205e40af8d3ea2e7089421d8054a2e311a420549e393b6278c1ff89e4a2df11c40b58082a2db05cc07346cd8d9a1bc28a5c5d30ba232da55ac47102ea0212555c69d0d3236a2553d14b151218245434aa580563a340294aa19566184455a41ab85ae0b740d54a9f953e2ac4552834915552a7e54f8aa706aa2a8254fc34f06be2a7a8b5c56921d945a6012902322c9459e73f867ca2cb10e40128050a2c709bc016516188fa0232796c47d00563cb4046515f85ae0b7407240f7822e03da14bc29705360c228aec16d22b71d4c2ad48cd8fea3a1c24388cc81ef059c07b481390261fe28acc40522af3a8c10340f581ea008207bcf5901ed455634b91318d46388a2a8c3ad07523d8220ec4bf089103de292852b083a1184260855b0ea61d2c8258551035e0bec18380f701e644c22a8c301075a15428a9c5d1150930fe61f9139188210b46265139887610d47094c3f886e10c421e8c3ea26744e4899515188ca115c32b514f8daa0d94170873d0f9a23228a5c61f0c1a2be254dc60b0c3a188454d51498dfa1bec33951458056014a78ccf191d11107620e91438982156a89fd0bb22773a1445345519ec23dbc16d8448883b07a4232845d0aa21d2c3d787a70ce6107428951398c3a18843098a98a26744cc30a861f15e5) (ReplayFast.packedGroup 6 0x43406480fc8143029422d845f0926008412e80a101e604e28ddc17b178522ae01b83f701563cec4554ef59dea46ea2bcc5790f712f0e0a38fa8962b2c5474183a307621ee258ac3af07421ee2098c131244a480458a8b19085e2f0a58ac43908562c52900c48f2401489609886fd0dfe10a401b8425244710dc2168bc2a4431dc4445521f8d0a317a90ec43b18b9486e21d8c24a42714849094131826210dc90d8b17085e2f041fb80431e75486e01b8f3b07ee48662168bc0a42f175446e52158fee204487e90f4a3633f240ab84710a563d3c8d88ba0a42705242a452118a6a3ad2903c4c11741469e23891a6a3cb0f042c981c697472e8c43c8faaa2fb227c32850eb82f6148c2b8505384de057482980849beb032c0ab80e0907701cc41d432b8a624792098c42922fa116c2478493086e482c0558fb11bea00dc034832b21d608f4050830305fa07c40d48131004145f621b917d0876481c907c697184945f6214917ca41b0e8c1f24139875204e40d4520b885a10ec626517d806e02ac8be520982ae47222aec14d0b1a3eac43d8fa8883b10743a58448883b157420e855aa40f10dc62e52058b3221661df81c6807f00fc42c48db87ee111c46d520388ae119432e52018dfa1bfc0218426a3ff148428e8c04a13718dc84d45138aea15e428941a1807e068427080c9021e03f28fec5890b2a364a8fdc6fd084d429e23790a6a3f311bc32b84650aad474e22991d2a3ef11dc8fac02f2309391e8e88de89077148c3f4483188f611dc72345cb8a421474695438b868e05ec87a91f3038e071400780c306621c441c6833507660c541c5883105be1fbc41d82eb020e172c1138202a3e7148c0bd812a9cd30b7416c8140851b16442cd8e688333028c0cc828ca3e305dc3b28572a3df0d0c45251ed84b6416c12b51eb8852225a8f4c4dd0d89479e2498195014d47960658142a3c71ac435e85e0a0d73ccc83551e190ce381a8efc6ff01f20c22165c31d23690b2616482cb064a09028eec6372156096a8e0c6e50bc146562028f271c0d3a460138e908203121c080478d862e1e32872c14921c90c463678310a3231b6c8e04ee3836a3b8a8c4c4872311093e238824ea0f711dc83d5169887245a2810d02123b14176013905ca033052480c512d891644b220cc483083144e60a49194954f10f489c4a9b95362a9a07bc5b101ed37b618e8dec865b0cb481a507d804e41f2063c2d5018d36a61388da889b30e8c26c4f87815a3e1a8aec0bb2321158624185609a1716c48ae437386e6342a150c4950541432629690c89e9f11c47a751bd86fa46f28ecc46d0825171e31f85c6a3a7117c32e4e85a17604be742812ea3a33c9c20251cf8a5612942d78558a3730e84151516f8a3a15c2783c03d08863b641fb80cb0042084478351418b16436a83cc11d20f142a621b90a8912f0fdc44b4f0781963c1c089814f017a01b488dc0df063e08f2854ce07203f21944239076905f20bc339501d8b7a39ca7fcc23304053e862d285589ecb110c76c415b82b63d927c9c441081d3e4601791649bff11dc21991789b5318dc61ec33904b12e4608d8b90816300dc0588f06800f37fc0038c3d0d4636a27b6c6a3005937d601b807f203a114c8a04da99b5241146fa4f418916119a77ec42b1d653b3e13580b900f93846056827322dd001e003911a9c1f211c7594e0b81aa0082703c4790b1212626fac6951c1d37a623c91ce9a2700ac8674cb18a3a152a452c3f91f25149e21d8235135e39ea003cdff1962381c23890a91962381c23885271bd237d44d38865108e45fc2528ba11a26001c4524ba188e205c4065852b1f9203842af8b9d8dd2407a003c5271bd237d44d3800719622194423917f0872009420286d710c621741f88b9d1742148c0bd88290ae2216e2b985b909361c4c42d4df59962381c238847508f211dc23d8e0b1bea3e447084cb18b2e149c6f48439196221944238ece8b7700a42dd400790ce1f5443288470a4e37a421c8073000e344c0ab80cb0b753b3e293905f1bd132c624c847d08ee11ec6588df51c22010c3518da91ac302bc7a54527805a10f477e8ff91a26149c6b0815123a5149e77e8ff91a263db401685271b5202bc658802b1e821f443ea8e8710ce433c24c8d571c16161c7d08e070a623b3a7a0cf6d0a4e36a40578cb100563bf47fc8d131e82008c02845278a4e383c34e802c80af055c02b4f4181fe055c7a04efd805a11f423c84771962382c77e8df49ff33fe488dd1d11ac13fe67fc88631d0e3db42938e0f005a444c65880af155542a62c888a5914a382a7fccf6d0a4e383c016846d09322aac05d8d610b22165c70588a51c0d3e860af81511c0e165c6b04f6da01e00b42938aab1c1d3bf60218ff697470fcc28e847f0fd12e7e21a87c88a4f40c46fa85271edd14a62988fa08a4f40c46fa91d9005e1f4442885271eda3842293d1d9206237d401684770fa221448bc85e70faa219c31885271c0e12642c48e0b092242a433b8cb105261a8c6d445278c6240c46fa802f23b200b423b87d110a245e42f3911b1ac22e8c5cf8ff91962125477e85290a4e44747864ff99d0e47748dc8d1302ab14ac0aa8ff8a3bb14942d2849122f5446e3ea88670fa22174743847708d6355c703911b1c2218c48ee8d1323be378c65851df9aae)))) (q (q (q (ReplayFast.packedGroup 6 0x1a1472040a380aa027421480b10262487204fc131013a015421480b1015a0a746ac920a813b027404f805502623e1c67e80a3031d027602a80ad013a027c0988f5901460794290918d005a052c3998eb310963adc7e5854a81470154056809d092a3dd204ec09f00aa04c40c5809d19fa062c051818f8d0a34ba051c18b16762cfc0c78193015a125414f810b0d3634c414e863d1e7246342d98f3d1ab2005c0f6825d209a04ca04ec055032a027c09883f11eb2028c0f2809d1b8e372c2428b80813b14840bb818b015a0f7c08b816308a6115422c807d231a00b40a58733054202741238021018204a43fc88491d650a867bf80a5002a005c34280df1f82097462f831f068a08b438f8a1a83cb37143428e548147027c02a8131053a0a8401280a30a4202b414f84950326029400a8a9117063ccc085816301c2037c252880905c607942014b838dfa1bec33e845907bd2a4616b81171047058c06f42a181460a7429080ad053e12540c98f7f014a2c5c58c801520d6042c0b180e101be129440482e30c5607960f6802d1096161c0a587331ee5028e056829f1eb2064c6e28bcd1796042c85a8c59053a00940568495014a00540b180e101be01f425282df04be100c2ea822d22ad027e0988bd1179e015405682a11706028c020809f022e058c54881e5074241aa051c0ad1046028a5c1c0ad014e208e22983de85430a8441148bb9092417a411c13124623722150c055015a04c45e88bcf1b920a7c799829d015a0f7c2298163022e3d647298f871a5a2f4433080a518ba005407080df10120c7c17181ed005a08b427d814b141904c621b8055054204c23f9c4a522fd0a8641187f3054200940568f871eb222ec23c918d17061a0c28e858908f20fc46828da700e61ccc0a5854b10f221f43f488490c8a10125c1c3f11ba633fc5c0c62910762dfe4228eb29177208c3f982a1015a1a0c5c08b831bb2124c0ca8dfd007e479c0208fd7024222ec34c8de090471a743f9d22705431fcc02180171f0e02b414f82a1092a0a744114a918146005406f831d03c922ee2d98f88826301543518695244a04c485a8f59184e02b485a8f8717f2148414e918d23ce30847598c290e66052c917884a826302b46158b7f16f600dc08f90b70162019c192831f026121de23d8c6c904746347b08e7f1045204e37f86fb0afd202614f82a1092a0b5c18e906a8fe702b479c44b9908e41f2098c16302611006056829d23cd0e2e43b87f302090ce6399814b0a95074e432884720ed06864238400826307b427d80e6823b1be428b40938ea6039a02ac1312452074c54880551b92351c75985d5109a212c44f8eb70126371408e82671f5605343998dc70ca2113c314854b1b96166444587711b990476016811d025b414c67e411d805a3acc4258eb71f0221143fa884d102a2db45b880250a42052408e8dc70b1a44d48b1854b0952129c395838a823b05bc2908eb3108a1fd45b98b6f0f8e0684137808508b20ce47eb811d05c6037c00d80c1025a096a19cc16f04de021422c91a10671024e6e48b7316de11c48ce8dc7101233f4295815f20a63b045d080cb012612e4265909d1f85202675988450fea213440a85d5004a3d3c0b8825f22c6051c87a84c121f9201e20283bd9d8a194202aca9100aa1ddc6c041fd877a36120e1c17702b5015654888bb0eee009472c822d0386394c2c68055005a0eec0a69135094a07f469680cb02ae038407f880883fb16340bd91bb100a201c3fb87d51e9a460202ac1c31ca601548298d2c80ab05bc2c6802502f6052489a84a500aa1f4c3eb87f71f0243e48c04055845a2f445e7805501fe3d420e1c22d004a13040b891b11a5a05ec291919f005a0eec0a381fd0fa61f5c3fb8f81025243dc0e141fd80aa014c07f800b001207f440990f491772a443bb88baa343095c12c84c703e60cf4362412d866204b2871c629090220a23bbc0251d661754131822d109e3a443ed877691772a446c0919d1ca648c402b8d2d0a420524012822d20be211442787f50fb6014c0049181025a05dc45d4339a34a09bc12c8257023a0ce487150c9828e43d2548d20f18b91f1e25b90c883a748a409881d28e8309f433a46258e821d2c8d041d38d2a1a8c0e99224862305ec291857283a71a8c6a68495185600941fe81d31b7e010c11f83ef20be08cc2e9884d109e391c40a87c70fb6375c02a805309be002c2138a910406179c312869f0621074e5bd8b7f08ee47dc6f4907b134e375c6e885870b3611c42928ddf1d261dc40e98557248713ac3da52418bea109a864c0cd219146960b7915f1ea309bc0b7808501ce03847a882e3003603248d2482b905621da8f8c495053a222c8f880a89d173a2c3e941fd9e9e05c412f81fca47f116412b44db89b63a4a20ec4c10b5a10742ac523d8d3a306a91dc589183148e68ce8c6a83a711c42928e9309b61d040e991a0a46f11c40b8855ea1ff055c87f523589363a3a919c26f1e4d466e24a86fb0dfa0a748cd5229a45248cc6e491a90cfe372a919c697245246a4918c68b1cbd48a634a9228a45f16247b940cf819e0082916c2dd05ae038a915c5971b9d48a6351868923523772913c6a3244b1a246ee445f8ee2117a83bc02720ed3c9e0b7807c88bf169c3de41399e4e41f2086c159028103f6078830881e7) (ReplayFast.packedGroup 6 0x37c7be814520c106a62608ace82c305840d58b7482c305d45bb8161168e0b5c703851310ca2c9c7be87f714662d740a6824720c20d5425291f31f922cba0bac161069a161c5a3817516ea06a4587835316ce11dc21981bb1aae21944358f7d101a28cc02b8b5d165e053429085490a9612941af81c924590d4e5a381a9161e05d45ba835300862c9c21e851385b237ac0bb817924122cba1a9c3f71e7506a61a981a9086206ec01b90f716c6015423984ff815601fa0ddc47702ea2dd45a38b271aae21ac16c82dd037506a61a685a7035106ee3f387ff1186239459781771f0506a60ba8b75069a2d1c35f86b705ee0bb41f68b85226e2b3c5b384fb098a2d8c215816f16ba1d741df873115a905d62d0834c82c306ec0d48b8505ee0bb41f6834d168e0b6416b8175139a273c4e8838d077e142427d850716ba26844e989d502c206d43c685b5136a144c4eb417582ea0bdc17681a907da0d345a380bf09fe16845198b75170a1afc35b82d716ba1d741df8731159113fe2da81ab82e206aa0ddc175087a2c3a0b0c5a102c228a20bac2d709fe05d44e881bb16c610ac5b39137154505860b08a24837706ec87b417589fe2b340d482f705da0fb45a382db05ae0b740ba8021158a06ee01e843116cd05d65668b8505b60b5c16e80ab00422c9c01e805916ce05d421889ee82eb2b3416d82dd004200f45b3847d00520efc5ae81bb036a022c743886308620b5c8e68a2702ea2dd227fc34d09f62b3a0d4c34d15522b0c4038b0f11f613ec2d68b75035213fc16b82dd0e9906a65bb8b4705ee0bec16b8b2f03522b1c0a4817b086610e44fd8b6716c601dc88848fb900e2b0c1a688fb0a1248b247dcb0f05ae39bc5b184391f922b1a403cac31552201c47d8acd1cde2d8c79d8b77168e0bdc17d82d7006e00f459381ad16ce06042158a6e959f046c9164acd85ae0fdc1fa893316ce10ac5b148fb80c248b2403cac315520d3425288070b5a2dd2403cb4711f605140a48807165d23ee5bb8b4705ee0b6c17d82d705ba02ac59381ad0302446447d80290041201e17b82fb05b20b74734813d08ca06b404b8806958f2ddc5a382f705f60b5c59781a902f629ba561c5a706992aa61a685a715470b5c1a68a291f920b5c27d84c513a22d8c215843916ce2c3c01e8f1094532ddc5a382f705f60b5c59781a902f626d24f2c6d523890d4e89b8b66869b0d345a386bf0d6e0bdc17689e507ca2d747608b750b2e0d4c781876093cb0d34760834d168e1b0c35b8b750b2e05bc840901116f6178c5b185d513c90d361a68a29017e28ce0b7915f098a2d8c02a8a2d84f63cd2514c2d705ba05bc08d80de944b14ac734434d968e0d342cb8b750b2246745bb435385b20b5c1a98a2515a60d245664a2585b20b5c1a7835f15850d4e16c82d7158e2b3c1aa8ada869b2d7417b82ed07ca0b6416b834d158e2b3c1a98351144a28ca1a6c2d905ae0d34561835d06b628b403a8aa8869b0b5c1a4834d06962a8c03a8a28867f10f4758410d81960cfc086454f829a153a2e1c5c30bf1397637686c489bb395c2c68e5c81a7137406951a18e3e1d72505c1f31415464e0578f26a15b119c3aa90ac8947129482540d381a6128a8c0c4291aad3cde2d6874f08de47e479b865691a700bc4694ead89263ab2890c4732241456e065810c8b7714840a485ba973f00bc2408b9ea2af008c1199192a26b00bc82e48d18faa3dba2a7c7330a9d0ee61dc88d0a1f3055c80850f787ea3cea793c2751e4d436e21b842d1c7d00fe249803ea1970fec22a84630cba470432d4a0b8bc21bb43758a0a851b165c1464edf8b32394235cc6b91dbd42de3ef87e1108e1f5485ad00908093d9601e8f64a0d72e340a0504d806a4172251c4b30945230e0bc88c323013fce26081729f1b11dc7c64fd78432087418445b18e9e16c48fc41e98056211442788491d0e1f6c43381e89f9f3fac8f64fa184da19720b3c52502ce3e822b7c7310add2fbe7038bee9b3f07cc0788d9e9f1305e48c04f7f894a432a7bdc73f0d893dd6112914483d3426423e9173011603fc2c381e89ee71224291818321b53d460c088e48e83179c3a04f4d8646038a147c28f1e993aee31e8eba9e9b0a441844e8d84d23a3204ec2d701393cce1458f609e5f169c7494ec58ee23a3e1458f7a9d1b411c232918299ff169c7f94cb1886e482a619c437243130a621d842d18ad2f36428904e900f0b6416d825c8513175440340b5816a0a248f34425807a10920c7c167031d2e860158e8c97071bec33a42e385c60c22049c11702ce1304049818e97031be437d87bc9523011444b48bd891a12fc2598fad0cf219dc3b585f30d8922d6252829883d305dc0f448098baa1942166c225059916ee3968fce868b00542dd42a19cfe22d2123c58d196107961098f2e82e705cc8ad4193871a3a3a0c7c5af2285062e08b85af02ce156c0f491bd01cd04c611a91928217169c61940b1885a3902051c6e50bc5027e08d84c10a31027618e830880ab015404e8429026202c490d809f00aa3e1c09880a3031e34b2051c09f00aa027409880a3085202c47ac921f085e02b40c583f70086123c9008423117a356479d821f02ee064c0858685231a00b413280251caa08b4290814b02c601f41238021018204a43fe87f9102a21247c5862a8317)) (q (ReplayFast.packedGroup 6 0x2e6c5cb886510ce211c3ea917f094a127465780cb1f92468c1a280e108a60c840cc449d90c63a1c8138c39005637e486781771ebe30da063c125204e30e421c802507e22e645ca8f87195e01c423e802b2126161c24c8df9146a2194431886701d6211c74387d522fe101404680530736089c11881f50f861f1424e80c6a127409c61c8f87195e00ac23e81511e8202ec21c80251fd2211c8bf84a5022e3cfa813d0271b4b36946ae5027936a32bc8518df1006a409c61b843708fa467470191cd10ca218c3fb8e871186424a851d027226e30da849cd110116032c0ab853102ee04fa813c9b5195e409c4318e87086e36946ae90cf211b00042e98e46a04f10dc6f48d5d1c0e3b2c7014da58d4640346d2501382ee3ad26fcc47d005637e44d3500d8176058c8095001914632ba7c1c569186d3db601a8771092219e4339827d0bce424a7a4c7711d2612448064f419eda36925e6c56917993cce234802d082a012c7f186a30395382624380711d0e1fa400690ce9c0340f47e043e187c242326d1c15700f92cbe4328b2f10c530de0168f41005a30dc8228da2995b008c7a44c37986e32b47c1802d015e368e3518da29ab709cc32f487f880a21fc2a54d0f8b2a001a61bd0011f0602ec6ad8c371f36382413c8f33005a3cd40ab8f4f1a1e37dc70050019eda368a7f3c0af00a93f7e2368a27039628a27cdc695005907e601287d5109207e48a24f839eda368c890802d1e831a547044bdf892a2f7a166c47d0056023416691449e773d2c14f8f9a9e6710f40164ec590ce39a63ea833e946311dc2198a308bbb1b042ee4d598ce620bc39143c18782001a5f0c4b508192f7e79c863d053a005c00c8467014e04ec7b04bdb891244f25ecc477178f10bc8fa4bc5888a01a25c6c37f06de096a5bdc3a704b52aee1d682a28f1b0e4c3c64ab995722acc3078aba8a6b09bc2c1410d8a6a04325bbc15f04f202125bac74f21612d9e059865696c717248ec485b8dae218c42e852321d620ec0bd885a96af47642c186550abd112625e84491e6d2d1e1399202889317642eb8449171d18fe2f9902a881f103c20686eb0c7d2d162de84c29683124433b4b378a620fdc7a04b3584f62ad2599c16321812cbe3fb8e8711852cae26481668c7f18fc2ee4b2782de01fa591c18d1fbd2c6e2488ec4854f14b4297846509221dc4654865b0ce61d24153473591921cd2587c1c7069e091a584ca1b00ea270a2e2c21b0b8a17ea582c17911c91946800865095c3058c05b9010878b06d41e24ad9a3a619e256acad515c22b643c88b0495c31e3c3d08ae095ab1e7c3ce878b15b92b4e2809104959f1a640034acd9ff641da19ac71506692b26237874f19512b1e0b180be958b057c7f34ac38056472a554c16117552a8e1d2839f0e5129be021848f084528ce3fb8128945f356422341438a620b6416e8142945705844fdc11710470b5c16e882293f311cc86149cf8c6211bc204434d8352058416b82dd069a2c740b18ea6936b228c02a434d936a2dec1a688a316550e2616c82d704ea0e221a6c161136a2dec05d834d176e11f401589f9108a213c4248e870fb6219c0459165134e05dc07f858703d6079c1f1816b139d27e60b0834d176e45fc252816322bd26d61a68bb7004a10e41528055165611f401589b5011a1f843ea822d228926d613e827f13690d360b081170699054e16c82dd02a527be05689d588da0f7a4e7cbe10b2a2f6a1c4c3d70711050e0c6814282a7054c09e409585b60b6404a49b585b60b647b08bde93670b6c16c90a291f727e403a89b28e9b05744e641bb85f20bdc16d82d904aa096c31e82a283530b6c16c90be82c31a8c0b081bb0e9a273c0d4869516551fce3ea8eb083531b0c35b89b5035627bc3f980b9035223ec014803521ee3cec5e385e3242e2e9a47dc1a91d0e11f416c82dd0116433c0bb88fb166e3e0c5e248fb88fa3a1c045817711f62d144ea8865108e3bf48858b3491f70b6416e814308ae44223f9c9ef1d0e06ac4da847d0fe62c6c01588fb02291fce4da81ab13f6055c4da82f905f62c243f98b3507ea3cec5138048945313147374a2788da44424fdc9cd16822c244fd8b350fe710e43f949fb96822d1435f86b705b20b5c808858304ea0b0c3b08b330e6605345178a2b069228da4f7c1ab136a218c4f789fb139a2d045848a25887a47324fdc1570d2a2d124f7c863035626d44ea89d782ae27324eac1a916822cdc83d8395166926f62389108936b06ac17b82fb024a069434a89b48c8f3df423e80710b2e052429088290c8e152a4dac17917b626d405c8b1d136f10f46fb49b58d7e1adc16c82d7136e26d47938b970ec20d544de49d384d63d3a4e8c2db05b23cca4e7c51302c1273617b82fb05b20b7409e8b8d1cd12686214902e91f7433c0bb88fa8fe7165c0128b23239a28d443280ff108e1fcc91648fb85b20b745a08f8317b11d360b086950e99201e3ed91448e9b2d5c289c2db05b209b48514353886e41da1a6c4c52459072623790948377228c0b0417585261254318867682c305841fb8f3b168e05840d48b0f02ea2ddc1a685870052010c59390cf1d0e218c21e917283530fdc16d82dd204d05865b38161086610ac5878b63098a2b3a0b0c17516ee2d1c16b82dd02c22c3c0d48b751c0e2b3c08d8865094a) (ReplayFast.packedGroup 6 0xf7c8d19011164e37546a88d07028a001c29085971356377c399854b1d6e21a434191cd1be237824d5c4b923b636da25cc4b9194a015486084b9194a38146a889ab1baa165c0668ddb00ae341c0a4852114ce370c83d88651efa152c395807307e211dc414862700aa11cc78180750cb9299e25c8ca500aa22ac6178caf1e0526ae066919d1bb512e60668ddb097246746ea44b9935612e46a849ab88fa03346ed8597239a219443187f71d0e230c68385311d6a05dc6fc88e519fe30ba25cc9ab185e02dc0668ddb19fe058c25c87df10ca23947c681771f9526ae0b186951bbe32bc840480791ca37cc7c641678982059a3e2c63d21210cd63188491213d03360668dc31cd237546e68589066a32944d58d0703061f146178df9100d1f163e28d51019a370c4dcc0b71ffd26ae06587c51aa2058c19a8ca51cd237546e6858908f203346e189ab08ae40ec617802b222236dc4d3843910ca219c4238fb493571f146a88335194a39a46ea8dcd0b1203346e18f9f02ee26ac81d8c2f1bf244446db49ab8f8a35447cf8177066a32947348dd51b9a16240668dc308da36dc6fc8f07185d1f167348dd51b9a162419a8ca50ac606c42da89b91a0e1f140a68d108f8b39a46ea8dcd0b120cd46528563036216d44dc8d0702ae032c4d580bf0f8a3dfc83047c583620cd405f8ca5030237347348dd50b1211e428e80cd1b8621e4743885d1c121f1404785730c4e378413e8765091a19e24dcc1810362158c0928149119a069c4018879137228040e3824700ea05bc5338361000d0cd60668dc3066a201e5138db6866b37340668dc31cd237544558c2f1c0a35442c48479134e2194431886b1efa1fdc4068335100e341a19ac85d0a3a052419a82469d171c9c82d4e699e6635447028ecb1b9a3294617847900563a2c0458e690fc13a2e0bb81831d153cce6e68f3308523f8c21b8db69e6703346e18f331e83074c6f44f339e2e36da066cdcd019a1a246f04ac39e060152330c4c123610336066886510a61f7c23f8b85170e37345618c2f1e6635447a88ca5210602ac33080371d82439c8c08dd49e67058c05b90811c1b1a546ef4ac388fe10cc8278de9093235442b48e051586329225cc8471c19033606684b91b6d3ae601a8b2a9d17056c68340cd819a20442368445098a30bc8ec8eb91d16354275cc5c902c6045c04280e704be0b7c0118233040d3a2e0668429088a30bc0178dcd1d8a37a2066c0cd073328a46db40cd8732211c0668399194a00d44238dcd08562cac6a881631c1b420477e8dde819b32946e68035082a158c2158b2b1aa2058c08b80b7185e45fc2528f3f01c2341c06680c9030613a46fc85870a210e6623f8e051aa20e640558dcd185e1644219802f093228a43e48db6873338146a88ec11baa3df41cc816f000e3eac7818dde873342041cc4e0582c627e4056839980aa40446db433582f647cc2b981c5038e0e641a78315078620f441683349c070e8c1f34df197be32926f3c02f1461369623291b29abb0fdc84a84df08ce18d47e647c59d0e11e428e80ab0f8a3292687c4391a1e30ba688d053000d343e2158cffa26e370a657c473100e341c012843b0ba608cc6e6868920be37844268845109e20543fa87db1d3245140298dc3194a002c00483f7015a3a441018d5104be391c6ed89cf010a37540a2816f20c60d440034c399d164512403c233004a10ec61c91a3100e41dc42788490fb6219c74c91451b8632941fb80ad1b9a35443448de91bc2431c6ed4807804a10ec6ef8fe71cf63294403884e987311cc6ef86951b991ce618f87528cdf1ce4353873c879319bc75c43c787920b9c1e34425807a1104828806b09da40742124bcf806a433c7438863085237a2595cde91be6433a234c46916550f862d983e096ef11cc5bb4b7588de2dd24f2c35513c90f1618a83c497370fd4865418b8982062a5ccc59723f9093e00c824e972f055c81042cd8b4a0b321c4c16907112e560658fae866b0e6419a40d38a66034a079c03901e52d3e0b08b4e946b0d345e74a2f804e3e2a3e4c43b2309120624087c893c7000c87e49dd88ca44aa063c0c70059221639084668987409402385bd20e2130c29783b48f8b06047048665011d12760bb8cfe818f031c6f3846d222212723e1ce87160912760638de7072a36946f88c39086611dc7fe80c71bce37c47998e0287c713cc2c24345822e131479f40c78d12031a166c5251c09031e8138c391e8212746ae80bb08720ff470680c7195e0d140cfc5d313b9031e70680c7033e409c61c802b08fa161c7a0849d1aba02ec21c8025108a213c4238e870fb63fa4166816b07c6343c701419fa04e30e421c914c818f409c61c8f41093a357405d8439004a0ff40cf8865108e45fc20284a50b92031c4f18345195e37e40bb8fa4868b0a4c517419f893a35748138c391e820a9421c89a722e611e40cf8caf21a230da063d02718723d0424e8d5d0176031c68884390b5216bc61b8e031c0e21944318867108e3a1c3ea816322ea0d147a58cae893b409c61c8f41018e344424e9001033305e46fc40c7818e35740cc849d8b22165c61b919d1c0506660ab90271872031c6ae8f41087206640578caf093a45ca0ccd0271872031c6ae8439033245cc6f48caf110a30da0ccd0271872031c6ae8f410872))) (q (q (ReplayFast.packedGroup 6 0x13640e782c3057e028411181ad205a17f2110c1f101aa382c10a82210f93329473a8a99160d1d6e1908717822e0f92322c32105ae0fdc0228e0a8b63088470540a183e2010405045658aca16c4306862115e116c62b28a850c162a5a2b2c6010c2a184c54345598ab21594524856d14a915962b585691499156650089ff0ace2822261c4c31b6a1a0c6d644c38d3a1a147124237884e111a10ac215046d04661098097157501a60348d4102323e6c1ef8473018d01be08f844500dd128e1f78ab2839701bc81e8e4d1c0101a608c80691d823682034c02d0396366c0348c9700aa046478141cb88da41547ef40698232074c6cd80690852072a034c1d31b3604640348c21087a072e65790f919ed01a60e98d9b0232046c03490510052367423e8431239a2cac4318c371d0e214404685611eee09f42f38da7031f18f45a04119823200b40558c97016e35040c78da10396366c0e9c43703a647320e5c395023300b408c86891b4d04660e58d9b023201542ac80be8233063c6d081cb1b36308421c8025023230dc7038865108e10142e484730c623aa208cc1cb1b3604646ce85590945072e0e58c21031e36845b08b5d08da39bc45086eb005a130c6ce84330d2a031c3448f6f1b4e1f544338e07186e12d42488398898700b40e588a11cde1bac6108b6116ba10f42618c97015a29bc3ac8d410b7a133c24f86c50e2e063c6d0859708f2381c431885d21d645bc67b81772421130e0168c21087a063c6d0802b098630dc7628e068987072c4508e6f0dd611b45b08b5d112e12d426141cb885230840c78da10396366c1f88025005a111c2ac8d41017e128c2cb8fe7186e11cc13984790a3a381c723886510c6172479a8f7d028a055c2a58cf70e5620ec313865e8ab31a5459980c689470fdc01680bf1fce11cc1398b6116ba1a246d3869f023a0a9c00341e98ba608cc74841cb88da10fc0e5418f831e366c0f485b08533008c0f5c2330a4d07a6238841503d607a40e541eb831e3f8c6cd41e983d230dc01680b7015635045e78c9683d316840c78d9b02e213247f8852507ea11c40b88f0d09922d5c2ac92370b461c6c3ad418fa33a07a40558c97016e35040168c37031e36742158eb8831f07a40558c97186e00b40f5818f0b5a2aac06341eb83d202dc0558c97005a30dc221818f086e128a0f4c02d184210e401281eb1a8202b464b802b0b5e07a4166904b186e33dc85b917483d307ac6a085af184202b464b802b00e205ac08c8d9d004a00b421c864507e22d845ae84a522fe211442481e91d0e219c0e891610116269c13e88ad186e15942c787e9000e199445e8da683d704646ce8c21005a06c405f8fe7091e0fdc012843907e211c429c8b6116be2d745ad81eb186e37a47238865108e45fc252829919ee14ac0af80d3215a157a38bcfb9186d191623d847708f211f46d38d9d186e325c1fb89cf00a916c678b8d9c894730dc6a085910b623fbc6cd8055192e37a40c08b2b10ca29cc0008847034e128c20145b193b602fc7f180551b35063e21b818f1a8214ee8468b2a831f14ec6ce85af0886063c7b2809f0e9e21ca29dc437006a2cac7658d4089ab01c474387e90116146c894438b8fce344a18cc43b1d610a6623c859110b637a2094c48322ee3db426784651d25046608c802d08ee308421782990932161c094802d08ee10bc012802f07e6467461b858f000e0c64422884f10a21f6c1c543198806101425285c9209616c467b80c700aa19140808c96853330845ec802c825300b423b80251b4206c4217802f07e60a6461b831902521f4c429838b80a618348bc412996be2d6c3fb88470806101425284a9094e14ec2a181630a52045c0708cf7018201cc831812910520e5c2dc87171e390c6623b8025085e00bc7c68a3110ca218c433884710a21f54201904f00a6129c07683190716135214cc477085e00bc3e48e06823300b423b8c21085e00940178d410532368408c907a853330846a08539005a009423b842f07e62d7c5ad919d240e30dc67b85911c8e37a4432885b053123063068e988c8f11f40bc90e50116004432387de8ef306045ed463388fa21144248e8710a2219c47291770ad2126211cc28b1ef108de1088020840f1c843bc41eb88e6122c1fb85a10a4a35742338b8f0c6612cc25f90a6823b125475540bd823e406c11c8237017a065c0c891df023a230205ec11f017a204c0f58f0f00d107fe31b8258800b081c00281fe8e4f1c9c8f64d07845e08cc6134cff9a7206046404b9f8a4201cc5cf489b8d623b42360c6c10d7a14da328cf7d11361942617c3fd185d0a2601382889533183454c4ca58c3e18243088a96985f17442e98d6a970f05bc5164b8585fa0bbc11d49ab84e63d3a293c183154912e6012852687330fd412990ee819b12e421480cd0732376a2a4c4b9085203346ed8dcd0733343c1cc44b99b9a03346ed84b91b6e11b470685491baa05c4264852516ad152670682731c1a12e46db80cd1bb62e145c3858302c635442a48d5708f6378419a82531f4d15264d581571a0e058c6a88caf194a02ac61780cd1bb6124c2cb852100e6051470684b91b6e11b41fa8b85170e21944338f7d0faa152425291d904a60cd42338eb11bc2189c006847b105132be23e8b2f2399299e0b78534935712e46db846d1d82) (ReplayFast.packedGroup 6 0x21c446484ad0d561cda103c2071e02197216ec4a516c50b6e2f086568107020c2898412835718a42448860810728ac3e4802d07122d3c32185f908261b0c35b82f705b60bec16c82d704ea178c2ea8083167606ac4518255165206940bc89bb14e20aec0fb8a608357104c13a8b4f035605bc5e58149143d020e16c82dd0e9a05747f3814108ae020a1c4c38908251f264fd8413114628ac13385d50bf21b0c35b86430bc62d3c20982f705f62ca44eb81a5167605e43adc26b14d11d6601581008a27144c51a46bf9d0e444a322ce8722e9183e3b88f948bf313cc20945d98b4e3d122a3c50109f61efa279c5470d7e1adc16d82d905ae144c135900f146a095415e81ab14ce1d84279802c8a8f405c0b0441393f6104a279c267153d104e0b08b6e882302ec12243e3815e09121e7c58d22dd06ee16b82dd1d4d025604a81ba8797183c4c7439b82d240421ccc39b01d620921cbc5d907310df60159168866f16542cc8d648643352c51c8d4884770fd41fd85e0846f1ca4452421b87ea115432e85e281430e8415e83ec80830284020837906f608665c3858307dd036e1d2877c81ab0e943d583ec813b18c456c40598d361a646e2404181b602843ad804100b20f641628eed2265016610c80a106f20dec042875b00b20354020837d0642086c04e82370c361b2a11bc05f066e08ea04ec09d112d086e050837906f6021422b84530eb6077402085f9064208dc1f687b3023608fc899421981420de41bd808508a61d6c02c804108220df419082d7072e086408d81dd09e6086c61f423787460e941e783e28437107c3ac84210dfa02fc1e58044843328f4572854715e90166050837906f601f408d805908263f9c0ee80a106f20dec1b5808508b202fc15e825880b308640208411014203542fc841306f20dec1b583211c56021422a84591c3e016410d83d90d3238ba10dcc431b5e098c1168a7d042a08ea10cc0410822028406a85f908260de41bd836b0642021422b915b0432174471540599766016210cc08508b2115403e81dd01fe3f9c2ea8bdd1b12394c69a8cd5004e05e410c805918c9086623e84391741016602c8218813b02742a3854315d90276573854515c50106286875b008202841bc80d506d60f2c162809d0dfa1f2204ec21d01390106050875b03ba0c8427b850906f20dec32280610b0602142298455043602fc02082368c8b0de41bd836b06fa19141d08a0c8c8b19143da83ec8eb702841bd837900f91c5e02a8db2872f296c1cb421d8e2e07c410e82548d971d6c36585450a82283a3adca8f152a150c50d471783e23f1c12d46cb947e284a10cc259074208622fcc11b01421b2c0f083210a12142c16b85ad22661c5c1e58e810bf11c5e5c283ec8d9702841bd837d01b6156a1f1c3e30b69104e5c380a0872f29645228541149d0cde22a821485fb0e5c19b42e586b24712050c32105ca028417e8716864f23e4010424d88d6104a050c0d9049a02840ee8ec08143093417280db07d602843d789da8143093405082e507d61b2c06d85ad0ab61ce419346cb849a036c190858714e516c650a86111431156630a8a56864f294430f8a12849b2e743ad80d901420e8c32282e502363b1c19180db10b6172452485b10a1213dc12685590d96291c5028a5d14961b5c19346cb8d96186450789f514362844193c541064d216e06d8321016629245228a59142a16c4683850910b52926524861b2149292652b8623142928e62c685891a8d16c62d88a3c90b71504126ca51149e186450940a18eb60e8c0508145239209322fcc5f910b509360a28a3908b2021452482e5028a28e422c846306421d6c059807f149a09347054a4d83c20fac3d9850900b22e148994a3986420b9452481e107d61ec451c80b3149a16b452a4a4d88e6195a51cc0a11472096405082e5147229240f083eb0f6616b419080db149a2904059825f05be09740f785d51d4a10a4899811b047529ce3a9855a94ab2954063814d029633c252dca5b0a8615145804a5b95fe151c5814a55818e36240a38d34949b02cc8ec4a0d941a0212524cb9d022e191417283eb06461ed2520ca491482359c0a38d169493379468481491aa529060a6814b19cd28fe5468547152928ee22984570b011d6e172875a94730b9419083a10e2d28c614281f11f8e097250bc047091a4902506c45904b127fe0a48c7a93bf031c567802c93b71ecc2ad48bd8df21bec3da4897947229042a08a3a90770fd42ed46af8d5e187c3048a168d5f28643068a5a8c8b1bec1d2809c8bfb0e8437e821f013917e630086130c222be2110c5c90c2208822d8ca0d0c3228fa172c32105ca1acc3578323016602842d8809d074a191412f85fd0f9208e42fc45fd86420b94359832301660b1412085fd00ca20ec42dc85b0c161874583485b95e61824578483b8c02184c4ef4645874a0c8417286b3064602cc32282bf0482019455085fd1572180430b8abc8bfb39cc2fe85fa8c8b0e9419082e50d660c8c05987c90bf617e42fec48d1d1d16c619080d5064602cc05085fd042a086c3e4413da0d604f210dc21b0b6117f600f84630bfa0ae412e45fd8f92087c2318223803e0972110c9150c2a263a050c321073e02cc172832301b21abc358809d1bf607c4322875b050a088422d801908aa11842318ecd04ae)) (q (ReplayFast.packedGroup 6 0xf6c57e80fd06462b2a07ec30f0daa0d9477440ef841203bc565810f008103be2858aef01fa2a2c18680ef04161ebc0fb8afd1f1e1b543c1830d09f214145758ae90936150425682fb0d8621b41b1835514863b5455b8ad1238629dc0fd813315ee09b444d420b81de03f4545830d0a162bbc194850507d213e4574834715d61b6c170882110e246444d68a430a820e0c57e40ef81fa2a2c186850b15de0e841d1839f157e29dc568820b0a0a13e40778ae915d6470c37b882a81fb03f40e7c0f10d4d03f619480fd13c2017c1628b8507c903f63d78afd039e1b543c1850b15de13e42828aeb15d2126c2a084ad10e2231c39e89e50c9e03f4568421f855601a2104c1dd13c1073e1a3836306aa0d9455b8ad114860afc1cf83c281fb0db455b40f18dbe2bdc3718acb0dc22ba436e8afd0e0a03c407e8ad704120d1c1b18355156e2b441cf873503f62a2a07ec6e3159603c44f9830f0dc22ba438282cf0dbe2bdc36e8afd04520d7c6aa881b10421f3476a887105d613c457785410f360bea078c6e115d203c453b86dd15fa142c577854109f22bac36380ef22d503c638287070dc62b2c3708ae90d8e03c407e8ad70746073c26c83ed068e0b841868abc81fb1b8457480f10dba2bf43718acb0dbe2bdc185835f0db103c607884f915d6126c36e8afd0a162bbc2a087070dbe2bdc3718acb0d8e1adc37c881b10421f344168871119246442558a4305960ae455f821f01fa2bec3038a8a85971c143718acb0dba2bf41d183a915ae2b4456c89e485731c1436f8af70dc62b2c36e8afd05722b5c1af8ad90b9e19ba15cc4d9068e0dbc40f420985722afc3718acb059e1b7c57b8afd0da627cc18782e1103620843e68ed50f9621c4464820905d613c4577854109620b2c2e7873a85d727cc36984a512c6259457585110dee126c076870309ae26b42c385b908fe1474850857284133b543718acb061e0b3c3598a9f0b6e2bec57784f115d61bdc4548399082a08242fd42299dda2b2c18782cf01de0e440da837515d21b8427e84eb0e162bbc5758a8b0dee15a41ae8afd06be1e6c1e28ee3107e08a4175435d8d520d1c1ae834914862b442aa91a086eb3bb4565830f0db63e743f6881d05c235541ad834915fa2adc56886dd10e60dd4545865503f62bda077c0eb01de27cc27c8aea85730ca435386df15c62a2c15c903495c7185457b4ad9865e142c7708aef0f362bf2419c5550bc91ce61c28738903f3b5c5684735864a0afc1f342ab86520f941d082ab157d0f0e0ea8f8e865b0b0c4f042e5864a0afc1f241f787b21e0c3d987af15de2bf41728ab707862afc0fb832d15150b9636a834706fe0db45218ad10a8a0b94462881f237d0f0e36a83470c9e0f0c521836f15a23b5c38888330e690f0e2a2914e871f0e3c1e14acf863a0de41f24abd95160b144f04abb9dea0b8255cc045084d2aae37086a6954308d45524a9f8dea083c1cc4a9980c608fa54bc31d06f20f9a10fc6fd043e0c22547cf2124192a36339821f0cf12a1e1418fc2881b11ac2064a858b8a17ec1fd802081fb084c07e441f8dfe1bf420f42ef85e60bbc0d643358ea209c4654425384a60cd2465c275119529ce1fa83ee94e30e7c1d0825c94bb297464547478e8e197252ec6a3190a2974530c26d1735297600f8c9120721a0c64947578e7e1d2445247478e8e1d5c4524a5b8872209e012882694af07c414a91d6815309cc31b8495053a475c12c8017003e02a409d8a1294ab11cc0ab91a3148e02fa528c4770866355a527c15d04ea160a526c71b1ed521fe32e865b0e56172443f470f8b263dca356c3a3035916e6368870f0b721ab20b6c52502d9292e23e808b1be64732524cf7d10523f542a54a4784f23cd2522c5c522cd02f622285a9017928fe24888451b4a276a51ec57304fa1d9433c4a39815e4482519c26300d128ae7e7865c9433055c8604a138c6e11cc2334a118f561dea17ec71105f904be0c191750a4604ba507d13b22e9283651987de93eb1a8c6c049db88562114424917b10ce161c7c649d780aa02fa465c16f0109225e466887883f310e401581f90fc245822fac025204645120f4c1e919d5108e02385f5084507a60f486a319c91cde13e871384e6475a320c4730c8107a60f48bf70e260e546734713912e33a438988a318ee33ac83b884510a215842f38e870e6e417467986950c663a246788cef04fa18c45a0489783d22fdc430c03d088602e4788471399d610a421b8a2919cd07a6675843d19d61a246758cf3114631dc01581e919da218467886311d621f443ea869f1d0e219c67a91611c0e09f438948618d2a33aa0f4c1e91fc2339a42dc171221907a667581e90d2a33c20f4cceb114631dc015885b22c209f40f4485b99d6228c63b802b0f9310e401290b683d31f2413c8ceb0872475c0f781e88f9309e42398ceb0872009431b88a318ee00ac0fc87e122c209f40ff909b0cba172488684050712213c1cf87db1eea0b1a3a6c4e103491cde01a88a318ed1c4e8168cee8c5f232c38987cf0c5e1da2361c36505f51aae1cf87b106e20fa2353c3291e1503f61d680fc8bc7126c25742cb8d4e1aac256410981da042207dc37b059503d607d80f48b6f03ac0db8f9c820f03b4083451381da126c26b8eeb020d0e261bb85b685f71b4c17088210f9a) (ReplayFast.packedGroup 6 0x26448d68eef122e01344cb451389fa0b5c39a44178f0a001a026c04d082e144a39ec78512e51cee3c2878f130d1cd637c846308c2007428586e3114a1ca41cf8ded01c11c4e2e9832c8c0f1d941ae832d000e181c27e89450d9f135c283894b07fe250a359c97307fe26421aec35d09ae1acc196800713221b3c283896107fe13f44b9470792ce264c1ff89748e070fd41fb8c3e86bb0d7400346db87fe2602303c60712a625443c389488db30074072850501bd1b5636e84ad895a12ba367c7990f42261a1bac375000d1b0e1378e7e85d71e8417546b38f32001a356c3fb07ea03a2354c3fb10751a9e003801d01be03940f0850507310dc6231801f06e1196600f8fbe8c97192c491459d88aa01fc16180848aeb15d4772432d800e16741fa86588443088419646598d261a7c711462386d6096a30dc01d01c5181e303899f0f26261a303c79b0f12262a265c46308aa0e061fd83f50996195a1b8c3710702096a302c2f11d85180e30d8623131d16e61fd83f7131a3afc48845b7932a18444c6459d800e29841fa86a10d3e36b22aac34d175512be37d871911490f2e25783cb12b512be30284ae8a23111c03080e28a1f0fd41fb8063088d13661fa83f71b6a17b46d544d787f60fd4265c6df0bc112c62868066895f180c4af44ad85da1adc785440f92be0f1630f890c866f0cdc70f859b1acd0ea6231846106522a8c1f44399873226143ca898687331e5c3ce899a872f25643cb8960872327ec554437b86f61e443cf899c86f7254c3c5894e86eb0d744a88795129d0d763cf879913350bae3cf898483f318243068914814b18044a6400785d6118400e80a51b0a2f5c5ea837503f215241ae807504de001c1f583bb11ee051c0a68d311cae05048d884cb23dd0d7622a808502de07e42a480a506ba39841758d85000e0fac1dd8265123d07e605281f906ba0dd47f38cd11cc20fdc7218463003e02e4614826b04ae09f47448e0f0fbd0dd622a808104d6115403f8081014a0bac6c28549219a23641dd916286bb02941ae8279170e2f545eb846308aa0fec00f845b0cb619743728fdb1fd61d721aec2730a9202941758d85170e001c1f583bb06b90d8e8818944865b244430f898e83f302941fa8e26836b01d412d40a585d60fd41fb86a30a9202948908a47208a09e405781b51c3a35bc6258cbb08663d3c0ab8e2f1bee347a0dac6a30a92029489080af04f241141fb81b5065a331c5fa802503f22124433907b1e9e3362196c6a30a9202948228279224202bc0da83f7185211f41968c57004a07e4422884f10923a1c3ed8867022a42640db89a6865b11f43518549014a411413c9121015e06d4523832d03f200947a7815718d2302c597907a865b0fdc61480351656118422d8845109e21244ed8e870fb6219c63788e51f1a06dc7c841f98d461524052904504f20fdc614846308aa10142e4865a836b0fdc61482eb08aa307c52e8025036a10142e490670d1236620dac2eb07ee35ec230845b0c66276c6c940a58d46152422a88cb0d4615241fa801f014a38dc81c86831c7102960da86a30a920cb405c8375000e0294231801f04ae09f41338c7303f233820dac3f70d46152419680b918520dd4052836308c6007c12b903904fa0af448f802706f631cc6708f2d036a07046fc437b8d063acc7278f1919c50dd6351826b0a910db61b6891f06a224c21b6c34b0692246a114c46304510cb6351832c814b115400c845b015e0294040807f056e092413a88d911ae001c1a788e302e21d7a1b1c2eb1b2e0bac3518549003e40e43418d9886bb098448f42eb87ee0bac1b1835d016e30a21aec35d0a920bac1fa83f7016e111c11f822f12190d9601282ce86c70d742a483f707ea387471382eb003e02b405b8cbb189600d42198cad0fa23a1c744869d04fa1c4c71b435d81760baa13bc46308aa09dc3a3432d8a92115488342fb87ea0fdc17d42eb87ea0fdc17582fb987e236a175c45520750b862358396859f08cc21d8c38859702e46d142b981da0c6c77c86f085571a643468ddc8523116420741c98a560722114c01f04b5087e23f80350302022c105d0d51f5108265248864819b1a7c06641fb951a3b9c33941f7892219ca0e7c6f90a1d06f637291dc82670fec7fa4107852240b207ec3a1057a03ba078c31b0d9e2aea077c1dd1f1d03ae38f876081d31b7c2ed40cf93ea353201cc039019d027624d810710de12ba04bc0f10d4e03f407587af15fa04cc04b89e101d22adc32780c7005a03bc04e8a8a81df0b14351806881d303f404b89e101d60ca4161821f07ca4104545409d843e1a2415e809d1abd025e09987b315de1ebc57e878301fa03ac07789f307b206f4565837b06f20dac5218ab715a2151432787110cde231445f88c70fde20b444982fd1dae29dc55f859d0ac6278404b80e9034e0b9c0928f2281d316742b186ad017e03a478941bd81de073c4f941338f662bbc07789f3037a290c099837b1596073e18781f682671ecc57780ef13e606dc53b83a313c21ebc57e80fd01d60ca437c83e5058a0b0c15e8a8b156e193c0638659013a00b40b08591186e2a448cb860d15f503f61a380eb0652073c3d78afd01fa2b2c1aa836315a22adc1cf832d07c903f61a3832281d703c435380ef13e627840e88a7701d6075c52181b10f5e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab4157890d124e248403381e304921ce4339893d1266046438a83c5061623f43b481b91e3d03660508959019e250c3d0800701d21eec3de86dd12ce0e4c5c083fb07f2020c3ab87430d8a1c3438f893d0e8e24cc078895b01b20f1c1e2815281b3007c00c801d037e070419380d911d503c636e86a881d3033c050895912861e84003846308aa03c43df8381019e02844ac89430f42001c07887bf07f60fd4074895b024e054e30a890c824f019c300895c81e303c40678943014225643d080070f46188c25740f18142256406789430f42001c3d1895f01060ac415440cf81422564035801f0032007406780ef03c20e943d3800701e20b641768083127a0fb41f386a503a2075c0a98b3b11fa049c19342a98c1a24320f0c0cf12ce02844ac878f000e1ebc0f0840e83c70fec1fb86630cce39dc4ae41e18f1e001c3d786aa81df03bc03541cd857a0782078c7a7095e001c36e879d12bd033e03580cf01df0af415f40cf83c6033c4938961009a1eac4af83f707f639e4304895c819f1b544b0804d03c61eac4af86c9074a1e0c03580cf01de23ac18d88af105a07341f282f1064a03c417e41cd80d6118400f8019003a07440eb88fd064e04fc0e68e7f127903c61fd83f907ee0bcc17884e90ee217fa067c961009a078c3d5895f0d92028422a83a50f062564231834707b60ca4475831b01e222c432e892110be193c06782a91b92165c337432992c201340f187ab074a0ca236ac961009a078c3d580a1074a1b54194c329081d0afe15f806a8dab258402687ab0a2d03c61a38acf01e224ca194c06b058a118c22a805f03ba3e3c05f805504f619720f1c32903c62432367c6b912b90ca64b0804d01420ca43da43c586920d2c49987391241028605083c50d57257c306c3fb07ee182475f895c878b0284194c06712ba135c300895a814324341e2895f0142258402687a903c71ae4306895c81430f144af806b08c6007c3d680070daa259c3c8894303c60ca405086ab04b91ade04182a507d9188e1fd83f70d6e1b9431186ce8e7b0b5c37486c486b70d6c48e43c7805a1cf41e3474786922254016873d818e20f434191b68e7703ac12d42eb85d625243ce894e8e6b0074731471385ea0c041f247078dce12ba36dc42f18b51b3e1fd83f90cb2088437e86b90dca3b7235cc3fb07ee192c2fb43d18cd60f42182c30505f21d5a353c46308aa2d9a334c37f08c6115432e8a7286b30d6448b465983f2244c30f899485fb0bf40fc89128c97118c00c845b003a0fdc5468a850ce5188e75f859c8c0f0fec1fc82d71cb90ae6474894f0572251a2dbc6f90df61eda2cec5b70b031804304898e8af30154711451387f20fdc07c84e886370c6c37844b19c3610c47124423879616e44ae861713290ffe6d685d51b910fa61ae83f907ee03e427485a70af10d761ae804d12a10c3e026830f133d0f7617d864b12490bee327864d132101ae1fb83fb00d63afc46f86090c02238426b88dc80d70f7447082fb003201aa1eec61f11a901ae258806a87af15a44bf43d18cd226621e6c66712510ea61af834f125d0d66484835f12150bfe306898c85fb187c17f41bb83760f7211bc3a5046d0aae35282aa82db168c0b641cd86b20bf207dc1cd01f5035619480d4873316844564119857604621cbc08307210dd62468422812b274404a404d8e5601321b7c43d216d0c362418f6c854f115c153427788b22772058c437016107561f990e2812f0534902406787f60fdc75f404d800e1e540ea8007061e013404b83a500ce09dc1f682f1064a0bfe1fd83f703f217ec4ca4277809a238413b81d5057f118c00f81e084ef01340ea8277057a238213bc04d03aa001c1878097074a019c1f683f707f639e44ca832503f107861618256812f1e544ce404d83c213f40ea83290df2019c187832d009a0ea41f482f7074a229436f85070e0d01360f0850703c213f40ea830f065a0fdc13b8513012e1c1c4ba8939235a3bbc278850b123226644bf88f5061a013213bc1d50652019c06a816f0b3907860ea8aab000e07841cb806703aa0ca4187860701aa1be41d283e9065a0a9404182770d5a0cb4003879704471b6c4b541e18a1a140400381e11dda1e5c49a41e185be186a0edc50d03b507561ae800703aa1e5c4a441db8a02038a0eac37506ba13f44a286cf065906360c181e880cf0d741cc806709ae1c4c4a540678732019c0ed84fd003a0784070406787320c3c23083f908b60fdc03382ff05ee0e941d1839f046e0f344c58941120a160437184e9127225fc1aa8f8280cf019c1cc832907ce118c00f818d04b60dbc231801f0c461a9a0c6c06707320ca41f3837f152e1a9a033c067000e0c3c30383d107320ca400c801d031a28443bf81d514621ae20eac46108b606448e3418d88c6196415b822300cf001c187860707ae0cb423083f5003e006400e83f71cfe3b941d5828b164606347df908f027e0b0c15f81d500ce0ffc22383968c0f1e5c4c543ff87fe1cc43978c65085e39121ffc0c7005a1cb42158439189d0e661cc8795000d0e66003835d129e181c1cc430f800e0c3c1ff460783c6238220bc31d073e0dac1f4423788c61184180839f046d0ffe3c5878513350c3e3b280070c0e1cec27e873d0a26105c49b832d07ee13c4283850b12fa258447983ff061e) (ReplayFast.packedGroup 6 0x15ac0674243800e0ac4196416583c206e406a88a501ba001c196875712b2090c2c481650563054c27582a992be187c1544165800e0fd434a8e3081bb07844ac81b901aa2294121800707ea077415880dd0b121a2471940dd8372078406a88a505620fd4121895912c2151447c80dd000e0cb40358e210b1a35940eb814f02ca250c3dd8e7f075200b2158c007065a054c3b692428487001c1fa84c10477387c00383f503ba086e3448e2c83c308ec1fb800707ea07845d381b907f613f40f186eb1d92086c452423b87ee001c1fa81e10c3a2e9c0dc8e1303ca1b84452821b0d2a38620f2c4971309078603583fb07ea0fdc0f28505187e017c0f081dd0bee2a6a0f0c1b9000e0fd40f283f7187e047c554850503c222920f2c3f507ee30fc21881e48437001c196846308aa0fec1fa873f05b507961fd83f5098e17841fa8007175606e426388a5003201b419681e50e0e1d5c711864b000e0fd433f8e2483cb1154003806b08c60fd432b8e2307ba0b0426181dd800e077419641e18dd6078a0eec76b0c9506e600383f507ee2ea407d8431175903ee003846307ea116c37e86fb229225744b38667177d035600383f50721001e035800701f6018c06a40e985760792050c589100d010623b8f8d0ec6106a003c0e90372028400385070441001e003804106ba16dc07483fb07ee1efc3dd8705039a17ec2fb82f90ed622920e6c2430c02185448941b988520352074c4d701d20fec1fa85e10dda1bac035801d07ee144206cc9710a82266a026ce5b1cce33746c88caf1a75010606a81dd01b201040dc80d500d607840eb8007039a01340ee87b5074a0fdc10d82c306fe0b941f282f11dce0bf210dc46308aa0fec1fa865d1d91078602080d50a06001c00e81e10dd6037c39a80b308c60fec1bc821a83c3035406c81dd8a0201020e6c041000e07344cd850101a9073600380410e0203a40ec8917047618644c841b9808213f427d80e8821f3b6c12e404180d6118c00f81cd0082077415883a5003200741fb8f2507ca0bc419281e08083118c00f801d0372043c0208b8d01c9077603581d7003a077407042ff80d6118c22a82c30cb90ac6003806b061e0ac43d980e90a1e1ae432c42f7803a038c0dc8fa28563035403583f507ee0ac4176c061088d0ac600382b10f6a0c3a16cc2f31f750ac6003801d036b038c37c846308c20b5c37188a50e520dac0da424385fe24420dcc01d1e8d06d600e8f4c81b30fec1fb859d1d7e0882041c063058a090a003c00701b2020c15680ef036a06e2077c2d90e3e0baa041c08303720e0c03581d701aa018c162832513ae0fac15883e4810706e41c1806b03ae020c15283eb0e2603bc15882ed0ead03be03581b903ae0e0c04182a507d61ebc17b408383720e0c03581d7010603bc1f587130f5e1d5c17b42fb980e319460d8caf17e106e600380d900d6118c00f82fb055a073400380d905f60ab4231801f14e2001c06c82fb055a0dc40dc873507c90bee06a806b07ea00741fb84470a02018407042ed85da020c15283e483730fd41fb80d500d602dc22340fb85f60352003c01d01f606e400341d98a1e01aa003c01d000e03ee06a850909f60382003c00706161ba42a9838708c6007c39d82d708c611543ab865b05ea02ca003c30b0aa601ac0ec80d501b2118422d80070b6a141c277858501f60dea185c0d50a12007427d80e285f70fd41fb844685ef088c11042eb8df21b7445242af86da24ec1ad892e84470fec1fa80a2837301d403540d981aa01ac28781b9044603641104223803200741fb82f903c32a1417e41b98dba1e8c25640d580d6035405b81b882a7118422d876d0af5035607480a100d6118c22a801907ee0bdc02681e104460c3c1ae832701aa2494162806d0cba054c35682fa844703a436e81e105ee0064385806d0371078617b804d000e0bac07480a1065e141418d82af0616142c27c83270caa078411187a106c50c9e035830f06ba0b0c06a430b81d2028436e86df0d650abe18d80e908c6115418586dd0dbe197a0f0c2af08c2116c1fb8383095e46d41f5857b03c24114193842b08723142193c6db1c790c6e17b80e906360c9c1ae86dd06150c9e0748505009a1be405083fb07f20abc36286ad0dba1aca18dc6b1061703a41978f0b05ef0bdc26b80e885ef0fdc05080e918661be417b875705d601ac231845500ea197a17bc2f707f603a405083f70e0a0fd42ed90db05d601ac03a83dc85ef0fdc05083fb01d21c1437c8c3307f21b14175871f036b01ac231801f03690bae17586d901d10bae05083f507ee30fc0748455010a0bac13d832285d71154042825f05be028400c801d07ee046c03680e1044a129486d85cf000a3a8c31542bf9f3200b2124c15d145903a607480a100320fdc76c8cb081d3092405083f507ee488c07480a104920fdc0358cb100be0074071823b8dd608ea158c30105ee1d5a157c2ed05ee1ada156c2eb0f7a001a124c0a103c70fec1fb86030796108c2dc8ebf0c2e24520f0c1bf13160f5c48241bf837e24042b388fe837f15ac2b6897683731c0c050415382a610bc2158c5c82a7314c21c8e3e824f0fec1fc873c81e30ab41c740e9a3c6181a06cc6e5095d033e47e851312ad0286067894301422564035846308b61e8400380e90f76259c1c980d90562)) (q (ReplayFast.packedGroup 6 0x2e5a077c4911d1d03b616982d50f8103a60b88f4f0a56027206ec26f04890366056839a819f009420340a59b620154650409d800e032c09f8b95035a092c824406b870a45b2033c275017d018618f80b280bf001c1d78fd6803f001c39188850ef9007601e848d0886108200cd0ab04ad001e00e86c7000e01ac00f86430d52019c00c80cf0d72192c02f898d039a1a5c16084d880bf007c2e6801c80330074363805f0032007c32186a90a020182033c01d0d8e017c00c801f0c861aa4003832d0f561e8c2a38061803a01844c886d712e5018600e86d30da225b200fc019000e0cb400f80610f46192a030c01f003a1b1c00c86f9000e118c22a83f500c2195c5db81dd1149007e00c86f9000e0cb4231845507ea007c71a8bbd0eae195c030c4d70031007e00c846308aa01841c0800707ea007a030c3f5000e155400c86f9065a1d5c00fc6891c45007600c8007065a007c00e87a30f5e02744a586b90149007600c805f000e0cb400e806100ce1eac28081b480cf007c4a880190df2017c003832d08c211541fd83f507f20fdc28085070e0a13d42ab894512921eec4a3849b0a823b6c37b84ab1c2a2ec45d7893b10da229438887cf03ba17ac2fb894c80c30064286805e803f017c00f8313062a076400c805f0a1a239a00fc061003203bc02f806b08c6007c06c806300cd036600c8007065a1e8c35c83b3013a0732067c01901de08a204ec0190dba03bc37c8007065a1aa439f80cf0caa049c157406180c20b5c00c86f90dc6229438683b300be001c19683fb07f2141c27a87bb02a6077476d805f0032140428384f5013a1bdc1fd83f70bee118422a8557000e0fd406c8e2d1c362eec71984d109a603742c48e2481bb260c49f85f10bd6064a06cc05f0032140428384f5013a1bdc1fd83f70bee118422a85570a1a001c1fa80d90bda17a42f78ba51c2e385406e893f11da25ac1c680ed2469037600383f507ee162470940d988c211542ab8019000e0fd44cb898312de19fc2a084cb1c5502761fd83f70bee118422a8557000e0fd44be896912ee25e42a08e150bda38b2033c0e904b9018602f8019003a076a00cc05f000e0cb43c1846308aa0fd41fb81190032036406e80610dfa03ec28486570f6e465c277876b088e2294303804b09f61b1c15c89f101fa019c478809d12e1019e03086fd08aa118c08c80d90cae001c19680190f6e0fdc02f91970ed6181c07d85090f060fd4223804b09de037445286c7057227c41e480670de222e4420861f120e0d6407840fd80be03ec277806100ce243c30f897a81f7036400c80070f7e0cb2030c0d90032043c02f8007065a1e0c03583f507ee26544cb894d0d920c5c07d8983088e1bc40258061116e23bc3e581c12066042448183e912f103ee08789950032253418b8007065a1e0c06c89970d92017c27789790de222c477f85e309f625ba06ec1190c86001c1fa855481b30464003832d0c860fd42aa875701ba1a2406c40198232001c19683f700320c1407d80671dce088207dc06b01f60b1432c40fb800e0cb400c84630f4e116c339810f133204643a887b107ea03ec3ab84130d162ef207dc00700d611841fa845b0dfe3d4c3898bb503a206fa00cc11900be01ac17f80191532196200cc12308aa118c08c8007065a195c0b283a50df60bfc1fd8019003a0fdc2fb8a850ed60be445280fb01fa01ac0eb866907860bda091c05f00d60fd41fb82ed0232048c0b2c31d08c6115432e83790d4d048e30d805f000e0cb427d87b482330fd41fb805f088e017c035806307ea0fbc110410f821e0fd41f78580821f017c0358b9b03f20b0454c40fd80be0074072850301bd03ee23184550dce1bac32b40dd800e118c1fa845b22922efa06cc00707ea2eb206ac2671465033e003832d0ea20fd45c48b8b0ead01b682981e880bf035406780fb00be0354003832d00d6118c23083f5003200741fb86f90e0a1c2428584f10f521eb44528c3f0d72192c394806d02ca03f41098119074e1fc2067c3fb07ee18743058621132a3afc48a405f819e001c19680dd01f6017c06c8705114a043c3b782370f75043e1fd83f7019e037407d8007065a036438288a503ba17dc06a816508c6007c1fc8123021e03f2091c0cf01ba03ec003832d01b21c241fb83f501aa30fc0358019039e048c0dc806c839f0fdc1fa80d5187e00641098ed881b3115406a8007065a033c23080dd01f6017c878861d000e0fd40f2898501b2387a07dc0d5000e0fd41fb8ba708622eaa06ec6ff039d017e06a805f114a0bac37281e280bf0fe4003832d07f61d0c3ab80d500d60fd400c83f70d621c6406e80fb0e1230fc2ed864b0d72017c036816501fa084c0dcc2bb0479059600383f507ee12c207ec3d1079a24b202fc3f707ea30fc035805f039903ee22d80d5019e001c035846307ea146415681e5133a03f433c892b0cd6389206ec61d01ab0aa40b283fb07ea03540f085e10371035606a8007065a059407d8757095e088c06e41e192b2059407d80d5114a033c4aa8007065a118422a83f512c243c42a0823a8373001c19687a901bb03744ad4165800e0cb438282a881bb180436740cf800e0cb40f080cf0e0a1bac4af861112b5033e0f080cf09fa0aa2067c1b903c20354452800707ea256406e870712ce05941218e210ace) (ReplayFast.packedGroup 6 0xae62e482b184e63e9c837827083c712440f14039892208ea003c00700710abe0038a86855b001c52642a9800e4122141c0071fad03d600380f484e3001c5094215800e085208ec0070239092e00390c6848b001c7564243800e429a11dc0071ee108a600390c48443001c38d41f9800e10220f1c0070505076600390e082eb001c74e4165800e119a010c0070041007e0038271066a18c424a811d053a36a47bc91d7067a07cc2e286c50cfa14b400f413f800e18c401b8495023a0a7473e813b1ec2171433b4127a366211207ecb991b1903ee1458018809b001c4e7402980da3b0402683950051013603680fd1e4e00a407e80a1005203f4026826b20720a2c31e91090472114c522404d80da00a407e812703b201346bc806d22421a0c6bb404d81f60134050c26b05950136215912102ca07a4050813f0d060134890813f2212114c22b89db1df905966c586831b1103f607e8164824f01b40ba900f024d06d63518c8482eb0764644806d024e448464886831926321c215828b0c7a05d2093c1d9190a088407ec06d1e0500a603681d90052304c07e91db03ed03f660b8689183a30443518c0d1e4e2f94607812703c6306a036c0fd13a601b207ec02900da02e460981d917ca06d43448c1d01fa299c60840fd81fa2e1c60d41b580da02e40148c0f036a07de34a8c1a824f1a2460e80fd88563bf409380fc836b01b405c8029182e304c1f981d917ca11f40388b0d02c209e423981f70b0605143448c1d20ce094c60c8431036907de03680b90052305c60981d91822078c3448c1c83c710ac5f28a55148e07a40a285210142088c60c8225183d03f63198c1880db1a8c0ec806d017e03f47f78d4281fb1a8c0ec8c851a8a01b44d58d4d0d1208a46a7406d83b2078c07e8d45190a07e40368a671a8501b60fb806c845310ac77e81270c66352a0fbcb871a9a35240508d4b024f10ac51f8efc81fb078c5c3812714ce03f482981f7047607a434e86a51ad6365c21580a10452363a093cb87024d078e0f186a31432054a11dc1d9044108de08d8df483c7076405f81e320ae05920f1c1e303d207643518d45190a35240348d430a42052c21580a11a96088c2a482298c7a0c32112c6310619088e39885951f7a45ca110c69d192107de34e8d888143060c05041e383c607da0fcc6891a9d07de0938d4f0d0635320f1c1d9017e415c0ec86a31a8a353c642904d1a850786393825a83b71fec80241d99146076c0f0846d03c6076412241e586be00120f1c02903b607840558a67181a02a491e41e183b646a40f08029158630420f0c1db005202ac608805503bb2e1c05441db83ba0e540ed80290d3a30320eec1db0c86015426141db83b63c0c0938d4c83b702ac0148c0d0d2230720ecc26f17bd074631b8a2a80531a5401441cd9cfe08e20bacc8d190e3bf4424869910ce3254703902d191d048e37e8b82823309d455a40db8ee206fa014c1190052048c06d8175039a3dbc8ab8c910fa2365413584330b06469c0a281e9119a363c24885250b4245ea0bac119021309e47a740db8246008c01484330212001c2388023023200a413c817503ba32a48338631139e2b243a285c901b61a7c6b74175823209e423881751952419c3aa85e10b8240e20bac029039a076a06dc433080a17d44228225037e46cc33880db058d048e08c802908ee10cc0ba81231b123dbc8ab87d10faa365442888670d3e37fc82784991c0e365c2f384cf0b0e3d246c7412388da11dc219816104f20f8c0918ca920ce18c40e881d91ede1f4442881bf2366413c37d871908ba133c88e84b5212d07662198161164a3dbc12987d523c2323a0e8c63120ce32a40118477086605845aa8c8d1ede08cc12981d10fa22a946c38bcd0931073e2b4904e824709e41f1846d03b6455c091802308ee10cc0b08b591ede08cc34f87d1154a073c6cc885102ee1264703904f0b0e3644267857f1e621db432d81d78f8e44720bac023005210cc0ba81099ad630bc084840482eb008c08c802908ee10cc13c847303b232a483386310dca17842de817503c2078c0e884991c0e16541b281d683c7321c5668f6e83c3008c6b382cf1919076601481d903b607768ab8023059e35b20edd1571925076651c811883af35a41868d6e83a3001c017843310c6219c8d981bf0faa1174248866d0e32014c11282c70f4e036a0e7c86310ce21443ea88c11bfd07364518118837f00bc743885122c21d046ff41b98ee207ea0dac51d1c0e16241044119823205920d6c5251ed10466351802902322d240b081ad1a861a7c2248548835b44d46a7869f0a922b240d6825f0b9208cc52d41ad9692058479b4193961229fa08cc11902cb1a8c0a9c6951a9904fe3448d94824f1a743488d94823300a421981190c62049c3518f6f0fa21f5442888670d3e37fc70385490bce352c3b881f6824f1a8c6a441198052455c08c4123a2ae362a08cc6a31a9d04267fd8f6e81f71a246b640298246001c0148d63023235cc119843d021203ec0118b7704f2273c0f483e31aea322423c852682330464091c6951aed04660148d6308da08cc21e810901f6008c5a5816104f2419c1f18253191235d48a2810f9a1a381a014c10901f6008c167905f1912213c6b087db00520cfa084c6891af103f634e8d7681f71a8c6a240f1898a))) (q (q (ReplayFast.packedGroup 6 0x328c01a8b2b233a375a104c09300823b047f38bf1006a2cac91c418b8d46024c0208ecb102e06e20bec69d17e1059e238919f00d9024e4d5804080db059c0c58f2b01250106218804100da05f410482230172228c8078cb4844705f4451817d008201b4104813f02fa088c16e804100da08245f6846d1bde09e452a8f6f22ae1f4466b88511bfe179c1864223808201b40be8209114632d2104c2090172403c05c8f2711464114152830b194e09ac1f7914b04ce271a104c2091146088c23b841508da37bc0148d5710ce1f5434a822485bb09d40b78582844b3dbc5f8422388ee10542368def0052355c43387d510ca165c1f98a47224209e40a28157015e3dbc5f180730a422922104c20911461a5465b420988ee0fcc20a8473148e448413c8def028a055c057802918fa165c6ab80730a4208220bec22302fa0894320822302fa088c1128b870d46309c8ab82dc844b088c0368225027e0b3e23690550131089602080db0447010403682cf05d60e5423b84150d4608944f780290446355a175c6a30d2a0c2a167c06d008211cc1759055082a2ccc01490c1028a055c35184771aae219c3ea88651ede2fe403985210b2e11cc23b83f3059d0bae23b841505ee058c0148d5710ce1f5417686a305d50bde23982f709fe01fa17bd08108ee105403f80ad0052355c43387d505db1a8c7b78c2280ff1a8c64c406d8d2a0bb4036807f0082105418e8def005244340ab8d35160a1f843ea8f6f22123192176c07f00da05f634a86a31ba101b603f8041082a11cc5c3817d148e448482282791bde055c036847705da41a4321834d006a1a2417b8b050fc21f5442a85610bce0c3419f8c66861b0a2c11c8e7f0ce90bde6018d371686008c1298233231234ca176cc431a2e086601181bb82f2063e1198aa482fb05f42399055027105f603f804101b71a8c6d7407f81b605f4020818f0d2a036c344817d00820e5420a8e35177201fc0b18157005232bc68d407f817211dc20a807f08a611648d988631aae45cc0148587022606ec0f6418f843200d4344841515c200a45958a4b195e11dc6ab88631d0e21442b085e70d2a3a2413e8177010e0bb40ab8cff031e34f2176c6a3061a340a10cc6950d4636ca076c16f0431036e06d817d006a021c0208477082a403401485971aae2cac5258caf01da21940bb82ed08da41a42e4910f02ae05bc5fd830f05f50bb66228ebd17f9036e01a868902fa1a8c11186951c0e1a7c6158dd70a920cfc3e880db1bb9088e43387d51ede06e20dfc6951b65067e1f7915282fb01040cf80350d1211cc0208477082a411481d80291aae2cac5258caf10c605dc351817d0c6206fc24891b2837f41546d8419f806a1a24321834d08e6105409c8a47224237bc0ab806d165632bc0768bfd180a3024585825320d104e60438099a182058c1624041813201044da8139027f1a5466a41398082026434a86891cd641f43198a3f1cc9010604c8041027210542398b87208a1a8c3448dd3027e327a09cc415008211cc81d8029208a026401a8b2b0d121a8c83e8dcf147e374a04cc041027202640cf89b507fa10548a581b705da00a20cfc099027226d417b4099808211dc20a819f013206de0b18ece833f04e40208477082a067c04cc0990051067e81d845708a61a8c83e863313b6058634a8dd68273010420a8473207604e2020c6950652088c20a819f02c200a4020847718ca2f745e386890d3e37a47c68e6b1cda39942c384910ee206dc66a8fe705260a7c7938f3b0c763e520dbc477178e3e34012802f036e06fc3e890088653105409c819f80820ff420a8447044602ec0cf42238082015411182f78d46089634a8ca2844701041b286a303731a54615404188ee10542398b8700822ccc01482250446448413c80af17da2f1c344869f1bd2335c66c8cd30c62419c24881b8844710541fe844704461a8c34482dd8152374a112c415166604e60148477013304e46ab4041970e11cc1fe8415088e021c01a8b330052295459586890082088c13c809918ce34dc012836f1609026665490670b921b941128c631a6605e404c4225844a078c3ae4223817e08fc68389be808300d43448b2b08e60ff423b8d57195e2f1c0208bfb180a0b1c3188491044a0594605851b0445083e297816482ff0b742a7417d9a0a3af46ec4041806a01046248d1d086637ac59581771d7a38ca020c597006a01c4215907b0082201c595886510c61bd40bb817d02fe211c74388511d1245dc10782f718123af46364327804a391a18ec47308da38aa180c307060206947ab431b892a08ea18bc7c310890c563a788bd1e6d0c4e0b88b9085cb0b942a483bf00d10c3e1338733029a1942079c4e101e50c360658f5d1bad0c2e65b88a31b650c1666f89b51c690bfe527815d017e40420d9cf51222e3eaa076ca5110c63a1c74488511bfe083c37a843308ee413c43387d510ca3df46f5817d02fe00d459580710b2e0fcc0119145213203b411881b321d10bf63998f6685f3129490941b7813206dc1be42f787e600946f3917f01da437474b42ed885641ec01391d085a7124411082d285d7190464c42e587760f0216dc4a520310b5e14e825685a712448a48ea102c90b3e1398a48859705344ff42c7829a05245fd42c5817e3c0a161cdf5173a3f2215dc0730681) (ReplayFast.packedGroup 6 0x1c82291370d46074a0f2c27b03c9074e21b81d31e82373a06dc07f000e18c423989a5210e286489b843707fa41140d382b50d46352c2e9806d088629d203fc00701b641141b7807e81b726ac003836f08e6036c13d8249226e079631889a5056a3e9a06dd087000e0db41b7863108e6269428d9045007a0dc4520913703ca036c1bb8d19195e38a21bbc86b101a218c0c08591119a071c68483bb19f10dc6843800706da0dbc3188473134a146c822803d04960de40f2c4291e0a133c1b8818106ee221c4468f7d10222034351859100d236bc0a68247038e184c310836103c90de68229087000e0dbc1b684730496036c431885d0c62269428d803d08863c14267837106ef11f40c085910ae1036e8e680da86e31a8c6d8436da08a0db41b7c44114510db63518d4286d700f443a434d804e42a2177c0270ba610dc72342d3888240ba091c2ef2369001e5c390870246001c1398473208a36e48608d71197a00b4130905505a601348d38e3d034e0c360c0814e85a7001c70985d31ae236e401683bb04c209cc71d82d307d6390c557873123c63bec55842d384e611cc3188ca905621d2400c82d323b9048e8438123000e1a8c139847300520c3482b8daa861b2dac321834d004e174c21b8e471b7a064406641238c860d34145826d0472048c84785c503e63aec33a849123a641bc3928ee50e921784186911c86c70bc41f2435d9b7632bc67d435b942e0c22112c27d0449033635180cc86b311048288fd906ea3a521a0c47908fa3302186c445096a1032153c11f20d906463188491054e0592079c19101e508f610a823c85cb052c45342cf853a222c79c8e7f1f090a662c988588043120c01a802084a717e41cb40079356001a0ebd19f0151063659a802d0c6211bc0fc8ecb0c8209cc6458c7f034e332c564817b04c206320a7c14f218106ee0b590c0831b07f41f5827314c9053e1398f0315923c6c0fe8a6480db06040c6405b8b5e01b200fc0cb029e3f02003c00700b617e400f8415059e094c17281d7134241d40dd418f8046063a0ddc1bb090601041868c15053207a2186c035219e1f8442a85610bce2e1c13c830c8377120c0208c5b1a5635fc01184350375075e23590690c6212448a481fb0eea075a172d075010e2952129c05b059e11ac83480070bf2007c241804116e6309416b8023086a451455282530fa205dc6e38e871a26060c6a38cfd223e3e7a167d05700b503ee0c181da80b7016c318847304f2419c65486e501f50a5e05d912080b7007c00380411b5a016c02ec3651849016e02080071b5a007c01a804108e640ec6a3907d108a3a1c8678b051b8e092c67e402182f2076a003c2a5003e021c16782a50082105417284730c620d0413981a905623c0c8608ca923c61b942f091dd00321d7435d85bd0b8247b40038135052e0084384805b00ba2a6a1a0c4730c6209ec516865b19520ddc0de42e5888e30fc11f82d7170e00b4139826114f50b4e14d8a190711007e321801e856b478c0cec6c10a6e1ad42f0411d8196008200fc041033a33340ce801f008218c423982b5208a09e4654865b0dca172408e84f320ea160c2eb8beb191605140ab82d300463dbc1198c7f19961f4c0bd87f710223fb4879411d856a11cc31882790cb61724822819d02390ad60ce801f16660ad482b82c4856b0104659842d170e327423982b503de09cc50c81d083bb447c0b2419d803e07744518495008210546e4857913de36048d48c5d005e10d411a8a67018e06741dd8f6f0fb21f4440c88510566106c13e87c483fb00b417281fd1a8d0b5e119822f1849007e020801f1146333412f80410c620b5c279846b20b2419c65485d70822160c82282d319922fac6458a55028a332c7b78c7f0a3a1f4c0bd87f705d70bac09542d78082411465985d30239007e02082d7003e0d04666401f84be010400f858302de031c1308dc885af010416b8ccd05ae01041a0cc9d170e098401642d78082007c2bc429f853e0b2208ec041082a32cc5f58c3f005e047200fc25f082a007a08ec233012b00944d78404803f11cc08e8631092a0a7404a80a923360b5c00f9183002e171435a86b10a6e39f42bb867c82b705dc0bc815b1a350cd674391b311ca117419a43398a420ce2107c635041d01b623784c11a7e01b219eca0d11c9073e7438851039e2392150c2a11115044609081111de10cd60bb8f9e865f18f4816432d88e24432194c03b054505460a880bb20210c3e2e2830c841b18e4106430b996e452c75242f78e2e328a176c1e30c1d0bae19882388583228c5f34225866207fa111c6952449062e2cb802881b305a429a409388da02b406c8bde808310c402086610d2a01040b88471221a062c11186a30126340c020822501261a8c6d98f0d0b92132420a8029005e3d3c12f81711d621f4c3fb8811233e46744f180c72192375a112c02f0096024c0208f4f1d8210541fe89d7004a0b0422383ef0aca179c6ff885310ae211c3ed90b48447062c35180930082205c7ac8d031946088c6d984691bae45d446887e0844701047ac86a30126205c651802f004a46746eb836f22e9062e34a818a841305c476084711f89062e3518093008205c476084710316082482a8471221a30aa104cc47017236ca0c5c415031600a4351809300823b047f382090172)) (q (ReplayFast.packedGroup 6 0x5c469685d306390c8602a80e88387048c02a8697199a121c0938ecb18ba070c69681830641070e02a8697024e048c0e18ccc8643009421d8aa083873b2c62e8025090e08b40e1843b15490c760168147062b0fbc501430d890e148c0a381e51785049e022869722621a5c09386a31ca5049e091834d0246015434b8ccd024e0114186836518b90c3602a83ef0ba633346c0818102360c34063816f20a634b40d3814914050c360c0858d029a462c12488051a5a3df40b9d1011be9049e34b812718ba01541b28ccc824f015466689b91c7e00d482e8e5f207611642298e3f21b6049c83e40ab8a3202ac28b40f5945e18aa051cf97014502ae24f80f48127010472240458d460e5434b81231cc2011462e80231b02289c71f80931ca612f478685ad0b92412c7b78d2d0fa63d3c0b8817304be0c32049ce3f18ba16342628f6f0fae3e04533802d172e46ec6964037815600da022cae10d2e398409180451c7e317421a91571ede397c3e880931d0e33348ba8d2d0c7a0cd2022c23f146a2f4421f88a11cde40ac2de85bf0d162a6c72f8709091a0dd44178044861f1ad42ee430d805a051c90a40d788da47547c98359084900de2229029202200dc7d88bc51d2a035c10a430983021572177c87b20c1048e09181610d46048a14cc43f114239bc53785bd2055081e2d68ff281ef123407b823a824727646e3404d800e048c02682071cb61a3c6e34207809a048c003868d0d4a3762026c109009906662449112809b048c5998783000e013413c8207033239440a7904518b6001c72d85cb1a5605245c38c3722421cc4057854b199621e424486be833309e40a79045224202bc14c868d1a7631b40cc8cdc85331a3471942079666048c34f8d7e824726ac17785930d3e2ccc3c180070b6a2e1c01683bf0612048c1f58207029a1cc42b78adb08e621e44418f0110a2203456e8ad50ece1b743ae822108ea0c34667848f1c820a643208c5e853310bc827856d05310c360c08298840f39543478dc482470c24177869f170e00b41df8b330f0616d42c9800708e609e4103830d1caa1d9c56e88a3199206040918a78861b09e43c1800708e6081c1f8802d077e164c28e814d0ade21e41868767090a262456e87e90cca2b0415e89e6861b0534822800718be0c344518cce86130bbc34f8b87005a001c70f8309029a4114620830d114632ca186c1811a26435414c43099b5a1a3c71242ef96661a7c00386871b050b5678180b7030d016e5c3805a856b033415a42d387e21d6206dc0db23d2109a15ac6870d42372a146c5a709b509ee22e8d588043052401042498a420922125c439064d07d62d6831483c3122c2ec41dd88ca07820ebc4710639020e296808283a70b5465541c9804e45620d7c6f30c5d06ae03881aa81fb0d0471e84871979034615481ae8107034427340658c0a0fac192808300ca03f20ddc0291ae103d607a84e8809b01340dd81c91dbe35fa026c04d09ba36120e4c5930b1635f20ddc59b1732163c6c3419d86421644915418d984a10ec6d64045808a138c184418580561f248ba40fd83ce380c0f640db8dfe47ea054c3b1075a19e2040c5b10c3e1562026c28d01f9001e5c3804d000e09cc0548a19036a061a026c00701b6013404081d701b5013615282530099036e5c3818d170e0a941298473091a09e4654822120ce42540c2819101b60672040c47304e602040dd80be809b11cc84a848d009a18c413c8ca922922b2484585f31ab106162398631092205940f18279229206120dac30f1f7d064613c814e80270184009418d8152001c04c418788e63cd45638080830b064432d8efb2405053e0ab8f34821f165c91d40db88d618c48a48e8f04da08e484d81dd1cfd01fe0a588cc807b00ac01e4061830616246fc401388720fc4011802b00e216247038df910ca219c0c28187108e1f548bf8405228a129c118822703ea004a01ec33f087a043a003c64100fe00f459a802d01b6001c0e49087036a051c003807f007a07248228061031a3272030c14f0ba6421c003807f007a072406d804d036a069c59a817902e2046c7b28a0300c242ca0dac04d034e2cd4016904518fe33f469582610619053e8438007007a072402681a71fde01fc59a802d208a036c6d68e211a2a09840bd814e81b7001c01e81c900fe421c64581e9208a2cd40268d47005a35fc0d382610306053a01ec007226e2864003863108e6269406d83fd091a00f415a84431e0a128429b822122a1036e06d807f000e12343188473208a0dbc4d28dad1966387c28d822f03a634540da8b87005906d60da8249829205e4243858d03ca46ea0e9d0451b5a11cc3188249049600b4710814d04c20eec0c084870b1a071c40588031032217451e82b2836b44dc71040db80fe001c84380db208a351c7818a19226e18c423989a51aca174c6458d7f034e074c15a806d005a0afc501826100ea29a206dc2d3000d01fe843800700fe036c0da90450d4644dc21b8f41194106d682281b483cb201440187f71d0e449206dc1e5000e036c0e4804d166a01fc3188473134a146c82286a3086e11f403482ef1a0205e40a39077108a3a1c3fa912483cb421c00380db0392013403f904503d21a8c21b8d4b20ee211442480cd119a219c3a7814522e6161c8a141d388e6079206dc0db00fe) (ReplayFast.packedGroup 6 0x1040dfc6891b8104ce51380330266054600381be826700cc513811f8d1236d204dc14d029607a201ec699003900ce01e81330136228c08f804117d200cc5ff815105ba30c20a8c521000e314c135823908220cc4014818b22723f9417e403397d2001c6298b13162211b40a882ff005230c4019822918a100ce34c8032823f01043448c54813704cc01e88a304a61a240e48695202e001c29c811f01360bea0e4c69518e21a7c63a827908da2c8431b909b0cba1cfc0e4911c83ab1a545f841cf8c6e3e82099c6890265072e0f98256839310fc5f041c384060d44831418d815e41ca099c8a3026506162368221106604de76991d8826700f480b813281af1234236843f114239bc20f830f0dd640ac0c280d6826704dc34a818d0b2e04cc23e8caf222610a43ef8e6f1efa0be2099c041144e04ca0cbcb1b19c106365138028808f10fc7fb88a1204a011c8384185887e39bc450846d204a078c5a2413788da094c34a8137008206148888d26830b01042368007222234920aacc83000e320209bca4f0082289c0148133005604dc52a8e4a826f11b400380c7179205345cb84a5099a12ec88c81d91c9104d652a8cde826733140038cc2823f11b408f412d84d608e488681370475047e135863d0472443409b89a4807b1a2401e8c49000e1a5462340bb8a3a382201ec03d0176047c34a91211c69047e01e80bb04d640e414581f1059100f64518695007a35b465c802b1d8a047a01ec007025a32dc01e8e30825b001c65b8d6b025a26dc68d412d800e14c465b843d202637aa091c26d03fd047e5128cb88227173c1f78113140601d44dd411387de173c53440f7953a288c03a89ca80ef287403b89c481e71ccc2ea862b01e62134227917c81e7421431540b7829a163405b403b873e0e8c195401988e618dc8608273056219743a485e1003247741d38389054604d401d8132816f06041058778815308bc0e440658082385202ed08700ba1a7c0328dc90d260172032c6a100bb02a402e85a9016e047c0b18fa500fa07b40cb8a9701be005481e9065231a0192068c041197d02ae4288128815301742d580b70226058c0f683db023e16ac05b8fa510460f7c29480f302c602a40cb845308b23d540f683e100fa3cf480a82130422097436190b91bf63f4c3da408f876e08ac159406f851a3eb202ed087003b007402281230a923724037808f024601142a4801d00de372402e8d4d004230ac020809f1b7d01be6e4805d1a9a01046df8dd1144e372417b8db3004230ac0208dbf00de340c21b8cae80df3d9408d81570196085488d405d9b920174037808f808201ce78b8dbe80df01746e482f71b660c747658c2b240e0614681405d9b92374402e80690082289c6df4069985637245bc8b7d05ee004c6d9405d80de0bdc04380b70b66047c0b18fa507c20a9c0f683d501a100866e4859105ee03dc6d9401d8042011402e801d00e6152434a8d470b5a12f48258cfd1fde47645b9846d04a605c4103841d0ab601a42de823f028e19fc3578dcb0f46222a039c695008a371402e8d47004200740918037053230940478cfd00e636e4017851d08da28a4262842923b212046e584950156160c0b782a0815736e412f91630b920524039847f0b1a1ccc5d186510c4e221c0fd87650621023e51484c502ae3f246fa8b970b060e14284823f05ae1b2a010c01d00ba00847f78320804301140108041011e36ec513801c811f048c022805d003a00845138041193600a45b28b69006601a4829835d19f610a43238e6f00120b6a010c01d00ba01140918d471b8a32740108a271b71007609180450a92017400e8695011e37146d680550642027e22185ad02e2081c08d809f064642ca047c6951b5a015464e8db91a8e060447287df108e36e483e8dac803b048c022805d011e1a546a38dad00aa32742438dad07e22db45b8851d006600b40aa84cf025a372c00e80ab184904b664e81ab0fce1ffc09641558302121c1e78887111a1fdc3f3812d918604b2019c4870b1a14747d5803310f218a4704408f8d2a0552019c1810a3a3eac0a6887911063a1c42e8e09101a433c018808f0ae618b40e3803320060e741dc415580ba01140918d471b5a36e402a8c9d00430604038847f0b1a147447287df0fc63df40ea88891f5615cc016867b20a6008467e40d78d820ed202ec123008a01742a440a9816e058c08981ca80bb1a54054805d01b227542d98c25015a327424380d702aa3f8c67e842903060b5c093c0231549035e0568c9d145210a421f8db900d237143998487184a08fc16b8f6f0ba21f440e78a951da62a4a055c18d00562dfc7439089025901760548dad00aa017464e40a9815236b4037c0b701ae16cc08f806f088a2f14329803b20fe02aa054c055016e02a40b482a6815326e46dc80b7085a32740388ecb1b8a147401a84811b96047c2d9903b02c63e94229845907c202a4068c01f1f82006c06840f7830237e2022c127233e048c022812703861a5c7118479018e03dc6b58591008238649038d1b0a4605ec8dd830d100632dc42e804323e21a4471a40f78a72075c71b80411c321a4407b8e3485430b3c150829d063601d409d8f78864302fc76041c38d46070a045c06d01150c762608d0a8387049c02281230d2e070c8cf80550642069c6668d810302)))) (q (q (q (ReplayFast.packedGroup 6 0xe40688c6b1656000401e40d1802601bc0578087009a0104629868918e22c7c58e80610a623af40ae80cb172a066c26f907906b50136351804c815f02bc0378013054a01540be40af8d12004c01080390082034413a80d317d202bc149829e81a71a24009802100720344037912703a903468c98bf281330a94352804480df2e1c351803880cb062c2a540578c6e356a009c6a3002500f663290a918d500e601089d3009a0084009803900ca0104627803d224e01a4003805718c9019601c804d00420194451806880cb00cc0098021009a00e403780648107053475e8177000e2fc423e808280df001c58d875f0132228c4ef815704d605340378733014b099c510406f829a3af40bb9039002e001c0208bf118a611f48f5806e8133001c0fb40658072013401088a300ca01a60658157221a115c75a8b950a290196034803300260084026803900ca228c04c8c3b17e611f40a68ebd02ee020a04cc0690066004c010804d0072019445180a5029a0262052c683018d026675e817708f6020e21b806f8b2e355c432886b1efa211c40681c501fe37d4252854f08062fc40008a4a80d300840c8803880cb307450c86831835018621b82fa8073004c0268021006601844518065086e020c17d8039021e47fc03487330a963adc434917317dd01a66078bfb195e0b02032c8a3010611cc21b80650073305c6018c630072218c6f44065800e043c8ff806510ca3df42a5872b039d01960878e0710ee1262030c013009a00840198061086e228c17d826b00de019424882391cfe3a3a032c0690d320192037c8a3163601ba041c083186a305c0a38c028107026c1638c0e80df01bc3418c6680df1a0c037406180420184019406f97e630246578c1c80d3319c3468c6880cb307c5fa8caf18150186239826b07fa426c0e781d10dca42aa02bcb1b0d3231a2026d00d004100f63448c668073318c4668bec8043004c0dc8013000e1a24616401380ca00cc1fe803d007200840198065007a00e4026854900261a540b58471004a10e41fe82f71bae163c8b98df910ca060c4238d03239e100a01cc065006600f4009852500ae11c401c805500c1015e009852504a6169402b84911ea611c416681e3041a059202bc065009a152401e82aa809b0194019803d07fa013402b80218d2a008202bc01300ca00cc01e8055009a11c412985250b46015c0348491108606b43b881f91ea603e424f84eb0c7218943dc827707463f42034c0330026019401e8055009a018612980d303d9015e009852508e2168c2ab874b00ca00cc01e8055009a094c0f6848b00ae3d4c15740219a9a00846eb40578916149427290ed01062ab4779857c809b1e0c032803d00260074238825302da01bc111403d8132015c01e806500660ff4026854880af00cc032803d0026015c020825300c236f4014824b0b9207d2030c74f000e03441299201091e010c03084a522fe212443389a70b0e2b4c25f84b3162a1ed412186bd0f0101863a7846f004a10e415885c9080a212443389a70b0e2d1c2ab40579c22004a01ec01300ca015c01e832080af1494003816b16ea0ad42a4403d848a004e01e80650066015c4eb80d700aa0ff4034819d014a269c432809d08720094423840507fa029402a83f1002632140308c78813b055c8d1807d08ae0272034c3fd02a601a408f813e80d30ff4034847d027d01a6012843907fa0fc46ab8865108e101403086951a0501867be85970a4232bc0a482bb0c920bda02bc03300ca00f402b819d0872009400380d1134e219442382b90809015e01e8065058a2e1c02b84730926083c003804104e618dc52b91ed002e07cc344912d1b8100f6032803d026a035a01ec10b00ca04d401e803307fa01a46eb401380c234045968b31002501860308160821701940198041026a088c0ec80250872137c0a8847d021615242ca901f134d042e015847d021605dc3e4811482a30ff409fc69505ed04d64fc809980ca0262052c47d08f20292068c47b08f23762032c26b1e9e0192037c47102d63ca416686e70b4a149424881f91ea601bc156405f8df6017a032c8a301a200cc09a80650d2a001c012843907fa04fc66d914b232904fe003869f032d04d6068803306ca001c09f411f88fa009421c8ebd02ee1f7408a80ff0fbe22d46fa40d181a200cc03286890d2a337c2398279052e324c2cb8135170e05541658521004a10e431b887e81a300cc1b2868919ad01ce26f858480cb0d94019c03300ca0544032811f0067019401980d1000e010434a807281a3010478b81be8067019401980d1000e035e34a8dd081a3019401986891ba50196032803301a2274c62140d381a60722068c0650066289c7f08041189d019601980d101ae019434a846d000e010442d8e4481af03440038033224e035c34a81d7196e38ac23e843d1bde35ac0ad818e81af094c78b800708da123409680d681a3228c019815f01a201964e9806481a33f8441880d100821a54722901704f200a421e814f0432348a0afc0330d2a075c42d8a270435034e0af852b01a611c424584df0b422cdc1278f53225e09da0e4c4710916137c2928301073207240b28f2107622ae40d283030b8507ee0bc90d7222507262d091988267283c0088100806704cc01981c9000e07b602081d98d2a36fa0e4c1330066) (ReplayFast.packedGroup 6 0x24408c812901de09ac0e6412989be05bc13a808508ae3cbc34980d88123173c2418035085a02444228879080a16ec00180d91f12169c8698128836b12440d0d13701723c9c030c63d051609ac03040a180d6028412281571d9e1a4c58d80d8812305e474387f5012244e413e833104d63de20acc33104d608e2035c36500d5051e1f8900680d7001c035411394d2028c535406b80d6021c0a3811301ae09141018159017e034c0c08309013a00b40d3815302de05244d14113834204f4089822b044205ac10d8211090e148c0a481e506520072089c1b5010e06840d3813d042e05740ce820b0292173c11e8113005908f60b78314842f068410b802d057e08f41848fab112e04fa11ec2bf005a021c0d3813d0426044e1328112842f021c0d081a7027a05bc10b830d027e173c0a48314842f021c0d3813d0b9e09bc16683ef14d1068611b84a5034208ac110821b042206042c69053005a0534177918a834306840dac30d003106860d0830d0339068611b84a502ae046c06580df20a600b40d08f65063e08f20d0c1a1029a0c2488c80350215068608782fd085a1f7c2e781a0828f021c0a380d7048a080c06e81810b1a147408681a702a605240da802d02de09d44fb88cd10f2193c2a541b5829214747d588790fea09ac175410d810e01a60868068828f02e41b580870172027479380a984d606d2035c087098203a476081711e9e097c19689d7003a046c3c180e705be085c2148443015201ac00c830d044101ae00e87831e9e11c40b8806b04860c34085406b81ce0b7c12f8b050fbe1f8441b88550ac2179c13d855f0e5601ac01681fd028e0da2054c16b027e173c054421782e2046c26080e71e9e0c4c18f8739246e085c13d43358be60fbc2e3428f8ee2124433c8a8d051e0f4c384845e801f43940078eae865700b43af83eb06163d6a194c18123c90c9e1f78001047e2702192c00b04090b361318212827b04f4166431d8c8a2112188c02d04261ccc11f80010622286a18dd03702f90c462e88ed314290c3634d801c86171cbc399820c860f078c81b819c860b01740694303819600ec0ab8ef685871794161417f9efa1ccc0bf8650860340dc06e42c784c6287a031c263045e018a134c0e5119e1d4a12bc25723da2dec194811c82b302fc76080dc827b05e4163410d82b2273413480cb208e3a340868159067611942998287027a472412d83071b3d0bf60878f5104150bee8ab815085f3435c08a41fb829207ea17bd053005904ae3fa918f02550b6e15d87df1bc50b5e02e81f884db1754315826707790116784804483a309b40e8408b890e022a079c26701e5023e130808e808b0a94022427b88ca09ea0f8c1f12179015e2398056859f121c07d422587e212240388629059d04ae74387f50122089409542cfa35e18aa166c06d040d07ae11581eb02d50b261dd8261056503de8dc83a106c501361a381b102f2051c0268a8f01ed0b1e0c0815c8003000416b41fd800207f2162c0010b950b0600083fe857f000415f42b980022cf2157c00116710ab60008b168557000472f42a780022c62150c001167d00b6000802c853f00045e042998002360a149c00117a50a360008b4c84ef00045a8425d80022f5a127c00116a5092e000859e848b000462e4243800238fa115c0011cb1088e0008e60844300046c0421b8002372210cc0011b5908560008dca842700046e242118002394a107c001179508360008e56841700047284207800235fa101c00118b507e60008c4083ef000471141f58002384a0f6c0011c3d078e0008e2083b3000471341d7800235920eac001196507260008bac837f000471241b98002396a0dbc00118bd06b60008e54833b00046e341978002351a0c8c0011b09062e0008d7c82fb000468a416d800231fa0b5c0011a5905860008d2e82bf000459d415d800234aa0adc0011a5105560008d3082a7000460041518002348209fc00119f904d60008e40823f000471e411980023132087c0011c75042e0008db881f3000472140dd8002316206cc00118c1035e0008c1481a7000461240d18002333a066c0011915031e0008cca8163000466440af800232f204cc00117d5024e0008ccc80cb000466840298002327200cc00100ba351a000c00100321904014404d91f6298a020d137016100660148007009a00048228019019900a63518099086e1a540328029000202644da8ca3008236fc89b853b1bad01960148001010606c40008099136a1a5402680c70126165c0a680af01720dac1f7914b0d3e33840328c81013a055c8914065813226d434a90db009a41dc34f8ce110963adc42287f50d120c140a681b10a42019458d8cdb21ea47cc007835706aa0c2a057c0af086e0262057c093239a219442383530131024e000886100021a544de8092810702e47934029815e000405c808300520002057c695000201746a640998d46000434a804d008238644308db280530dac0144083836e0002037c1b700b9018e53e80631565018681c8a45047101361ca8000806f228c01b403d81b202fc06e403984c600ce1378a7c804305a4137923f0109004e0568dfc80030004351803280031a8c01c802102321a5403780010132004c037804d183602bc0438c650d1231c403080d10106031a000c43700de004c057804d1836)) (q (ReplayFast.packedGroup 6 0x44b409a848302560242007c473001e4154002400f970e008489b8135006a120c0308299208a0854139802d04c2053c007816080a3075c0f483f1057500962178025005612243e987df10a601440188e89230e1064081828101110186599811d0232403410d862900c20174069848907e201c42948079027d047e1338808823b008408c900d0429046608c836500c1046601082a500ba1a2c0db40798a4243ec2284061823216a4030811d0c8614e403c411d80c2008408e82ab20ea04e208ec68b1666405c10d4119800a0464239867f03ed046601081bf023237bc10c411982c6430434281f680e70eac245807281fb417410a40fb81f60d940be40fba0620bea07ac51d228103be89f81e881d70a1c61e4005800a06fa05ec05d036d02ae0f78736813b1a5c155403da2ae06ea01cc487029603ea010c021000a001c01c803d0b520184234821100f3045c262846d02c637bc2c180e7000208fc04e403d807a001c01c8021000a08ac2438a2915c210a4122802303d5018602e84f3017900e60038021000a018402e80390b5211a4262811702c6160c073823f000201e404ec6cb070a04da03cc697042500e60308007007101860109017000900f60108345000900860308007004205041104021800e01840108005007a01e408580818d2e090a03cc43f204a39bc31f88a0807b01e40438061010202fc003809d0a7200842488005090602ac8088429047e000401e802d030a270c399816b048a05e4093403d810e00f2055ca29000902760038061013a084c34b821081030e540024061800a0084248808108da02ac8888060815700141ca808701c90206010800508da12440964079804200140438079098a02aa03cc007088a11b4148817480430014043809d098a11b45149029222210a405580e5057e00840f481bb01ae081c01a88cd0fa23ac2010c087000a039415f813d00420204075811f040600d403c811481d700b4003858d01d6090c10f80a9043503ae7d588791d0e344c0d9811881cb11b416e80bf164d0206087820b01ba00d404040ab85fe2e5a04ec005010e3fbc10440819a2601e63f987e080ef05bc016406b80e2121c1c5814680c7001c0fb40398d260072019c483006a3c52010c087090603f200fc7df1022211c07a400580c6001c002806b00ba007c01081f6803f007c016919d02c60174294800700020fbc11f803302fa07b40a58834806708fc00085cf00ee28540a5836502a5007e02e8007003e07dc16b821904c608b41f7823f0ba200ca00fc05d000e00848ce816300ba16a4003800107de08fc2e78a93142a01dc2a1801f0056033c42787db0631007e01c80d2800b001c031806b013a058c02e8007010e007c00281670042017408b807901560c1c01680ab01ca0204060831b0296283a072c02d000e04fc0a583108157001c18680d2800b0174003800500430d941224005810e007c0b3811700f200141838005005609bc31e8163090e020400d80c10042096c13e8331011a04bc3ef813f1022211c821408181c2129481b813f063a18aa002c2c504de18f40b1805d000a006c060802104b609f41988048800b1754069826301c2037c25282df0c56213440a8001000901e602e80778602084a024c20302a6060c742401fa0a6045c6fa84b702c6032c377882300ba001c043801f05e60bd4178909d0d8a07cc08e8335009101ae8068063800e01ac03181f703ae086404e919d03da02ac016826507760534195807703da00b40eb814d02fa05e431e85210ee2169c24883910392021c8168673151a0a6c86f80b308ae14bc17682d9151e0f942fe857f0e12137c3da81f50bca3a6c19e407784520c0c040807900ed02ae04e919d03da08640eb81f702de414c0be814907de1744131826f143d027610c830d03ed02463e88f6e80d7018c0fb81d700d646740f6809102fa05e40a4809d005a099c39980ab03f200ac0ac913903b61ff4225889f201502ae248913700c102760eb806b233a07b4048817d029205e40fb808702de09d47938085017211640fc83ef0ba208cc5018a151e4207c41204091a33a07b424881d7072207240fb81571d7a14c40cd90ff20a600b41148267029a1ccc22c828f03b21d7c19b83bf146e288452982b70aea19e2035c1d703ee021c0f1848700d607e40158d130fbe3df4034817d13a607b42c68fab03f64394909802d01fe030425291aa80d7075c0f1818103ee021c05c8f27013a0fbc01681a70ba2099c3ad4063800e01ac048836500c502060ab83031351018e0758081226e018c0b5824303420882031d13707de02048ce806301de169c34b810b085a41f4055884480c744dc8ce814102de173c0d280e504de01f4031815102920b1a031c5cf085a018a072c5cf010e056c166810f02f209bc5348eaf03de03920d2c13f0216068618b907c81df03bc0a0c697032d03be01682bf0252099408580ef042502061f7808101d7275c12285cf064d020629880cb02ae05048ce811b0dde037c8298303005a03ac19190af034a06841088221029a02020d0c5cf034106962d387710f71068601681fd06162b7a094c1fd065503be09f8549160a445c2dd40e58aa20aa40d240b39e5e1d347d9409186ca0242050c0e5119e09a40598a58812301ac24880a1012206841224091836a035c8ce80dd02a6) (ReplayFast.packedGroup 6 0x3606c800d003d000e0ab801b000a1224015800302d6003c2908179033208ac0f281db0fbe16347be8b0e800700ac03a8157000a122431487330176007c0ae8003004600e444c8e87022a05dc17d8e87011a09f401080710916137c023817d07e21f043f484d503de146c2d3807304a9000e0ab801100060014015801f05721ccc314848900e200e444c889d1d0e1fa43ea808d230e00c428f828103a6040c118804e8073099c805401f8912007c06c401b804e11cc8229121170e00b413c814f148e051431b81f103a2006c0f781f30072190c0028489009201340a98079001e14840bc81e5025612dc101880f0b1a071484d80ff039e1724071837305be048c102827d000644fa026c00501f6008c0158643000a1224043852102f204ac0ed880f0662048c15e909b0b9208141a48a65001e069a024c02708e641148908b87005a09e40a78a47028a18dc0f881d1003607bc0f980390c86003c0028489058a04f40248e87025604540a94049800a1224407804902ba080c01580232136076c2e483511ff1012643c88030b1a071c020c361048d00e632182a504a600142448071010e09dc146824f01ae07a4007802b0046081c09e81a701160b3c4668a0f0fbe1f8c1988333101e00440618889024603d414382bd0322426c0e790df0b921b9439f86c5096e038c5c982df0462089c102882506961fac08289ec804f010401c800f004e008450c80448073009c0028685001e01240168039000a009c13f8021010e08ac0ae82732182058c09e81a7040e0eec1308a6501ee0132024c039170e02f4020c089004d00e6013800500720104342816a808300e42b18005004e01043f188890912060c07a801c807300140138039008309fc74f8bdb2176054c02e806c807300e41688331004e00145c3802d016e14742b1827f0912008404387df0fca1f8c7be87f710322224024818302960b9419980f5018203140618b33034e3c0c13980bf03fe087408d905723720a8c130808f03ae014453283af13d604141a78a6d0fd6153425481ae8073009c0028b87005a02dc28e827f0a72010401c8049966607a2020c563001200ac024805d057e03ba013c0050912009c5c3905314ce086c09f82190c520fc415d80d90fbe065c182806122ea0672013c0050912021c01680410436003c50c827321820674162813f030e05140b1806d00fe006482b81e5101e21e42c68219038e009c123872b069e0d7c1b080570072172419240418082001404386290e66028409f80cb02ae03b405f811b046e3d0c252826d043103b60028529022e0d140ce8f3f04321474252822481430014314814b01420c14030802b02660672050c0050c52021c0cb80bf017603640ce83f3226e042a020c005091201c4781821b0c5202840ab8163027e065c02080d98a4218a424482db035600243ff8f8881433c0c10d9233005a1ccc808821907e20b04136811f094a22643f485210a7e04fc06580a081773eac05d8878817b003c11540898d0a0012020c00d003f004487240058042007c15580051432058200fc021008206e40028161010e022414c801f00d20852044c0210c860104806830d0429007e010800502c20c2417b4005804201040dc84870306007c002846d14524154214818f036d007e01080410372060c243808905560364806802102c6045c10a80bd04c61ddc08a822d003d03660108089055617541fe80410372060c09280870532069c0a480d9047a00b206cc087034e008414c82ab037214e41a383090e66099c10a826b02250226010804103722e1c0168b330532092410a904506ca06da020c021001e02240b0804104c6099c10a802d1e4e02e416e81b706ca06fa020c02100c20a640bc8041000a11b4514911120aa10a409a81b70906063a020c021001e1754030829902920104137816f01da287a020c02100c20a640448161001e00b43998041113a1f843fc811f0896230a020c021001e212475988bb008206da044c02100c20a640079053005a1ccc0a68089094a03cc2628004811300840658157172e02842ea81be80fb09ac0079053005a1a14129814d0e66122429886430a723af487f80cb02ae2e5406c819b068601f413e8285057a0a0c04490df119e1f7c25285e51efa28dc4f481c10a9d036613585310f8e43fc0658157172a0d0c88680d908b21bbc0f890de81b33edc0e586c48113445475e400f8042003c0449137048a011c1b281f68113003c121800f0112091406c839503ed03660078021209a0aaa044c021001e455c155400f801e022450c802b009601845c3863704e6122423980210a72021c15f818703e2074400b81f3225a036412c833105f6076c0bc803c81b318dc1398087009601845c3818703e211cc78181d1002e00840f9912d0f8e00ac01681a9091209f415e808d0562073c3f087e30dca21547c0803d01f2234c06c40f98b4e2e047bd40d982a203e40bc8096811301840078b870c6e09cc2448021010e28643e38079208a415c04482571f9e024635886bd0bc2015a044c06109122e1c3e380790236415c50582b080f314e404382bf005a09cc0d48473054e035c0a981870a4205e40e881e5012e07cc06c909b039e1b947bd400f970e00840308299001e06dc31b827308e6021c016814d029e061c0b081f10a4205e40e8801703e6))) (q (q (ReplayFast.packedGroup 6 0xe33f803d04e6000c013867f030e00f2001c67f007a0a5c02d80270cfe00f452a804d08e62e1c016804700060104031804f0046174c21d823320be209c04a884d108a002c00488150fea070a031c027008244448ab804280b719fc01e80050212001433f803d00b60186013832080bb01340238045034e05ec4fb4039804e0102019c00f036200cc26280390037014c00d805d098207b202ec04f0a72455432080188037006c02e806100ae0862030c033009e07dc02ac2731e9e006200dc04f00aa006a02ec8a3009d015602a805d03b24884027405d8d361a3c03181be80af190c18640558d1606fa029c01b009d000e00182ca80a3000c0c4404f80060752026c00302d9012600180d0808f000c06640458006031a021c003015d01060018098807b000c049403580060192014c003005100ce0138035006500e601380358c8226d2019d029004e00cc01a864103ed00d601388a3098500ce8d4802680631a2c04e402b856a001c35086930435009e001802b0126009c34b80288057000c00380d10006009c3458028804f000c013802b208a024c041802d04ce26f48858ecf0162075439982890c52055c22180a901a1009e001802b208a024c041802d04ce009c885826b094500ae00180b9221607541b5842d015d009e00185c90baa22840ea401b9146086200cc011004e003c00381bf22ae07d4247801904e62e1c50c82711d16006a013c00f205e40c4262824d08521724010818d004b001c10a91570215008611a8007170e00b4010868b02690086011802f000e04c402982990fa61f641dd82611022206415980ab0401004601088a300aa001c0078011021600bc07e401180aa0ff41168aa70ba6209c13080108043228c02a827300aa006424783fd004209445c38a1903ba09c2010c019000e006e14a80430c6e096c0f9912d1366123c50c827100361c74048401b891e010c29b86b50bbe036a00cc48f0c6e3a0c5c3827104e604ec12c400f8006026400781f9136a000c00381b70132228c00c400f801e006a00fc25f04ca01dc2c1401b8036000c45180988037034c00d8007061a091200dc1b700331a2c069400f8006026415382ad0926003c0db88a3098a1f1c00c824505c2093200cc68501a5003e0018099001e228c069400f800e1a5c12240058162000e001919d000a008400781b88007008400181ad001f19fc00740058056158c00780210006006c0d682130c5200140ad914703da00646fa84a5004a007c8ae820d005a1cbc1364025800600140ad856302190066001800502b6158c043811700d100160108003035a00640c1802503da11b4888810f0bda0012012c00f0042000c0d6862905a6006200dc9d30049006601580030032131481480dd02e200c200cc00f0042000c00d802b090e158c007802100e2021c0b88ec1004e03a401880b90032085409f82190c52148c1f888290202221c01a870f0216027c2a4403188e24434069402b8ac6003c3218021008900962b1800f004208543408024804f3b2c40b80d2804b003c321801c803f1e0c00780210c86000c00e8ac5003719fc0d6400f80362e1c4d58003004e043c01287df0fee007c007863704f207c40019045031611cc010808714aa444415f815b03a2005c0f9912d041647cc198909b037a073a013c0031356003c82280dd0042455c0d64025800626ac00f818b001e411406e8021035a1224043911314aa056a007c0031356007c0c58021035a084c01280dd004e1de4738800e804f26ac0018213004206b413f801f03161f9440c8011045e0b22012c021000626ac0d6827f003e062c1168e9f0fca20645c382c90059007e14b8273010e0b5200dc01b04d6086c010868b0555006e0018f4f042100465c3802c801f082c89b810e801b14bc3908164800b10d40194003804e4034013801b000600b40b782751e4e0b7404280b908ae11640089053054a094c0028489001e18a4006817d02a60a8415782b900d605740f880eb21be007c25282250c56147c42288471d0e0094340811502a212740aa401f81c2039c06482e2801f0014244824502d6003c01581490456439486c9119018214f2008c027000600b479380b901ae0b741b281d68007006c002848900e20d1c001814d01360884314801101e2075a008c73304da14fc00f40038036009c00284890a7201c400182210e6600440f485210c52007c0eb846d072a444401e80d6803f0fc4226811e802308841a380cb02ae00c2001c003000a007c00680110e660d1c00d80270a724434135846d02fa099c2ea8a210146287a008c01b0006007c0088005004e122404380cb00d244347ae8177022a1f8c7c0809700723d542d3825c8073009c03e800480231ccc01385390022032c1a3803184d6427416180a480230014006802702a602e4008401f8006006c013801f1d9e091200fc01b001e08ac2c68181000600142448d1305f21f7c07f8f7d02e6003c11581810b1a344c3f18f81038e00ac01380050912021c0b581a703b60d2c13589f68023009c0028153201e0dac0be904d02a1000e0ab801b004e14e4001801102d609ac807873302fa05ac1a382670baa272405189c68023006c01380050912021c290800d02f20794007826b0456069c2c688cd1362071c43c80408007055c00d8027000a02e40018153048a) (ReplayFast.packedGroup 5 0x60028000806f001402c403593de000a017c0050a9100a64da8002804f3d640014025892a000a00bc005043500560028212802700140cb400d853a000a005c0050215002611f80059146000e0018009000a002c030800913a60012005c007002d0026006800b02d240fc00580090006001c01d803c8017003400a8457208e003400a845908ae05bc009804f008e0d1c00580350006001c01e8039009a05242908025008a069c2c6817b1402009c15283d904ea27f402e864d0c9e152c503887d0f5a1e944248a0514121e340674027804e02fc4d140258072002c01a8003000e00f43b881e10166010c083802f097200a200ac16f004e2c9c03380848027003401380e4801b003401f804f0026405c02340138072000c0168037007e013c0098145000e00f400a80450b1a05fc3e980251451005600a800c807f00fc0238163002500fe01c8013028a000c003803d005a1ccc00580350082003200ac00b006a2c6c00140138006001c01e8015007200fc027802d0026011c0a68003000e00f4399800b006a010673d884b1d6e091c58d8044807f443c006403b80ae00a2005c003000e00f4005869b0051002e005900d008d002e0059053004e000c003803d0362002c072804f007201342dd88bb10f9002e3c18003000e14e43af800b004e000c00387830a721d7c0d8803d005202fc1f58fdc806f001c133803c801700b41df814d0b3206c40018007007a1cb43c1853900160134065815714a628dc2da8531007643fc0ef841701bd002e0a68003000e00f419c8881107209ac31e828b04b20cc413383668007000c02440098016002400bc03d201a005634b8028802740fc006c02900121a5c01e400b806e01042008195092601441d585a9015a004c01f91e70016005400b805f001a1c8412d812100f6079a028c5a9032a28ec8614041808200de7b18401055a06a48688f59006d01060288041032a16ac276881309260152028c0b50082137c2d587831ec606540d8856300b6018c000823f088e30fc5448a5f15062a041258891111e22cc40086cd05ce0ba4028406388da02d47b1805b0082137c0ca85ab10261004249806309ee0152031c23f0816465c54d405b808206542d58813092613e402a4041832a16ac4098493008201560569170808306542d5857f0ee6124c4098110806f050c149815f041e0a7c5cf8a3480171dec0d1800a804b10fc7b78042803300244fc803300960062011c023001227e40cb803300960152011ca39001100862399111001200dc4fc8023001206340128473001241a42e4902f085227e401040238066035a005c3af014d002600180070091)) (q (ReplayFast.packedGroup 3 0x41a40098015029a008c00b8015005a1ccc769803b001200040c9401380261e0c00280230031004e002802b005d00360028011004600a4533801a800b004c533800d0026008401a8011000e00b4012801f000a053401b820c804b00ac111400d802600840188025002611b48348021006a299c006823b11360c3c2628b97065e14da01ac013004200763508019a33a0072009c011000e006c01489ab003200a2008c06f082a00d42238c3f00120004599819f005207da003c013000e006c01086970441001e014800705321a2c00940038022000a002c005025100ee00280d4807322ac001401d800a0072015c0050055) (ReplayFast.packedGroup 2 0x18001004e0014014801b000e000c002801c800f3c5c00540059356000e00080051666000c0078033007206ea001c0210036012c0014005805200148aa8052800b289c00080810015000600880070066012c00280230052006c236800d005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28601 : (runProg 6 (evenMask 217) (s28601,get4 s28601 0) p28601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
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
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h38 h52 h56 h70 h74 h82 h85 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s28601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z906 18),Z5066,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R Z1733 u38 38),(R Z6771 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7718,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z3747,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z1167,Z5373,Z1167,Z1167⟩,⟨(R u37 Z1970 37),Z7065,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u56 Z2861 56)⟩,⟨⟨Z570,Z4228,Z570,Z570⟩,⟨(R u91 Z1389 91),Z5805,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2263 108),Z7338,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3052⟩,⟨⟨Z733,Z4652,Z733,Z733⟩,⟨Z1541,Z6486,Z1541,Z1541⟩,⟨Z2432,(R Z7465 u104 104),Z2432,Z2432⟩,Z3263⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3569,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u91 Z982 91),Z5100,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1813,Z6818,Z1813,Z1813⟩,⟨(R u56 (R u52 Z2666 52) 56),(R Z7743 u104 104),(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨(R Z347 u69 69),Z3823,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1194,Z5432,Z1194,Z1194⟩,⟨(R u121 Z2102 121),Z7113,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u56 (R u52 Z2877 52) 56)⟩,⟨⟨(R u108 Z610 108),Z4332,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1423 91),Z6024,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2285 37),(R Z7362 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3142 121)⟩,⟨⟨Z768,(R Z4738 u8 8),Z768,Z768⟩,⟨(R u91 Z1584 91),Z6531,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2462 108),Z7637,(R u108 Z2462 108),(R u108 Z2462 108)⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5155,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1848,(R Z6840 u104 104),Z1848,Z1848⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7774 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨Z1239,Z5571,Z1239,Z1239⟩,⟨(R u108 (R u74 Z2156 74) 108),Z7140,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z669 u69 69),Z4512,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1487 85),Z6270,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2341,Z7423,Z2341,Z2341⟩,Z3187⟩,⟨⟨Z796,(R Z4793 u8 8),Z796,Z796⟩,⟨Z1626,(R Z6570 u104 104),Z1626,Z1626⟩,⟨(R u121 Z2523 121),Z7658,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3317⟩⟩,⟨⟨⟨Z185,Z3670,Z185,Z185⟩,⟨(R u18 Z1106 18),Z5202,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 Z1898 101),(R Z6862 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2805 u120 120),(R Z7816 u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z4040 u8 8),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R Z1330 u10 10),Z5751,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2203 108),Z7171,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z707,Z4584,Z707,Z707⟩,⟨Z1515,Z6452,Z1515,Z1515⟩,⟨Z2381,Z7443,Z2381,Z2381⟩,Z3209⟩,⟨⟨Z822,(R Z4867 u8 8),Z822,Z822⟩,⟨Z1651,Z6706,Z1651,Z1651⟩,⟨(R (R Z2591 u82 82) u116 116),Z7687,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3472,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,Z5072,Z936,Z936⟩,⟨Z1752,Z6777,Z1752,Z1752⟩,⟨(R u56 (R u52 Z2652 52) 56),Z7724,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3754,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1177 85),Z5379,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1974 37),Z7073,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨(R Z590 u44 44),Z4264,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1393 91),Z5966,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2267 108),Z7343,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z749,Z4669,Z749,Z749⟩,⟨Z1547,Z6494,Z1547,Z1547⟩,⟨Z2437,Z7476,Z2437,Z2437⟩,Z3268⟩⟩,⟨⟨⟨Z88,Z3575,Z88,Z88⟩,⟨(R u52 Z999 52),Z5120,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1818,Z6824,Z1818,Z1818⟩,⟨(R u37 Z2703 37),Z7754,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z352 u69 69),Z3840,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u56 Z1205 56),Z5447,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2134,Z7119,Z2134,Z2134⟩,(R u57 Z2917 57)⟩,⟨⟨Z640,Z4404,Z640,Z640⟩,⟨(R u91 Z1427 91),(R Z6138 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2310 101),(R Z7371 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3155⟩,⟨⟨Z773,(R Z4757 u8 8),Z773,Z773⟩,⟨(R u91 Z1591 91),Z6536,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2468 108),Z7642,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3296⟩⟩,⟨⟨⟨Z139,Z3635,Z139,Z139⟩,⟨(R u85 Z1070 85),Z5165,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1879 37),Z6846,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2758,Z7788,Z2758,Z2758⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3879,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1250 u120 120),Z5606,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u74 Z2161 74),(R Z7146 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u57 Z2947 57)⟩,⟨⟨Z675,Z4528,Z675,Z675⟩,⟨Z1501,Z6304,Z1501,Z1501⟩,⟨(R Z2351 u38 38),Z7428,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3195⟩,⟨⟨(R Z803 u8 8),(R Z4811 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1632,Z6592,Z1632,Z1632⟩,⟨Z2541,(R Z7664 u104 104),Z2541,Z2541⟩,Z3331⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3692,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u85 Z1123 85),Z5216,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1936 101),Z6873,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2813 56),Z7836,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,⟨(R u27 Z1365 27),Z5760,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2222,Z7298,Z2222,Z2222⟩,(R u121 Z2979 121)⟩,⟨⟨(R u70 Z711 70),Z4592,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1526,Z6459,Z1526,Z1526⟩,⟨Z2389,Z7448,Z2389,Z2389⟩,Z3233⟩,⟨⟨Z826,Z4919,Z826,Z826⟩,⟨Z1655,Z6739,Z1655,Z1655⟩,⟨(R u52 Z2595 52),Z7696,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z964 91),Z5080,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1762 u66 66),Z6783,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u56 (R u52 Z2658 52) 56),Z7732,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨Z326,Z3760,Z326,Z326⟩,⟨Z1183,Z5391,Z1183,Z1183⟩,⟨(R u101 Z1998 101),Z7079,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u56 Z2869 56)⟩,⟨⟨(R u108 Z598 108),Z4292,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1398 27),Z5993,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2271 108),Z7350,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z757,Z4688,Z757,Z757⟩,⟨(R u27 Z1559 27),(R Z6503 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2444,Z7481,Z2444,Z2444⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3593,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z1003 18),Z5138,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u52 Z1824 52),Z6830,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2729 101),Z7760,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z384,Z3859,Z384,Z384⟩,⟨(R u56 Z1219 56),Z5462,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R Z2143 u10 10) u44 44),Z7127,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u121 Z2931 121)⟩,⟨⟨Z645,Z4428,Z645,Z645⟩,⟨Z1447,Z6247,Z1447,Z1447⟩,⟨(R u101 Z2317 101),(R Z7376 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3174⟩,⟨⟨Z777,(R Z4769 u8 8),Z777,Z777⟩,⟨(R u91 Z1598 91),Z6546,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2477,Z7647,Z2477,Z2477⟩,Z3306⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3642,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1079 85),Z5175,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6851,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2778 u38 38),(R Z7803 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5671,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2181,(R Z7151 u104 104),Z2181,Z2181⟩,(R u57 Z2951 57)⟩,⟨⟨(R u70 Z699 70),Z4548,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1505,(R Z6319 u104 104),Z1505,Z1505⟩,⟨Z2361,Z7433,Z2361,Z2361⟩,Z3199⟩,⟨⟨Z811,(R Z4828 u8 8),Z811,Z811⟩,⟨Z1640,(R Z6620 u104 104),Z1640,Z1640⟩,⟨(R u52 (R u18 Z2554 18) 52),Z7675,(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,Z3351⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3713,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1130 85),Z5241,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 (R u70 Z1940 70) 101),Z6881,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,Z2852⟩,⟨⟨(R u91 Z544 91),Z4112,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z5774,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2255 108),Z7304,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4612,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨Z1530,(R Z6463 u104 104),Z1530,Z1530⟩,⟨Z2404,(R Z7453 u104 104),Z2404,Z2404⟩,Z3245⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4988,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6745,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2604 52),Z7702,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z973 91),Z5085,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1787,Z6788,Z1787,Z1787⟩,⟨(R u52 Z2662 52),Z7738,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z335,Z3810,Z335,Z335⟩,⟨(R u85 Z1188 85),Z5405,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7108,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u56 Z2873 56)⟩,⟨⟨(R u74 Z605 74),Z4312,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1402 27),(R Z6000 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2275 108),Z7357,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z761,Z4708,Z761,Z761⟩,⟨(R u27 Z1566 27),Z6523,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2451,Z7488,Z2451,Z2451⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3603,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1032,Z5148,Z1032,Z1032⟩,⟨Z1831,Z6836,Z1831,Z1831⟩,⟨(R u101 Z2738 101),Z7768,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u70 Z391 70),Z3864,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1232,Z5494,Z1232,Z1232⟩,⟨(R u74 Z2150 74),Z7135,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2935 121)⟩,⟨⟨Z656,Z4468,Z656,Z656⟩,⟨(R u85 Z1475 85),(R Z6261 u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2329,Z7389,Z2329,Z2329⟩,Z3182⟩,⟨⟨Z787,(R Z4777 u8 8),Z787,Z787⟩,⟨Z1618,Z6560,Z1618,Z1618⟩,⟨(R u57 Z2493 57),(R Z7652 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3313⟩⟩,⟨⟨⟨Z172,Z3661,Z172,Z172⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5181,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1892 101),(R Z6857 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2801 u120 120),(R Z7809 u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4008 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5735,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2195 u44 44),Z7162,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u74 Z703 74),Z4564,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1510,Z6344,Z1510,Z1510⟩,⟨Z2377,Z7438,Z2377,Z2377⟩,Z3203⟩,⟨⟨Z818,(R Z4857 u8 8),Z818,Z818⟩,⟨Z1647,Z6654,Z1647,Z1647⟩,⟨Z2584,Z7680,Z2584,Z2584⟩,Z3357⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3742,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u70 Z1137 70),Z5297,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u37 Z1960 37),Z7056,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2856 u120 120)⟩,⟨⟨(R u91 Z557 91),Z4152,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1384 91),Z5780,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2259 108),Z7333,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z726,Z4632,Z726,Z726⟩,⟨Z1537,Z6481,Z1537,Z1537⟩,⟨Z2427,Z7459,Z2427,Z2427⟩,Z3258⟩,⟨⟨(R u18 Z896 18),Z5059,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6767,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2642 u116 116),(R Z7707 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z907 18),Z5067,(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R Z1734 u38 38),Z6773,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2649 52),Z7720,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u70 (R Z297 u69 69) 70),Z3749,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R Z1170 u21 21),Z5375,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1971 37),Z7066,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u56 Z2862 56)⟩,⟨⟨Z582,Z4236,Z582,Z582⟩,⟨(R u91 Z1390 91),Z5841,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2264 108),Z7340,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z739,Z4656,Z739,Z739⟩,⟨Z1542,Z6488,Z1542,Z1542⟩,⟨Z2433,(R Z7466 u104 104),Z2433,Z2433⟩,Z3264⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3570,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z985,Z5104,Z985,Z985⟩,⟨Z1814,Z6819,Z1814,Z1814⟩,⟨(R u52 Z2667 52),(R Z7745 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z348 u69 69),Z3833,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1199,Z5436,Z1199,Z1199⟩,⟨Z2112,Z7115,Z2112,Z2112⟩,(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨(R u108 Z611 108),Z4348,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1424 91),Z6106,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2291 37),Z7364,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z770,(R Z4751 u8 8),Z770,Z770⟩,⟨(R u91 Z1585 91),Z6532,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2464,Z7638,Z2464,Z2464⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1040 u116 116),Z5156,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1853 108),Z6842,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2753,(R Z7775 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z417 1),Z3875,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1241,Z5591,Z1241,Z1241⟩,⟨(R u108 Z2157 108),Z7142,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z670 u69 69),Z4516,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1493 85),Z6272,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2342,Z7424,Z2342,Z2342⟩,Z3188⟩,⟨⟨(R Z798 u8 8),(R Z4797 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1628,(R Z6572 u104 104),Z1628,Z1628⟩,⟨(R u121 Z2525 121),Z7659,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3319⟩⟩,⟨⟨⟨Z186,Z3689,Z186,Z186⟩,⟨(R u18 Z1108 18),Z5208,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1899 101),Z6869,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,(R Z7817 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4044 u8 8),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u74 Z1345 74),Z5754,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2205 108),Z7172,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u74 (R u70 Z708 70) 74),Z4585,(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨Z1518,Z6454,Z1518,Z1518⟩,⟨Z2382,Z7444,Z2382,Z2382⟩,Z3210⟩,⟨⟨Z823,(R Z4869 u8 8),Z823,Z823⟩,⟨Z1652,Z6732,Z1652,Z1652⟩,⟨(R Z2592 u82 82),(R Z7689 u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3473,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z5077,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1759,Z6778,Z1759,Z1759⟩,⟨(R u56 (R u52 Z2653 52) 56),Z7726,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3756,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1178 85),Z5381,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1995 101),(R Z7074 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨(R u74 Z592 74),Z4272,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1395 27),Z5968,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2268 108),Z7344,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z752,Z4672,Z752,Z752⟩,⟨Z1548,Z6496,Z1548,Z1548⟩,⟨Z2438,Z7477,Z2438,Z2438⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z1000 18),Z5125,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1819,Z6826,Z1819,Z1819⟩,⟨(R u37 Z2706 37),Z7756,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u70 Z380 70),Z3841,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u56 Z1208 56),Z5452,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2138 u44 44),(R Z7120 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z2924 57)⟩,⟨⟨Z642,Z4412,Z642,Z642⟩,⟨(R u91 Z1428 91),Z6158,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2311 101),(R Z7372 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3158⟩,⟨⟨Z774,(R Z4761 u8 8),Z774,Z774⟩,⟨(R u91 Z1592 91),(R Z6538 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2471,Z7643,Z2471,Z2471⟩,Z3297⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨(R u85 Z1073 85),Z5169,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1880 37),Z6847,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2764 56),Z7794,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3880,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1251 u120 120),Z5616,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u74 Z2162 74),(R Z7147 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u57 Z2948 57)⟩,⟨⟨Z681,Z4532,Z681,Z681⟩,⟨Z1502,Z6316,Z1502,Z1502⟩,⟨(R Z2353 u38 38),Z7429,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3196⟩,⟨⟨Z805,(R Z4815 u8 8),Z805,Z805⟩,⟨Z1634,(R Z6606 u104 104),Z1634,Z1634⟩,⟨(R u18 Z2551 18),(R Z7665 u104 104),(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3337⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3696,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u85 (R u70 Z1124 70) 85),Z5220,(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨(R u101 Z1937 101),Z6875,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 Z2815 56),Z7840,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4084,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),Z5767,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2252 108),(R Z7299 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u70 Z712 70),Z4596,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1527,Z6460,Z1527,Z1527⟩,⟨Z2392,Z7450,Z2392,Z2392⟩,Z3239⟩,⟨⟨Z828,Z4922,Z828,Z828⟩,⟨Z1656,(R Z6740 u104 104),Z1656,Z1656⟩,⟨(R u52 Z2597 52),(R Z7697 u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z967 91),Z5081,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1763 u66 66),Z6784,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u56 (R u52 Z2659 52) 56),(R Z7733 u104 104),(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨Z331,Z3762,Z331,Z331⟩,⟨Z1184,Z5397,Z1184,Z1184⟩,⟨(R u101 Z1999 101),Z7080,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u56 (R u52 Z2870 52) 56)⟩,⟨⟨(R u74 Z602 74),Z4296,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1399 27),Z5995,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2272 108),Z7352,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u57 Z3116 57)⟩,⟨⟨Z758,Z4692,Z758,Z758⟩,⟨(R u27 Z1560 27),(R Z6504 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2445,Z7482,Z2445,Z2445⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u52 (R u18 Z1005 18) 52),Z5141,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨Z1825,(R Z6831 u104 104),Z1825,Z1825⟩,⟨(R u101 Z2732 101),Z7761,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z385,Z3860,Z385,Z385⟩,⟨(R Z1222 u8 8),Z5467,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2144 108),(R Z7129 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2932 121)⟩,⟨⟨Z647,Z4432,Z647,Z647⟩,⟨Z1450,Z6250,Z1450,Z1450⟩,⟨(R u101 Z2320 101),Z7383,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3178⟩,⟨⟨Z778,(R Z4770 u8 8),Z778,Z778⟩,⟨Z1606,Z6548,Z1606,Z1606⟩,⟨(R u108 Z2480 108),Z7649,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3309⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3644,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1083 85),Z5176,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1889 101),Z6853,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2784,(R Z7805 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5691,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2188,Z7158,Z2188,Z2188⟩,(R u57 Z2952 57)⟩,⟨⟨Z700,Z4552,Z700,Z700⟩,⟨Z1506,(R Z6320 u104 104),Z1506,Z1506⟩,⟨Z2371,Z7434,Z2371,Z2371⟩,Z3200⟩,⟨⟨Z814,(R Z4829 u8 8),Z814,Z814⟩,⟨Z1641,(R Z6622 u104 104),Z1641,Z1641⟩,⟨(R u52 (R u18 Z2557 18) 52),Z7676,(R u52 (R u18 Z2557 18) 52),(R u52 (R u18 Z2557 18) 52)⟩,Z3352⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3716,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R u70 Z1131 70) 85),Z5270,(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨(R u101 (R u70 Z1941 70) 101),Z6882,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,(R Z2853 u120 120)⟩,⟨⟨(R u91 Z550 91),Z4116,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),Z5776,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2256 108),Z7305,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z716 74),Z4616,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1533,(R Z6464 u104 104),Z1533,Z1533⟩,⟨Z2406,Z7455,Z2406,Z2406⟩,Z3247⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5020,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6746,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2632,Z7703,Z2632,Z2632⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),Z5086,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1788,Z6790,Z1788,Z1788⟩,⟨(R u52 Z2663 52),Z7739,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z336,Z3811,Z336,Z336⟩,⟨(R u85 Z1189 85),Z5409,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u57 Z2067 57),Z7109,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u56 Z2874 56)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4320,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1404 27),Z6006,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,Z7359,Z2276,Z2276⟩,(R u121 Z3136 121)⟩,⟨⟨Z763,Z4724,Z763,Z763⟩,⟨(R u27 Z1570 27),Z6524,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2455,Z7633,Z2455,Z2455⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1036 u82 82),Z5150,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u52 Z1834 52),Z6837,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u101 Z2740 101),(R Z7770 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u70 Z393 70),Z3866,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1233,Z5496,Z1233,Z1233⟩,⟨(R u74 Z2152 74),Z7136,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2936 121)⟩,⟨⟨Z660,Z4472,Z660,Z660⟩,⟨(R u85 Z1481 85),(R Z6262 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2330,Z7390,Z2330,Z2330⟩,Z3183⟩,⟨⟨Z789,(R Z4778 u8 8),Z789,Z789⟩,⟨Z1620,Z6561,Z1620,Z1620⟩,⟨(R u57 Z2499 57),Z7654,(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨Z173,Z3663,Z173,Z173⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5184,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1894 101),(R Z6858 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2802 u120 120),(R Z7810 u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4012 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5736,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2197 108),Z7164,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u74 Z704 74),Z4568,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1511,Z6449,Z1511,Z1511⟩,⟨Z2378,Z7439,Z2378,Z2378⟩,Z3206⟩,⟨⟨Z819,(R Z4861 u8 8),Z819,Z819⟩,⟨Z1648,Z6662,Z1648,Z1648⟩,⟨(R Z2588 u116 116),Z7681,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3359⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3743,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u70 Z1141 70),Z5317,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u37 Z1961 37),Z7057,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2857 u120 120)⟩,⟨⟨(R u91 Z558 91),Z4204,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1385 91),Z5782,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2260 108),Z7334,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z728,Z4640,Z728,Z728⟩,⟨Z1538,Z6482,Z1538,Z1538⟩,⟨Z2429,Z7460,Z2429,Z2429⟩,Z3259⟩,⟨⟨(R u18 Z898 18),Z5060,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6768,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2644 u116 116),(R Z7709 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u18 Z908 18),Z5070,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R Z1735 u38 38),Z6774,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2650 52),Z7721,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z3750,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨(R u85 Z1175 85),Z5376,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1972 37),Z7070,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u56 Z2863 56)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4252,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1391 91),Z5851,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2265 108),Z7341,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z742,Z4664,Z742,Z742⟩,⟨Z1544,Z6490,Z1544,Z1544⟩,⟨Z2434,(R Z7467 u104 104),Z2434,Z2434⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,Z5116,Z989,Z989⟩,⟨Z1815,(R Z6821 u104 104),Z1815,Z1815⟩,⟨(R u52 Z2671 52),(R Z7746 u104 104),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R Z349 u69 69),Z3835,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1201,Z5441,Z1201,Z1201⟩,⟨Z2117,Z7117,Z2117,Z2117⟩,(R u56 Z2879 56)⟩,⟨⟨Z618,Z4364,Z618,Z618⟩,⟨(R u91 Z1425 91),Z6112,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2304 101),Z7367,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z771,(R Z4752 u8 8),Z771,Z771⟩,⟨(R u91 Z1586 91),Z6533,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2465,Z7640,Z2465,Z2465⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5159,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u108 Z1859 108),Z6843,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2754 56),Z7784,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3876,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1244,Z5598,Z1244,Z1244⟩,⟨(R u108 (R u74 Z2158 74) 108),Z7143,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u121 Z2945 121)⟩,⟨⟨Z671,Z4520,Z671,Z671⟩,⟨Z1496,Z6282,Z1496,Z1496⟩,⟨Z2345,Z7425,Z2345,Z2345⟩,Z3192⟩,⟨⟨(R Z799 u8 8),(R Z4802 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1629,Z6582,Z1629,Z1629⟩,⟨(R u121 Z2529 121),(R Z7661 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3321⟩⟩,⟨⟨⟨Z187,Z3690,Z187,Z187⟩,⟨Z1110,Z5211,Z1110,Z1110⟩,⟨(R u101 Z1901 101),Z6871,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2810 56),Z7834,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4052,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R Z1355 u82 82),Z5755,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2207,Z7295,Z2207,Z2207⟩,(R u121 Z2977 121)⟩,⟨⟨(R u74 Z709 74),Z4587,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1519,Z6457,Z1519,Z1519⟩,⟨Z2386,(R Z7445 u104 104),Z2386,Z2386⟩,Z3211⟩,⟨⟨Z824,(R Z4883 u8 8),Z824,Z824⟩,⟨Z1653,Z6733,Z1653,Z1653⟩,⟨(R (R Z2593 u82 82) u116 116),Z7691,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3475,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z945 27),Z5078,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1760 u66 66),Z6781,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7730,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3757,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1180,Z5383,Z1180,Z1180⟩,⟨(R u101 Z1996 101),Z7076,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u56 Z2867 56)⟩,⟨⟨(R u74 Z593 74),Z4276,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1396 27),Z5972,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2269 108),(R Z7345 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3105⟩,⟨⟨Z754,Z4676,Z754,Z754⟩,⟨(R u27 Z1554 27),(R Z6501 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2439,Z7478,Z2439,Z2439⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z1001 18),Z5131,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u52 Z1821 52),Z6827,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u37 Z2708 37),Z7757,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u70 Z381 70),Z3854,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u56 Z1210 56),Z5457,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2140 u10 10) u44 44),Z7123,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u57 Z2929 57)⟩,⟨⟨Z643,Z4420,Z643,Z643⟩,⟨(R u91 Z1429 91),Z6245,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2313 101),(R Z7374 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3172⟩,⟨⟨Z775,(R Z4762 u8 8),Z775,Z775⟩,⟨(R u91 Z1596 91),(R Z6540 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2473 108),(R Z7644 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3302⟩⟩,⟨⟨⟨Z161,Z3639,Z161,Z161⟩,⟨(R u85 Z1075 85),Z5171,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u37 Z1881 37),(R Z6848 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u56 Z2766 56),Z7795,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3881,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1252 u120 120),Z5636,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u74 Z2163 74),(R Z7149 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u57 Z2949 57)⟩,⟨⟨Z687,Z4536,Z687,Z687⟩,⟨Z1503,(R Z6317 u104 104),Z1503,Z1503⟩,⟨(R Z2354 u38 38),Z7431,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3197⟩,⟨⟨Z806,(R Z4826 u8 8),Z806,Z806⟩,⟨Z1635,(R Z6608 u104 104),Z1635,Z1635⟩,⟨(R u52 Z2552 52),(R Z7666 u104 104),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3339⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3707,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u85 Z1125 85),Z5221,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 (R u70 Z1938 70) 101),Z6876,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨Z2847,Z7841,Z2847,Z2847⟩⟩,⟨⟨(R u27 Z522 27),Z4096,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),Z5772,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2253 108),Z7301,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z713,Z4600,Z713,Z713⟩,⟨Z1528,(R Z6461 u104 104),Z1528,Z1528⟩,⟨Z2401,Z7451,Z2401,Z2401⟩,Z3240⟩,⟨⟨Z829,Z4926,Z829,Z829⟩,⟨Z1657,Z6742,Z1657,Z1657⟩,⟨(R u52 Z2600 52),Z7699,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z970 91),Z5082,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1765,(R Z6785 u104 104),Z1765,Z1765⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7735,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨Z332,Z3763,Z332,Z332⟩,⟨(R u85 Z1186 85),Z5401,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2000 101),Z7081,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R u74 Z603 74),Z4304,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1400 27),Z5996,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2273 108),(R Z7354 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z759,Z4700,Z759,Z759⟩,⟨(R u27 Z1564 27),Z6521,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2449,Z7486,Z2449,Z2449⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3598,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u52 Z1008 52),Z5142,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u52 Z1828 52),Z6833,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 Z2734 101),Z7766,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z387,Z3861,Z387,Z387⟩,⟨Z1228,Z5470,Z1228,Z1228⟩,⟨(R u108 Z2145 108),Z7131,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2933 121)⟩,⟨⟨Z650,Z4444,Z650,Z650⟩,⟨(R Z1469 u21 21),Z6254,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2322 101),Z7385,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3180⟩,⟨⟨Z783,(R Z4771 u8 8),Z783,Z783⟩,⟨Z1614,Z6552,Z1614,Z1614⟩,⟨(R Z2485 u104 104),Z7650,(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3645,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5177,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1890 101),Z6854,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2797,(R Z7806 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z488 74),(R Z3988 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5715,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2193 u44 44),Z7160,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z2953 57)⟩,⟨⟨Z701,Z4556,Z701,Z701⟩,⟨Z1507,Z6328,Z1507,Z1507⟩,⟨Z2374,Z7435,Z2374,Z2374⟩,Z3201⟩,⟨⟨Z815,(R Z4835 u8 8),Z815,Z815⟩,⟨Z1642,(R Z6626 u104 104),Z1642,Z1642⟩,⟨(R u18 Z2560 18),Z7677,(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3353⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3718,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u70 Z1135 70),Z5271,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1958,Z6883,Z1958,Z1958⟩,(R Z2854 u120 120)⟩,⟨⟨(R u91 Z554 91),Z4120,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1382 91),Z5777,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2257 108),Z7306,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u70 Z717 70),Z4620,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1535,Z6470,Z1535,Z1535⟩,⟨Z2418,Z7456,Z2418,Z2418⟩,Z3251⟩,⟨⟨(R u18 Z887 18),Z5057,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6747,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2639,Z7704,Z2639,Z2639⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),Z5091,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1799,Z6791,Z1799,Z1799⟩,⟨(R u56 (R u52 Z2664 52) 56),Z7740,(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨Z343,Z3813,Z343,Z343⟩,⟨(R u85 Z1190 85),Z5420,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u57 Z2074 57),(R Z7110 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u56 Z2875 56)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4324,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1421 91),Z6018,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),Z7360,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z765,Z4728,Z765,Z765⟩,⟨(R u27 Z1571 27),Z6529,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2458 u44 44),Z7634,(R Z2458 u44 44),(R Z2458 u44 44)⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5151,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u52 Z1837 52),Z6838,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7771 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z396,Z3868,Z396,Z396⟩,⟨Z1235,Z5500,Z1235,Z1235⟩,⟨(R u108 Z2154 108),(R Z7137 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z665 u69 69),Z4476,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1482 85),(R Z6263 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2335,Z7395,Z2335,Z2335⟩,Z3184⟩,⟨⟨Z790,(R Z4782 u8 8),Z790,Z790⟩,⟨Z1621,Z6562,Z1621,Z1621⟩,⟨(R u121 Z2516 121),Z7655,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨Z174,Z3665,Z174,Z174⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5190,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1895 101),(R Z6860 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2803 u120 120),(R Z7811 u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4028 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5737,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2198 108),Z7165,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u70 Z705 70),Z4572,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1512,Z6450,Z1512,Z1512⟩,⟨Z2379,Z7441,Z2379,Z2379⟩,Z3207⟩,⟨⟨Z820,(R Z4862 u8 8),Z820,Z820⟩,⟨Z1649,Z6664,Z1649,Z1649⟩,⟨(R (R Z2589 u82 82) u116 116),Z7685,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3382⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z3745,(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨Z1148,Z5321,Z1148,Z1148⟩,⟨(R u37 Z1962 37),Z7058,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2858⟩,⟨⟨Z560,Z4216,Z560,Z560⟩,⟨(R u91 Z1387 91),Z5788,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2261 108),(R Z7335 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z729,Z4644,Z729,Z729⟩,⟨Z1539,Z6483,Z1539,Z1539⟩,⟨Z2430,(R Z7462 u104 104),Z2430,Z2430⟩,Z3260⟩,⟨⟨(R u18 Z904 18),Z5062,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨Z1712,Z6769,Z1712,Z1712⟩,⟨(R Z2645 u116 116),(R Z7710 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3471,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z909 18),Z5071,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R Z1737 u38 38),Z6776,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2651 52),Z7722,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z300,Z3752,Z300,Z300⟩,⟨(R u85 Z1176 85),Z5377,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1973 37),Z7072,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u56 (R u52 Z2864 52) 56)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4260,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1392 91),Z5854,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2266 108),Z7342,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z744,Z4668,Z744,Z744⟩,⟨Z1545,Z6492,Z1545,Z1545⟩,⟨Z2435,Z7474,Z2435,Z2435⟩,Z3267⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3574,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z992 18),Z5117,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1817,Z6823,Z1817,Z1817⟩,⟨Z2700,(R Z7747 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R Z350 u69 69),Z3837,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1203,Z5443,Z1203,Z1203⟩,⟨Z2122,Z7118,Z2122,Z2122⟩,(R u57 Z2915 57)⟩,⟨⟨Z621,Z4384,Z621,Z621⟩,⟨(R u91 Z1426 91),Z6122,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2307 101),Z7368,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z772,(R Z4755 u8 8),Z772,Z772⟩,⟨(R u91 Z1590 91),Z6534,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2467 108),Z7641,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1069 85),Z5162,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6845,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u56 Z2755 56),Z7785,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R Z429 u10 10),Z3878,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1249 u120 120),Z5601,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z7144,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,Z2946⟩,⟨⟨Z674,Z4524,Z674,Z674⟩,⟨Z1500,Z6302,Z1500,Z1500⟩,⟨Z2348,(R Z7426 u104 104),Z2348,Z2348⟩,Z3193⟩,⟨⟨(R Z801 u8 8),(R Z4807 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1630,Z6590,Z1630,Z1630⟩,⟨Z2537,(R Z7662 u104 104),Z2537,Z2537⟩,Z3326⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3691,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u18 Z1113 18),Z5215,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6872,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 Z2811 56),Z7835,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4060,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1363 27),Z5759,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2209,Z7297,Z2209,Z2209⟩,(R u121 Z2978 121)⟩,⟨⟨(R u74 Z710 74),Z4588,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1524,Z6458,Z1524,Z1524⟩,⟨Z2388,Z7447,Z2388,Z2388⟩,Z3219⟩,⟨⟨Z825,(R Z4888 u8 8),Z825,Z825⟩,⟨Z1654,Z6737,Z1654,Z1654⟩,⟨Z2594,Z7694,Z2594,Z2594⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z5079,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1761 u66 66),Z6782,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u52 Z2655 52),Z7731,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z324 u8 8),Z3758,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1181,Z5388,Z1181,Z1181⟩,⟨(R u101 Z1997 101),Z7077,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u56 Z2868 56)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4284,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1397 27),Z5982,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2270 108),Z7348,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z755,Z4684,Z755,Z755⟩,⟨(R u27 Z1558 27),(R Z6502 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2443,Z7480,Z2443,Z2443⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u52 (R u18 Z1002 18) 52),Z5136,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨Z1822,Z6828,Z1822,Z1822⟩,⟨(R u37 Z2712 37),Z7758,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u70 Z382 70),Z3858,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u56 Z1216 56),Z5458,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R Z2141 u10 10) u44 44),Z7125,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u121 Z2930 121)⟩,⟨⟨Z644,Z4424,Z644,Z644⟩,⟨(R u91 Z1430 91),Z6246,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2316 101),(R Z7375 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3173⟩,⟨⟨Z776,(R Z4768 u8 8),Z776,Z776⟩,⟨(R u91 Z1597 91),Z6545,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2474 108),Z7646,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3303⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3641,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1077 85),Z5172,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1885 37),Z6850,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2768 56),Z7796,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3882,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5656,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2170,(R Z7150 u104 104),Z2170,Z2170⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z698 74),Z4544,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1504,(R Z6318 u104 104),Z1504,Z1504⟩,⟨(R Z2355 u38 38),Z7432,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3198⟩,⟨⟨Z809,(R Z4827 u8 8),Z809,Z809⟩,⟨Z1636,(R Z6618 u104 104),Z1636,Z1636⟩,⟨(R u52 Z2553 52),Z7673,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3341⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3708,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u85 (R u70 Z1129 70) 85),Z5237,(R u85 (R u70 Z1129 70) 85),(R u85 (R u70 Z1129 70) 85)⟩,⟨(R u101 Z1939 101),Z6877,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2850,Z7847,Z2850,Z2850⟩⟩,⟨⟨(R u27 Z531 27),Z4104,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1379 91),Z5773,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2254 108),Z7302,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4604,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨Z1529,(R Z6462 u104 104),Z1529,Z1529⟩,⟨Z2403,Z7452,Z2403,Z2403⟩,Z3241⟩,⟨⟨Z830,Z4981,Z830,Z830⟩,⟨Z1658,Z6743,Z1658,Z1658⟩,⟨(R u52 Z2601 52),Z7700,(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),Z5083,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1773,Z6787,Z1773,Z1773⟩,⟨(R u52 Z2661 52),Z7736,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z334,Z3799,Z334,Z334⟩,⟨(R u85 Z1187 85),Z5403,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u56 Z2028 56),Z7107,(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4308,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u27 Z1401 27),(R Z5998 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2274 108),Z7356,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z760,Z4704,Z760,Z760⟩,⟨(R u27 Z1565 27),Z6522,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2450,Z7487,Z2450,Z2450⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3599,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,Z5146,Z1021,Z1021⟩,⟨(R u52 Z1830 52),Z6834,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7767,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u70 Z390 70),Z3863,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1229,Z5472,Z1229,Z1229⟩,⟨(R u108 (R u74 Z2147 74) 108),Z7134,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 Z2934 121)⟩,⟨⟨Z654,Z4464,Z654,Z654⟩,⟨Z1470,Z6258,Z1470,Z1470⟩,⟨Z2325,Z7386,Z2325,Z2325⟩,Z3181⟩,⟨⟨Z784,(R Z4772 u8 8),Z784,Z784⟩,⟨Z1617,Z6558,Z1617,Z1617⟩,⟨(R u57 Z2490 57),Z7651,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3651,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5180,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1891 101),Z6855,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2800 u120 120),(R Z7807 u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4004 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5716,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2194 u44 44),Z7161,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z4560,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨Z1509,Z6338,Z1509,Z1509⟩,⟨Z2376,(R Z7436 u104 104),Z2376,Z2376⟩,Z3202⟩,⟨⟨Z817,(R Z4837 u8 8),Z817,Z817⟩,⟨Z1646,(R Z6628 u104 104),Z1646,Z1646⟩,⟨Z2573,Z7679,Z2573,Z2573⟩,Z3355⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3724,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1136,Z5276,Z1136,Z1136⟩,⟨(R u37 Z1959 37),Z7053,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2855 u120 120)⟩,⟨⟨(R u91 Z555 91),Z4148,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1383 91),Z5778,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2258 108),Z7332,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z724,Z4624,Z724,Z724⟩,⟨Z1536,Z6474,Z1536,Z1536⟩,⟨Z2424,Z7458,Z2424,Z2424⟩,Z3257⟩,⟨⟨(R u18 Z894 18),Z5058,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6764,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2641 u116 116),(R Z7706 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3566,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z980 91),Z5096,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1812,Z6792,Z1812,Z1812⟩,⟨(R u56 (R u52 Z2665 52) 56),(R Z7742 u104 104),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨Z345,Z3816,Z345,Z345⟩,⟨Z1193,Z5431,Z1193,Z1193⟩,⟨(R u121 Z2093 121),Z7112,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u56 (R u52 Z2876 52) 56)⟩,⟨⟨(R u108 Z609 108),Z4328,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1422 91),Z6020,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2281 37),Z7361,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z766,Z4732,Z766,Z766⟩,⟨(R u91 Z1580 91),Z6530,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2460 u44 44),(R Z7635 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3616,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5154,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u108 Z1846 108),Z6839,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7773 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z404 u104 104),Z3873,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1238,Z5550,Z1238,Z1238⟩,⟨(R u108 Z2155 108),Z7139,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z666 u69 69),Z4488,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1483,(R Z6264 u104 104),Z1483,Z1483⟩,⟨Z2336,Z7396,Z2336,Z2336⟩,Z3186⟩,⟨⟨Z793,(R Z4789 u8 8),Z793,Z793⟩,⟨Z1622,Z6564,Z1622,Z1622⟩,⟨(R u121 Z2519 121),Z7657,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨Z184,Z3668,Z184,Z184⟩,⟨Z1095,Z5198,Z1095,Z1095⟩,⟨(R u101 Z1896 101),(R Z6861 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2804,(R Z7815 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4032 u8 8),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1307,Z5741,Z1307,Z1307⟩,⟨(R u108 Z2201 108),Z7170,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u70 Z706 70),Z4580,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1513,Z6451,Z1513,Z1513⟩,⟨Z2380,Z7442,Z2380,Z2380⟩,Z3208⟩,⟨⟨Z821,(R Z4863 u8 8),Z821,Z821⟩,⟨Z1650,Z6702,Z1650,Z1650⟩,⟨(R (R Z2590 u82 82) u116 116),Z7686,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3384⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),Z3746,(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨Z1158,Z5325,Z1158,Z1158⟩,⟨(R u37 Z1969 37),(R Z7060 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z565,Z4224,Z565,Z565⟩,⟨(R u91 Z1388 91),Z5796,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2262 108),Z7337,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z732,Z4648,Z732,Z732⟩,⟨Z1540,Z6484,Z1540,Z1540⟩,⟨Z2431,(R Z7463 u104 104),Z2431,Z2431⟩,Z3262⟩,⟨⟨(R u18 Z905 18),Z5065,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨Z1726,Z6770,Z1726,Z1726⟩,⟨Z2646,(R Z7711 u104 104),Z2646,Z2646⟩,Z3449⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28601 ok28601)
