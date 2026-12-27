import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s40833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 1062970465587003428) (lf 57349)) (node (lf 1342130966160048162) (lf 1035951072684589152) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8486466157489704943750) (lf 8265105209906579554348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040425) (lf 122052099571763) (lf 6913040425) (lf 6913040425))) (node (node (lf 110512261177481) (lf 3440961) (lf 8781641074365243818044) (lf 110512261177481)) (node (lf 97318390276241) (lf 1144008873016803372) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 9372081013107238862932) (lf 1744981) (lf 1744981)) (node (lf 1056879) (lf 6936768480020026228744) (lf 1056879) (lf 1056879))) (node (node (lf 10268893319) (lf 3506553) (lf 10268893319) (lf 10268893319)) (node (lf 16711622809) (lf 9371702679952213475356) (lf 16711622809) (lf 16711622809)) (node (lf 6241869907) (lf 1062926485860220940) (lf 6241869907) (lf 6241869907)) (node (lf 2089207) (lf 1152998479011020812) (lf 2089207) (lf 2089207))) (node (node (lf 4362330141) (lf 1144021519011135528) (lf 4362330141) (lf 4362330141)) (node (lf 8523341883) (lf 9371846796239801221150) (lf 8523341883) (lf 8523341883)) (node (lf 70925010329681) (lf 999897535378866224) (lf 70925010329681) (lf 70925010329681)) (node (lf 2089087) (lf 7305757414586021543962) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335431) (lf 3162395) (lf 9445579739234849751088) (lf 1335431)) (node (lf 26941055082509) (lf 774702708455473176) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514207752328) (lf 9298194936729743179822) (lf 110514207752328) (lf 110514207752328)) (node (lf 1925227) (lf 1112518865097424988) (lf 1925227) (lf 1925227))) (node (node (lf 918820095555379332) (lf 3244363) (lf 1062957271447371844) (lf 918820095555379332)) (node (lf 1466515) (lf 1135012668878323776) (lf 1466515) (lf 1466515)) (node (lf 1810645) (lf 1112473779482869768) (lf 1810645) (lf 1810645)) (node (lf 958547) (lf 9445579717244617195528) (lf 958547) (lf 958547))) (node (node (lf 12416393353) (lf 107212853870620) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 9371729701549977747484) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1112497969947000858) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 9445579719443640451084) (lf 8255135803) (lf 8255135803))) (node (node (lf 303139) (lf 878307492533633076) (lf 303139) (lf 303139)) (node (lf 4362575929) (lf 7822203205952626606120) (lf 4362575929) (lf 4362575929)) (node (lf 15504023779) (lf 135802303152188) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 990876586591518746) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1155205) (lf 3326245) (lf 1062946276331094064) (lf 1155205)) (node (lf 1062952877965025420) (lf 774706006990356510) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925339) (lf 9298113878533520130106) (lf 1925339) (lf 1925339)) (node (lf 8389500973) (lf 5682227753418909384712) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731940489) (lf 3424599) (lf 1071965570347958342) (lf 9731940489)) (node (lf 1515687) (lf 1144037460319125600) (lf 1515687) (lf 1515687)) (node (lf 14430134471) (lf 1112510063367127048) (lf 14430134471) (lf 14430134471)) (node (lf 2056371) (lf 1062924286098538504) (lf 2056371) (lf 2056371))) (node (node (lf 1946378253) (lf 1035935126880305176) (lf 1946378253) (lf 1946378253)) (node (lf 68723570810925) (lf 8486403079600620503068) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265136760400524181660) (lf 135802839924772) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889361469) (lf 1062926485121794060) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 3154452519) (lf 900827140743299136) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231119024) (lf 9150485872852442087464) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 107760126132292) (lf 7852564549) (lf 7852564549)) (node (lf 70926889394241) (lf 990888681219162148) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 8191237177614407335996) (lf 13356032135)) (node (lf 1450033) (lf 1026913083681701928) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 9298167929425630068808) (lf 14966972615) (lf 14966972615)) (node (lf 7449927727) (lf 7305604282303086018568) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537345157) (lf 3178861) (lf 1062971565098647632) (lf 10537345157)) (node (lf 8120639541) (lf 8264852999531353325596) (lf 8120639541) (lf 8120639541)) (node (lf 15101239449) (lf 1112485874379390988) (lf 15101239449) (lf 15101239449)) (node (lf 16980582645) (lf 7231817308207136849932) (lf 16980582645) (lf 16980582645))) (node (node (lf 12684861581) (lf 1144021518205829148) (lf 12684861581) (lf 12684861581)) (node (lf 106115557073053) (lf 9298185919634883772444) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202833862871) (lf 135805658841124) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224719085) (lf 891797393312612378) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 26940786647049) (lf 1135017070347386952) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 8264952087519248678956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913024071) (lf 990900781685899334) (lf 6913024071) (lf 6913024071)) (node (lf 1157564759124410560) (lf 999906875724562468) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 1071978764487606308) (lf 155655)) (node (lf 1417261) (lf 1144037463741677664) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 9150593961442522431532) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121016393) (lf 129750358917200) (lf 8121016393) (lf 8121016393))) (node (node (lf 7379454313395251101828) (lf 3195205) (lf 9445732868219250393148) (lf 7379454313395251101828)) (node (lf 797232803100295312) (lf 954862086713409588) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1531274456545771588) (lf 9372081019704308629600) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 8657952817) (lf 8117360100739585015816) (lf 8657952817) (lf 8657952817))) (node (node (lf 14429708439) (lf 3375485) (lf 14429708439) (lf 14429708439)) (node (lf 4094124059) (lf 7822194192156302082076) (lf 4094124059) (lf 4094124059)) (node (lf 8255168603) (lf 1112519959240359948) (lf 8255168603) (lf 8255168603)) (node (lf 13872528070710259515448) (lf 792710505600253964) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6510092319) (lf 900827139401121836) (lf 6510092319) (lf 6510092319)) (node (lf 12953575599) (lf 9372080983420424912926) (lf 12953575599) (lf 12953575599)) (node (lf 6510321745) (lf 1112519961656279088) (lf 6510321745) (lf 6510321745)) (node (lf 115457138711701987074490430) (lf 8781496940485470027802) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1597603) (lf 3293467) (lf 8191237171017337569328) (lf 1597603)) (node (lf 59926672416781) (lf 756690508969213980) (lf 59926672416781) (lf 59926672416781)) (node (lf 876611) (lf 7896044232040197341236) (lf 876611) (lf 876611)) (node (lf 909419) (lf 1153042459476590643) (lf 909419) (lf 909419))) (node (node (lf 10671497351) (lf 3178833) (lf 8707854102468317904964) (lf 10671497351)) (node (lf 11363716799950764785700) (lf 1035937875122503752) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 134705007206597) (lf 792708304630841352) (lf 134705007206597) (lf 134705007206597)) (node (lf 679987) (lf 8191237149027105013768) (lf 679987) (lf 679987))) (node (node (lf 10404224882845128286226) (lf 107215269789760) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311931) (lf 7084387479601361141788) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 990876586591281178) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980598971) (lf 8191237151226128269324) (lf 16980598971) (lf 16980598971))) (node (node (lf 55528088969251) (lf 1026927929504596020) (lf 55528088969251) (lf 55528088969251)) (node (lf 8657575985) (lf 7084360464600666636328) (lf 8657575985) (lf 8657575985)) (node (lf 15504007331) (lf 999902483382517820) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841377) (lf 1153006175592775706) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1543577607) (lf 3309867) (lf 8707854091473201627184) (lf 1543577607)) (node (lf 7449485359) (lf 963857191340261406) (lf 7449485359) (lf 7449485359)) (node (lf 13758931085) (lf 9298059838636526469184) (lf 13758931085) (lf 13758931085)) (node (lf 130307900350637) (lf 7231754255613330292744) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 96766755176584) (lf 3195229) (lf 8781641079862801956934) (lf 96766755176584)) (node (lf 1466535) (lf 7084252369413516525592) (lf 1466535) (lf 1466535)) (node (lf 9076798001593970114710) (lf 1112518859460280328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 8707854069482969071624) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237069837) (lf 878294296783290396) (lf 51129237069837) (lf 51129237069837)) (node (lf 95509714816837451367415836) (lf 8412670146501176623132) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9298167940976408625308) (lf 16576544804) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 114852675792889672658419804) (lf 8707854071681992327180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11342766215) (lf 1008913531800387648) (lf 11342766215) (lf 11342766215)) (node (lf 811075) (lf 8486457129393218813992) (lf 811075) (lf 811075)) (node (lf 59930162274341) (lf 999906875724562483) (lf 59930162274341) (lf 59930162274341)) (node (lf 8657838145) (lf 1153018270220419108) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9740205143286557491204) (lf 3424567) (lf 891816085681651772) (lf 9740205143286557491204)) (node (lf 4362477615) (lf 783720902826508332) (lf 4362477615) (lf 4362477615)) (node (lf 1827023) (lf 9298185943824139583560) (lf 1827023) (lf 1827023)) (node (lf 140203773485287) (lf 8707556831907562078216) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14295670937) (lf 3285391) (lf 1153051255569743952) (lf 14295670937)) (node (lf 3825541145) (lf 6420223628153316507676) (lf 3825541145) (lf 3825541145)) (node (lf 16711950537) (lf 1112496869495832588) (lf 16711950537) (lf 16711950537)) (node (lf 16980549861) (lf 8707556834106585333772) (lf 16980549861) (lf 16980549861))) (node (node (lf 990895282651873420) (lf 1116999920575774750) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100905971885) (lf 9298275991627431346204) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202699612319) (lf 1112492473865175088) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224653501) (lf 1071941381091786778) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3288670217) (lf 1008922877850550356) (lf 3288670217) (lf 3288670217)) (node (lf 1630279) (lf 8265006130714777223212) (lf 1630279) (lf 1630279)) (node (lf 61029808365639) (lf 1062958370958917683) (lf 61029808365639) (lf 61029808365639)) (node (lf 1157563659344150720) (lf 108857020432420) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 548883) (lf 3260685) (lf 1153052355081388068) (lf 548883)) (node (lf 7315267629) (lf 1144039662764933220) (lf 7315267629) (lf 7315267629)) (node (lf 5436416069) (lf 9298185928430976794668) (lf 5436416069) (lf 5436416069)) (node (lf 8121000009) (lf 135805658841168) (lf 8121000009) (lf 8121000009))) (node (node (lf 147337511018500) (lf 3342661) (lf 891820483728162884) (lf 147337511018500)) (node (lf 1466419) (lf 864793392700719162) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 9372081032898448162936) (lf 14832804051) (lf 14832804051)) (node (lf 8657936465) (lf 9445525674049088651272) (lf 8657936465) (lf 8657936465))) (node (node (lf 3825410057) (lf 3506557) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550665754) (lf 9150359765465805717532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846135515) (lf 98416625745946) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284664) (lf 8781442889593360089100) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6510092313) (lf 1135014320024813612) (lf 6510092313) (lf 6510092313)) (node (lf 12819325087) (lf 7379472340983537303592) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490653) (lf 1153057306105086000) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887647) (lf 8191237158922709663770) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483101701) (lf 3211553) (lf 891809488611885104) (lf 2483101701)) (node (lf 59927477723149) (lf 864776900026302492) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679555) (lf 8265006135112823734324) (lf 1679555) (lf 1679555)) (node (lf 15906726115) (lf 1062971569863491678) (lf 15906726115) (lf 15906726115))) (node (node (lf 13892968593) (lf 3342673) (lf 8781650085962545086532) (lf 13892968593)) (node (lf 1098981675520925874) (lf 1008922874427998292) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1761367) (lf 846775145363636232) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 891787498379329544) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 126456924602470) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064438813) (lf 9150422815860589019164) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441811996) (lf 1071941381091909658) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846250171) (lf 891789697402585100) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528894341157) (lf 878307492936286266) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744817) (lf 7822257249148155150376) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778806341) (lf 1112518862949941308) (lf 6778806341) (lf 6778806341)) (node (lf 8658083937) (lf 9445723842328297963546) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 8781650074967428808752) (lf 4765048839)) (node (lf 11879702695) (lf 1144001176435408926) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097415308) (lf 9371954901322555981888) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135037413930598572) (lf 8190984947447971807240) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10109185075051814371347) (lf 3162463) (lf 9445732873716808532038) (lf 10109185075051814371347)) (node (lf 2023615) (lf 6862999526919656341528) (lf 2023615) (lf 2023615)) (node (lf 15101255881) (lf 1152996279987888136) (lf 15101255881) (lf 15101255881)) (node (lf 8121131093) (lf 8781650052977196253192) (lf 8121131093) (lf 8121131093))) (node (node (lf 6241624093) (lf 878304192388087836) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472891) (lf 8265105201110486532124) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701855) (lf 122057803939876) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852565098911132447113276) (lf 8781650055176219508748) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11745419399) (lf 1135014321366990912) (lf 11745419399) (lf 11745419399)) (node (lf 1859779) (lf 8412679160297501147176) (lf 1859779) (lf 1859779)) (node (lf 1099008066820260036) (lf 1071964470836232243) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304358969569) (lf 990895278289027108) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 9740205152083657170948) (lf 3522875) (lf 9445624781828193304636) (lf 9740205152083657170948)) (node (lf 11215908654132681343016) (lf 900814493138354220) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1513262256791076936) (lf 9298276015816687157320) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1144045712696983726) (lf 882780298319003656) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954862087250788484) (lf 3424627) (lf 9445732885811436437596) (lf 954862087250788484)) (node (lf 12416622761) (lf 7379454319987958022172) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253227720) (lf 98415686582284) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16443547829) (lf 846753699786424332) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551960982613777399830) (lf 878300894658461736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298010295745849426076) (lf 9150341752166807830558) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371954918371161194654) (lf 1112497971423395888) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104664395965) (lf 7305703371390492999706) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 101166882300070) (lf 1135023667417153620) (lf 101166882300070) (lf 101166882300070)) (node (lf 98531217785703672605851654) (lf 8412616112101741101100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846534) (lf 1071965574978715718) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3252619) (lf 1071965570347876388) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3522835) (lf 8117414165925346115632) (lf 1204357)) (node (lf 4094009357) (lf 1135043458626453624) (lf 4094009357) (lf 4094009357)) (node (lf 13490512069) (lf 7084360467899201519662) (lf 13490512069) (lf 13490512069)) (node (lf 991273) (lf 140754065293392) (lf 991273) (lf 991273))) (node (node (lf 112710479126669) (lf 3293511) (lf 8781541999571487998020) (lf 112710479126669)) (node (lf 417811) (lf 1116994971833925690) (lf 417811) (lf 417811)) (node (lf 14832804051) (lf 806221308240166920) (lf 14832804051) (lf 14832804051)) (node (lf 1056817) (lf 8117414143935113560072) (lf 1056817) (lf 1056817))) (node (node (lf 10268893321) (lf 3408255) (lf 10268893321) (lf 10268893321)) (node (lf 1126004373065261234) (lf 7379481341585722294300) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967070875) (lf 846775146571595802) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 8117414146134136815628) (lf 8389615675) (lf 8389615675))) (node (node (lf 1297089473536049180) (lf 1116999921649516590) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 17114325151) (lf 9150359772062875484200) (lf 17114325151) (lf 17114325151)) (node (lf 6913040483) (lf 1112497972228702268) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106334) (lf 891797393983979546) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 8781541988576371720240) (lf 4630814725)) (node (lf 130304812884109) (lf 1008892088102420508) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794255) (lf 8265006138411358617658) (lf 1794255) (lf 1794255)) (node (lf 1126030764565946594) (lf 1112519964743286878) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 113260302041222) (lf 3490133) (lf 9445804930211334963268) (lf 113260302041222)) (node (lf 417815) (lf 1144031962760986710) (lf 417815) (lf 417815)) (node (lf 12618104419007622332438) (lf 74772159815688) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023651) (lf 8781541966586139164680) (lf 2023651) (lf 2023651))) (node (node (lf 981886983952629915) (lf 878307490654584856) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738221977629) (lf 9298023790048298139676) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218709) (lf 98418102239268) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727732019293) (lf 8781541968785162420236) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88255274414891845003001860) (lf 1026927929907249210) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197695665) (lf 8265006128515753967656) (lf 141300197695665) (lf 141300197695665)) (node (lf 55531981545509) (lf 891820490371940420) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926889590881) (lf 846773490995822628) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1237127) (lf 3309873) (lf 9445804919216218685488) (lf 1237127)) (node (lf 16040468655) (lf 864783497096069160) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 8412670170690432434248) (lf 7449747535) (lf 7449747535)) (node (lf 1135037413527748780) (lf 693629111821877256) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161240211) (lf 3342687) (lf 999920069864292432) (lf 14161240211)) (node (lf 1515577) (lf 6198817663272125448220) (lf 1515577) (lf 1515577)) (node (lf 14430052505) (lf 1112473779751305228) (lf 14430052505) (lf 14430052505)) (node (lf 8389566517) (lf 9445804897225986129928) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832345243) (lf 1008913529384468508) (lf 14832345243) (lf 14832345243)) (node (lf 139100906021021) (lf 9150593952646429409308) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424664186910) (lf 129750358917156) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 141304224768189) (lf 9445804899425009385484) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1384489) (lf 1008916280780783688) (lf 1384489) (lf 1384489)) (node (lf 11953940559313576148996) (lf 9150620980841263448104) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099008066820260036) (lf 1153057307447263300) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304224751809) (lf 1153024867290284068) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 110510650499205) (lf 3309885) (lf 1071960072789819452) (lf 110510650499205)) (node (lf 106114751783081) (lf 1026915282704957484) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698586323) (lf 9298185950421209350228) (lf 14698586323) (lf 14698586323)) (node (lf 9372022478413690945710) (lf 999873890375467016) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5838675991) (lf 3375481) (lf 9445795937305731367006) (lf 5838675991)) (node (lf 12953526425) (lf 8412471988117571960860) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867253129368) (lf 1112510063635562508) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1040503) (lf 990868890009763852) (lf 1040503) (lf 1040503))) (node (node (lf 14966579351) (lf 1026927928699289640) (lf 14966579351) (lf 14966579351)) (node (lf 4362592287) (lf 8264925058224903012382) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 990888681219186736) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345000124) (lf 8707655920994969059354) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101166882300040) (lf 1117010368419266646) (lf 101166882300040) (lf 101166882300040)) (node (lf 8486466157489772093634) (lf 8265096202707324796972) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870067985174806694) (lf 120952453726259) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3358983) (lf 129749620490276) (lf 3358983) (lf 3358983)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 1071977664975962148) (lf 155653)) (node (lf 1342130966965370924) (lf 1117015865977405536) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1646665) (lf 8412679162496524402732) (lf 1646665) (lf 1646665)) (node (lf 991335) (lf 122057803939920) (lf 991335) (lf 991335))) (node (node (lf 110512261243017) (lf 3522881) (lf 9445723861019995635772) (lf 110512261243017)) (node (lf 106114751766673) (lf 837768496401563700) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995625029) (lf 9298185957018279116896) (lf 51132995625029) (lf 51132995625029)) (node (lf 909393) (lf 7231916385199915925512) (lf 909393) (lf 909393))) (node (node (lf 14429659287) (lf 3539321) (lf 14429659287) (lf 14429659287)) (node (lf 9150449853405299277976) (lf 6862963500321660567580) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8255152219) (lf 1112518859728715788) (lf 8255152219) (lf 8255152219)) (node (lf 2023655) (lf 6936768482219049484300) (lf 2023655) (lf 2023655))) (node (node (lf 6509813789) (lf 878300894926897196) (lf 6509813789) (lf 6509813789)) (node (lf 4228243487) (lf 9150539910550412492830) (lf 4228243487) (lf 4228243487)) (node (lf 6510338129) (lf 1062947930162167856) (lf 6510338129) (lf 6510338129)) (node (lf 70927023726687) (lf 846761397710192666) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597575) (lf 3195163) (lf 7305793455477668479024) (lf 1597575)) (node (lf 59926672416805) (lf 810731505474502680) (lf 59926672416805) (lf 59926672416805)) (node (lf 745551) (lf 9298276001523035996206) (lf 745551) (lf 745551)) (node (lf 7449976939) (lf 1071977664975962163) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891648401540) (lf 3260747) (lf 1071964470836330564) (lf 918828891648401540)) (node (lf 1482805) (lf 1144019868133081152) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 74770213535752) (lf 16443416773) (lf 16443416773)) (node (lf 958515) (lf 7305793433487435923464) (lf 958515) (lf 958515))) (node (node (lf 1269787) (lf 107213659177000) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 8264952078723155656732) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 84667764465690) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114833147) (lf 7305793435686459179020) (lf 17114833147) (lf 17114833147))) (node (node (lf 811043) (lf 900827139937992756) (lf 811043) (lf 811043)) (node (lf 4362575921) (lf 9150368779262130241576) (lf 4362575921) (lf 4362575921)) (node (lf 15772459235) (lf 990895278289027123) (lf 15772459235) (lf 15772459235)) (node (lf 2105473) (lf 999883785980477466) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221601413) (lf 3162411) (lf 1071953475720052784) (lf 13221601413)) (node (lf 129754989961356) (lf 810734804009386014) (lf 129754989961356) (lf 129754989961356)) (node (lf 1053962173398220994) (lf 9150593969139103825978) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 68726792429613) (lf 630578717038575624) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11879456909) (lf 3490135) (lf 1153030364848586822) (lf 11879456909)) (node (lf 1515671) (lf 1135032460087623780) (lf 1515671) (lf 1515671)) (node (lf 14967038151) (lf 999873890375589896) (lf 14967038151) (lf 14967038151)) (node (lf 1859795) (lf 1071931485487497224) (lf 1859795) (lf 1859795))) (node (node (lf 4093878299) (lf 1116999920173121560) (lf 4093878299) (lf 4093878299)) (node (lf 68723570810909) (lf 9150485866255372320796) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344028) (lf 5369126948) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727329366109) (lf 1071933684510752780) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6912598055) (lf 954870336271843392) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620096901296) (lf 9298059825442386935848) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564517) (lf 135802840023108) (lf 7852564517) (lf 7852564517)) (node (lf 8658034785) (lf 999895880608120868) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1122313) (lf 3522869) (lf 8707746011679214305340) (lf 1122313)) (node (lf 3288719405) (lf 1035920282936459304) (lf 3288719405) (lf 3288719405)) (node (lf 16040714439) (lf 9371954905720602493000) (lf 16040714439) (lf 16040714439)) (node (lf 8523735087) (lf 693629114774667272) (lf 8523735087) (lf 8523735087))) (node (node (lf 12147990681) (lf 3244397) (lf 1071978764487606352) (lf 12147990681)) (node (lf 4362543145) (lf 9150296715071022415900) (lf 4362543145) (lf 4362543145)) (node (lf 16711852233) (lf 846775145632071692) (lf 16711852233) (lf 16711852233)) (node (lf 16712114405) (lf 7305604284502109274124) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832345229) (lf 900827138461597726) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472877) (lf 9150620974244193681436) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202833862863) (lf 846773490995847216) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224719069) (lf 84667764342810) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3288670245) (lf 1144024264971190339) (lf 3288670245) (lf 3288670245)) (node (lf 8412634141899923931268) (lf 7084387488397454164012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 1112510067527876678) (lf 7449927751) (lf 7449927751)) (node (lf 9482770506747171569856) (lf 1062957271447273508) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 286727) (lf 3178765) (lf 1153043558988234788) (lf 286727)) (node (lf 3288703013) (lf 1035953271707844708) (lf 3288703013) (lf 3288703013)) (node (lf 5436416071) (lf 9298167914032467279916) (lf 5436416071) (lf 5436416071)) (node (lf 991333) (lf 135805524607056) (lf 991333) (lf 991333))) (node (node (lf 7379454317793297612932) (lf 3227973) (lf 8781713131959281877052) (lf 7379454317793297612932)) (node (lf 864788446912544912) (lf 1008905282241953844) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531287651155091538) (lf 9150621013826612281444) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1056877) (lf 8191147077034557440008) (lf 1056877) (lf 1056877))) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 67624059232283) (lf 8264916049926136627228) (lf 67624059232283) (lf 67624059232283)) (node (lf 6376087579) (lf 1153019920293822476) (lf 6376087579) (lf 6376087579)) (node (lf 17249018101) (lf 8117360102938608271372) (lf 17249018101) (lf 17249018101))) (node (node (lf 4362313753) (lf 954870334929666092) (lf 4362313753) (lf 4362313753)) (node (lf 12953575583) (lf 6641602578033813061672) (lf 12953575583) (lf 12953575583)) (node (lf 8657838173) (lf 1153018270220443696) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985967) (lf 9445579727140221845530) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 873787397950718084) (lf 3326235) (lf 8707746005082144538672) (lf 873787397950718084)) (node (lf 33538124849165) (lf 774704907478728732) (lf 33538124849165) (lf 33538124849165)) (node (lf 876635) (lf 8264979113515059462196) (lf 876635) (lf 876635)) (node (lf 876643) (lf 1153042462899437660) (lf 876643) (lf 876643))) (node (node (lf 11745239175) (lf 3211601) (lf 8781641078763290329156) (lf 11745239175)) (node (lf 12685090997) (lf 1117002668415320136) (lf 12685090997) (lf 12685090997)) (node (lf 14832804037) (lf 806241099449761800) (lf 14832804037) (lf 14832804037)) (node (lf 111830139851395718072385586) (lf 8707745983091911983112) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404368998033204142098) (lf 109964250185800) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064504365) (lf 7379535384781250838556) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839366271999406669852) (lf 990890334647713818) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816747) (lf 8707745985290935238668) (lf 17114816747) (lf 17114816747))) (node (node (lf 29140078370853) (lf 1116999922052169780) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788228421268288241712) (lf 7379508369780556333096) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15772442787) (lf 1062952873400696883) (lf 15772442787) (lf 15772442787)) (node (lf 8658083961) (lf 8191345245313766752282) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 2617319431) (lf 3326251) (lf 8781641067768174051376) (lf 2617319431)) (node (lf 7449468967) (lf 1008893187614048286) (lf 7449468967) (lf 7449468967)) (node (lf 15906611405) (lf 9371846814931498893376) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639725) (lf 7305541231908302716936) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 3277149) (lf 9445723866517553774662) (lf 1204243)) (node (lf 1466519) (lf 8264843990133075312664) (lf 1466519) (lf 1466519)) (node (lf 15101255893) (lf 1071931485487259656) (lf 15101255893) (lf 15101255893)) (node (lf 2007157) (lf 8781641045777941495816) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569883) (lf 878296495806578716) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187765) (lf 8486457122796149047324) (lf 106115557187765) (lf 106115557187765)) (node (lf 1826911) (lf 120952453488676) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 8781641047976964751372) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15503532199) (lf 1026927930309902400) (lf 15503532199) (lf 15503532199)) (node (lf 1614019) (lf 9150539916047970631720) (lf 1614019) (lf 1614019)) (node (lf 64328208785445) (lf 999906881429028932) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304359002361) (lf 882808885621522468) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 9740205152082650513412) (lf 3522871) (lf 8117459208518689669180) (lf 9740205152082650513412)) (node (lf 3288703017) (lf 810742500590780460) (lf 3288703017) (lf 3288703017)) (node (lf 1958095) (lf 9371972920119112007752) (lf 1958095) (lf 1958095)) (node (lf 140203773485231) (lf 8781343808202534502408) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 810733705035399300) (lf 3482023) (lf 1153052355081388112) (lf 810733705035399300)) (node (lf 8120639529) (lf 6641584557038233780252) (lf 8120639529) (lf 8120639529)) (node (lf 15101141145) (lf 891811141905858572) (lf 15101141145) (lf 15101141145)) (node (lf 16980549845) (lf 8781343810401557757964) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302559) (lf 1144021518340046878) (lf 1302559) (lf 1302559)) (node (lf 139100905906333) (lf 9372062967922403770396) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202699579551) (lf 882803945067020336) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224522429) (lf 1153006175592415258) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 97318121824393) (lf 1026937276360065108) (lf 97318121824393) (lf 97318121824393)) (node (lf 56630687899719) (lf 9150449846254446313516) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 1062958375723958342) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162371) (lf 990900775847247908) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548899) (lf 3293453) (lf 7231970450385677025328) (lf 548899)) (node (lf 4094009381) (lf 1117019164512288870) (lf 4094009381) (lf 4094009381)) (node (lf 44535120437257) (lf 9372062976718496792620) (lf 44535120437257) (lf 44535120437257)) (node (lf 8120999977) (lf 140746078945331) (lf 8120999977) (lf 8120999977))) (node (node (lf 147337511141389) (lf 3162439) (lf 8117459212916736180292) (lf 147337511141389)) (node (lf 434227) (lf 900822189719748666) (lf 434227) (lf 434227)) (node (lf 14295916741) (lf 98416626425882) (lf 14295916741) (lf 14295916741)) (node (lf 8657936433) (lf 7231970428395444469768) (lf 8657936433) (lf 8657936433))) (node (node (lf 1261038683667218440) (lf 3539325) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 105016045559963) (lf 9297933718055750565916) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853147) (lf 792718200235491354) (lf 14832853147) (lf 14832853147)) (node (lf 2056315) (lf 9445525676248111906828) (lf 2056315) (lf 2056315))) (node (node (lf 1297071879068287000) (lf 878307492130979886) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 17114325179) (lf 7822194198753371848744) (lf 17114325179) (lf 17114325179)) (node (lf 17248821471) (lf 882808893070671932) (lf 17248821471) (lf 17248821471)) (node (lf 141304358887615) (lf 8707745992987516633114) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630585349) (lf 3244321) (lf 8117459201921619902512) (lf 4630585349)) (node (lf 103915728511117) (lf 900805697045331996) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794253) (lf 9298023803242437673012) (lf 1794253) (lf 1794253)) (node (lf 16846266603) (lf 1062971565836959838) (lf 16846266603) (lf 16846266603))) (node (node (lf 11745353863) (lf 3375445) (lf 9445732872617296904260) (lf 11745353863)) (node (lf 466995) (lf 1026937272937513044) (lf 466995) (lf 466995)) (node (lf 52232641470535) (lf 882803942382665736) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 8117459179931387346952) (lf 2007251) (lf 2007251))) (node (node (lf 120407194837147) (lf 136352529252472) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570860077) (lf 8265006121918684200988) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890977949) (lf 1071955127940530202) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846119099) (lf 8117459182130410602508) (lf 16846119099) (lf 16846119099))) (node (node (lf 88253503491431971867082756) (lf 900827140340645946) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557171377) (lf 9150422822457658785832) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806309) (lf 1071960072789655603) (lf 6778806309) (lf 6778806309)) (node (lf 8658083905) (lf 8707863086577828479002) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 9666409167489918369799) (lf 3178801) (lf 9445732861622180626480) (lf 9666409167489918369799)) (node (lf 131403519221927) (lf 774711504548495400) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 9298276011418640646208) (lf 1695823) (lf 1695823)) (node (lf 1067481769849749676) (lf 8707493781512778776584) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237139) (lf 3211615) (lf 8781713137456840015942) (lf 1237139)) (node (lf 1368215) (lf 9150395792063801491480) (lf 1368215) (lf 1368215)) (node (lf 16711950551) (lf 1153019920025387016) (lf 16711950551) (lf 16711950551)) (node (lf 8121131061) (lf 9445732839631948070920) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569869) (lf 878307490923020316) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021045) (lf 9150548916650155622428) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418591) (lf 122053777408036) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792886373586534460) (lf 9445732841830971326476) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15503581351) (lf 1144021520621748288) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 9298167911833444024360) (lf 1613893) (lf 1613893)) (node (lf 134156258156770) (lf 1071964475467087940) (lf 134156258156770) (lf 134156258156770)) (node (lf 141304358969537) (lf 999902477677985828) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 84122371432583) (lf 3178813) (lf 990895278289190972) (lf 84122371432583)) (node (lf 97318524526761) (lf 954857688666898476) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167571) (lf 9372081006510169096264) (lf 5839167571) (lf 5839167571)) (node (lf 1076488969238724782) (lf 891787497707962376) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954862087519223940) (lf 3506547) (lf 8781713149551467921500) (lf 954862087519223940)) (node (lf 12416622745) (lf 7822176177757792567324) (lf 12416622745) (lf 12416622745)) (node (lf 1008923978503880856) (lf 76973800554508) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443416757) (lf 882782497342259212) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671579287) (lf 878307491728326696) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808193998979228) (lf 7895981169550786134046) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918371161129118) (lf 96762392371248) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104127525053) (lf 792718202181648410) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 96768366002312) (lf 1144030866671910996) (lf 96768366002312) (lf 96768366002312)) (node (lf 127008023060679) (lf 8486403088396713525292) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846502) (lf 1112519963132674118) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3318163) (lf 1153030364848504868) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 8191201142220318539824) (lf 1335429)) (node (lf 7315365933) (lf 1144050657881211000) (lf 7315365933) (lf 7315365933)) (node (lf 110514274869385) (lf 9371846805035894243374) (lf 110514274869385) (lf 110514274869385)) (node (lf 598057) (lf 999920069864292403) (lf 598057) (lf 598057))) (node (node (lf 95118293049477) (lf 3342663) (lf 9445624786226239815748) (lf 95118293049477)) (node (lf 1482931) (lf 1135009370343440442) (lf 1482931) (lf 1482931)) (node (lf 14295916741) (lf 1112466082901360648) (lf 14295916741) (lf 14295916741)) (node (lf 663601) (lf 8191201120230085984264) (lf 663601) (lf 663601))) (node (node (lf 12416393353) (lf 3441023) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029082) (lf 8264925057125391384604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569883) (lf 882803943590625306) (lf 14698569883) (lf 14698569883)) (node (lf 8523833451) (lf 8191201122429109239820) (lf 8523833451) (lf 8523833451))) (node (node (lf 1297089473536049176) (lf 1135014320159031342) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1581121) (lf 9297933724652820332584) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 103359462211635) (lf 7181475939) (lf 7181475939)) (node (lf 9445881521099734106302) (lf 8117459189826991996954) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 9445624775231123537968) (lf 9463472261)) (node (lf 103365905588364) (lf 1026906486611935260) (lf 103365905588364) (lf 103365905588364)) (node (lf 1925327) (lf 8412616119798322495546) (lf 1925327) (lf 1925327)) (node (lf 1941613) (lf 1071986465699643500) (lf 1941613) (lf 1941613))) (node (node (lf 113261375783046) (lf 3539285) (lf 990900775847329862) (lf 113261375783046)) (node (lf 93696104730989123072213014) (lf 1026943870007279712) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248573974) (lf 98415418146824) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023603) (lf 9445624753240890982408) (lf 2023603) (lf 2023603))) (node (node (lf 981886983818403986) (lf 900827138058944536) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723839311925) (lf 7822320292945868685340) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218701) (lf 135801497583652) (lf 139103322218701) (lf 139103322218701)) (node (lf 68727731888189) (lf 9445624755439914237964) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 88255274414894044026257412) (lf 1116999922454822970) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 9298023796645367906344) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852630117) (lf 1112497972765573188) (lf 7852630117) (lf 7852630117)) (node (lf 70926889590849) (lf 882802288551657508) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1368199) (lf 3375413) (lf 7305793462074738245692) (lf 1368199)) (node (lf 16040452263) (lf 900812294115098664) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 9298113886230101524552) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 6493947543058389352456) (lf 1957999) (lf 1957999))) (node (node (lf 10537345171) (lf 3514795) (lf 1062970465587003472) (lf 10537345171)) (node (lf 4362543157) (lf 6346391615862070296604) (lf 4362543157) (lf 4362543157)) (node (lf 16711868569) (lf 98415686221836) (lf 16711868569) (lf 16711868569)) (node (lf 7852564565) (lf 693631310845132812) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914386186381) (lf 1026927927893983260) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138605) (lf 9298167905236374257692) (lf 106115557138605) (lf 106115557138605)) (node (lf 105785658228184424664121374) (lf 135805524607012) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067180253) (lf 792718200034066458) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 22542605918217) (lf 1026930679290298440) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940565910645915652) (lf 9298194933431208296488) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 134156258156740) (lf 108857020432435) (lf 134156258156740) (lf 134156258156740)) (node (lf 141304224555201) (lf 891820483057057828) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 110512261111941) (lf 3350935) (lf 1153024867290447932) (lf 110512261111941)) (node (lf 97318524493969) (lf 1035922481959714860) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698602707) (lf 9150621005030519259220) (lf 14698602707) (lf 14698602707)) (node (lf 909421) (lf 1062924286098178056) (lf 909421) (lf 909421))) (node (node (lf 5838659603) (lf 3408249) (lf 9445804944504986124382) (lf 5838659603)) (node (lf 16711688377) (lf 8486258964412544385052) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867118911640) (lf 999897532962947084) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 974951) (lf 999876089398722572) (lf 974951) (lf 974951))) (node (node (lf 14966841503) (lf 1035935127954047016) (lf 14966841503) (lf 14966841503)) (node (lf 8523358271) (lf 9297942726354516951070) (lf 8523358271) (lf 8523358271)) (node (lf 53332690051153) (lf 990890336124108848) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513899808129212) (lf 8781442897289941483546) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3959808045) (lf 1135024766928781398) (lf 3959808045) (lf 3959808045)) (node (lf 7896134315035445444742) (lf 8412670155297269645356) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 843877) (lf 120958292295760) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 130849266335780) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3260681) (lf 1153042459476590628) (lf 286725)) (node (lf 1342130966965354530) (lf 1135030264486920288) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 44535120453701) (lf 9371909854331165917228) (lf 44535120453701) (lf 44535120453701)) (node (lf 843849) (lf 129749620490291) (lf 843849) (lf 843849))) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 8707863105269526151228) (lf 6198790635083801870468)) (node (lf 106114751733905) (lf 864790094165835828) (lf 106114751733905) (lf 106114751733905)) (node (lf 64327672045637) (lf 9298276029010826690656) (lf 64327672045637) (lf 64327672045637)) (node (lf 909361) (lf 7305703361494888349704) (lf 909361) (lf 909361))) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 7084324429206577840156) (lf 1531963) (lf 1531963)) (node (lf 6241869851) (lf 1071955127001006092) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 7231916387398939181068) (lf 2023639) (lf 2023639))) (node (node (lf 4362330137) (lf 878304193461829676) (lf 4362330137) (lf 4362330137)) (node (lf 8523341871) (lf 9298113863140357341214) (lf 8523341871) (lf 8523341871)) (node (lf 8657838175) (lf 1112518862144634928) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634747966) (lf 8117414153830718210074) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335443) (lf 3244315) (lf 882802289357127728) (lf 1335443)) (node (lf 33538393350157) (lf 1008889889079164952) (lf 33538393350157) (lf 33538393350157)) (node (lf 876623) (lf 9372080992216517935150) (lf 876623) (lf 876623)) (node (lf 893035) (lf 1071977669606621276) (lf 893035) (lf 893035))) (node (node (lf 918828892453732493) (lf 3293515) (lf 1153029265336959044) (lf 918828892453732493)) (node (lf 93091568025198314593337380) (lf 1008916277358231624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1745093) (lf 98415417786376) (lf 1745093) (lf 1745093)) (node (lf 1007699) (lf 882780299124572168) (lf 1007699) (lf 1007699))) (node (node (lf 32437673631771) (lf 107213927612460) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026797) (lf 8412526031313100505116) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 98416626106394) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599019) (lf 882782498147827724) (lf 16980599019) (lf 16980599019))) (node (node (lf 15235080355) (lf 954870335466537012) (lf 15235080355) (lf 15235080355)) (node (lf 8657575997) (lf 9297942731852075089960) (lf 8657575997) (lf 8657575997)) (node (lf 15369789603) (lf 990895284127760444) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841401) (lf 1062934181703188506) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1613957) (lf 3244331) (lf 1153018270220681264) (lf 1613957)) (node (lf 1062952877965025420) (lf 864777999537930270) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14832738501) (lf 9298167921729048674362) (lf 14832738501) (lf 14832738501)) (node (lf 13429788191944845590572) (lf 6493884492663606050824) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11879456905) (lf 3539287) (lf 8191345269503022563398) (lf 11879456905)) (node (lf 2023609) (lf 1117019161089736806) (lf 2023609) (lf 2023609)) (node (lf 14967038103) (lf 999897532694511624) (lf 14967038103) (lf 14967038103)) (node (lf 1859763) (lf 1152996279988125704) (lf 1859763) (lf 1859763))) (node (node (lf 6241361947) (lf 1135014318682636312) (lf 6241361947) (lf 6241361947)) (node (lf 95507501207548606221221916) (lf 9298059818845317169180) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298167940976811278492) (lf 12013142052) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68727329235005) (lf 1152998479011381260) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11342766243) (lf 963877535526600768) (lf 11342766243) (lf 11342766243)) (node (lf 565315) (lf 9371846801737359360040) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 990899676335603763) (lf 6778560549) (lf 6778560549)) (node (lf 8658034753) (lf 1062946276330831908) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 40134925950983) (lf 3359031) (lf 8781532987974186729532) (lf 40134925950983)) (node (lf 35737416622121) (lf 1116985076229275688) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695943) (lf 8486529204579442917448) (lf 1695943) (lf 1695943)) (node (lf 69826438324327) (lf 8117261021547782684680) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14295474329) (lf 3309933) (lf 1153043558988234832) (lf 14295474329)) (node (lf 4362543129) (lf 9371657643955939688476) (lf 4362543129) (lf 4362543129)) (node (lf 14295834777) (lf 1112492471449255948) (lf 14295834777) (lf 14295834777)) (node (lf 16712114389) (lf 693631313797922828) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832607389) (lf 963877533244899358) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472861) (lf 9298194926834138529820) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202833862815) (lf 846775148047990832) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719037) (lf 990876586591158298) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2751766537) (lf 1144024269602144328) (lf 2751766537) (lf 2751766537)) (node (lf 8412670170696942895236) (lf 8264979109117012951084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 999907980940656710) (lf 7449927719) (lf 7449927719)) (node (lf 1157564759124213952) (lf 1071964470836232228) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 548871) (lf 3195149) (lf 1071986461069115428) (lf 548871)) (node (lf 4094042157) (lf 1117018065000661092) (lf 4094042157) (lf 4094042157)) (node (lf 44535120453641) (lf 9371954890327439704108) (lf 44535120453641) (lf 44535120453641)) (node (lf 827465) (lf 130849266335795) (lf 827465) (lf 827465))) (node (node (lf 1155085) (lf 3260741) (lf 9445795918614033694780) (lf 1155085)) (node (lf 864788446912512144) (lf 1116991673299042356) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1531287650685304900) (lf 9298276032309361573990) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 893009) (lf 8707655911099364409352) (lf 893009) (lf 893009))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 4228341787) (lf 8412490002516081475612) (lf 4228341787) (lf 4228341787)) (node (lf 14967087323) (lf 1153057303689166860) (lf 14967087323) (lf 14967087323)) (node (lf 16712114361) (lf 8191147079233580695564) (lf 16712114361) (lf 16712114361))) (node (node (lf 6509797401) (lf 1026927928967725100) (lf 6509797401) (lf 6509797401)) (node (lf 17114341567) (lf 6862963506918730334248) (lf 17114341567) (lf 17114341567)) (node (lf 8657838161) (lf 1153019922709741616) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985951) (lf 882790194729222170) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1089541) (lf 3440927) (lf 8781532981377116962864) (lf 1089541)) (node (lf 59927477723173) (lf 810733704497758236) (lf 59927477723173) (lf 59927477723173)) (node (lf 1486246157188972610) (lf 8412553066105004310580) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1007723) (lf 1153057309057876060) (lf 1007723) (lf 1007723))) (node (node (lf 11745353873) (lf 3244369) (lf 9445723865418042146884) (lf 11745353873)) (node (lf 16443187381) (lf 1135017066924834888) (lf 16443187381) (lf 16443187381)) (node (lf 16443482325) (lf 1112485874110955528) (lf 16443482325) (lf 16443482325)) (node (lf 2023669) (lf 8781532959386884407304) (lf 2023669) (lf 2023669))) (node (node (lf 10404369013426501156891) (lf 116561319952468) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33539064504349) (lf 8264979100320919928860) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861148) (lf 999897533902471194) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816731) (lf 8781532961585907662860) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528357437477) (lf 1135014320561684532) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691421873) (lf 7084387486198430908456) (lf 106115691421873) (lf 106115691421873)) (node (lf 8634112179769926238370) (lf 1062952878165819452) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808609) (lf 8707854079378573721626) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 9445723854422925869104) (lf 4764803079)) (node (lf 7449600047) (lf 1116979578671136798) (lf 7449600047) (lf 7449600047)) (node (lf 14832738445) (lf 9150593972437638709312) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590573) (lf 630578719991365640) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1812127763) (lf 3293533) (lf 8707863110767084290118) (lf 1812127763)) (node (lf 1564839) (lf 9371720692151699734552) (lf 1564839) (lf 1564839)) (node (lf 14430150857) (lf 1071955126732570632) (lf 14430150857) (lf 14430150857)) (node (lf 8389599349) (lf 9445723832432693313544) (lf 8389599349) (lf 8389599349))) (node (node (lf 4093878285) (lf 878297595318222876) (lf 4093878285) (lf 4093878285)) (node (lf 106115557187757) (lf 9150539909450900865052) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701911) (lf 120958292295716) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658288700) (lf 9445723834631716569100) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11745419427) (lf 1035935129564659776) (lf 11745419427) (lf 11745419427)) (node (lf 1630403) (lf 9298113868637915480104) (lf 1630403) (lf 1630403)) (node (lf 130307497681093) (lf 999906877402497092) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304359002337) (lf 891816085010481188) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 79791760605869319544422404) (lf 3359035) (lf 8191246184813662093372) (lf 79791760605869319544422404)) (node (lf 4362477613) (lf 837764098355052588) (lf 4362477613) (lf 4362477613)) (node (lf 6510223439) (lf 9150620998433449492552) (lf 6510223439) (lf 6510223439)) (node (lf 140203773452463) (lf 792708304429416456) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954848893111255172) (lf 3359091) (lf 8707863122861712195676) (lf 954848893111255172)) (node (lf 8120639513) (lf 6862945485923151052828) (lf 8120639513) (lf 8120639513)) (node (lf 16711950489) (lf 1112497969007476748) (lf 16711950489) (lf 16711950489)) (node (lf 16980549813) (lf 9445426597056309575692) (lf 16980549813) (lf 16980549813))) (node (node (lf 4228112411) (lf 878296496611885096) (lf 4228112411) (lf 4228112411)) (node (lf 9298023808194401697964) (lf 9372080982320913285148) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918371161194702) (lf 891809487940640816) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664527069) (lf 6936768489915630878746) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101716705222793) (lf 1035944475614822484) (lf 101716705222793) (lf 101716705222793)) (node (lf 98531217821735768226848834) (lf 9298023798844391161900) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 127008828350631) (lf 1062958371697426502) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195139) (lf 999907975236206628) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 9518817198302440767492) (lf 3326221) (lf 7305757426680649449520) (lf 9518817198302440767492)) (node (lf 3020201997) (lf 1135033563021803622) (lf 3020201997) (lf 3020201997)) (node (lf 4899512329) (lf 9372080991117006307372) (lf 4899512329) (lf 4899512329)) (node (lf 6778593321) (lf 140749501890640) (lf 6778593321) (lf 6778593321))) (node (node (lf 1206988891270258692) (lf 3211591) (lf 8191246189211708604484) (lf 1206988891270258692)) (node (lf 483379) (lf 1008908580776837178) (lf 483379) (lf 483379)) (node (lf 1745107) (lf 108863664611398) (lf 1745107) (lf 1745107)) (node (lf 7315529777) (lf 7305757404690416893960) (lf 7315529777) (lf 7315529777))) (node (node (lf 10268893321) (lf 3359103) (lf 10268893321) (lf 10268893321)) (node (lf 138001394393243) (lf 9371720694350722990108) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070931) (lf 806241100657721370) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 7305757406889440149516) (lf 8523849851) (lf 8523849851))) (node (node (lf 1297089471254331416) (lf 900827139535339566) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12819226783) (lf 7895981175048344272936) (lf 12819226783) (lf 12819226783)) (node (lf 17248821469) (lf 1112496872717058108) (lf 17248821469) (lf 17248821469)) (node (lf 140204578824415) (lf 8781532969282489057306) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 2483134469) (lf 3277089) (lf 8191246178216592326704) (lf 2483134469)) (node (lf 130304812916909) (lf 954848892573876252) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925325) (lf 9371846808334429126708) (lf 1925325) (lf 1925325)) (node (lf 16040943843) (lf 1071978764487606323) (lf 16040943843) (lf 16040943843))) (node (node (lf 13892968607) (lf 3391829) (lf 8781713136357328388164) (lf 13892968607)) (node (lf 516147) (lf 1135023663994601556) (lf 516147) (lf 516147)) (node (lf 52232641372183) (lf 891811141637423112) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 8191246156226359771144) (lf 2007219) (lf 2007219))) (node (node (lf 837756402579759250) (lf 138551552508028) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860061) (lf 8412580074508629049372) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 1112519960179884058) (lf 139103053766869) (lf 139103053766869)) (node (lf 9372081034554964132026) (lf 8191246158425383026700) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88255274414894044227608610) (lf 954870335869190202) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197728441) (lf 9297996775047603634216) (lf 141300197728441) (lf 141300197728441)) (node (lf 59930162520133) (lf 1071960077420576828) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023611969) (lf 8781713113267584204826) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1122439) (lf 3211569) (lf 8781713125362212110384) (lf 1122439)) (node (lf 12819243183) (lf 810740301567524904) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 9372062987713613070400) (lf 5436465223) (lf 5436465223)) (node (lf 1135037413930401964) (lf 8781280757807751200776) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1269907) (lf 3277151) (lf 9445795924111591833670) (lf 1269907)) (node (lf 2023591) (lf 8265006119719660945432) (lf 2023591) (lf 2023591)) (node (lf 15101255833) (lf 1153057303420731400) (lf 15101255833) (lf 15101255833)) (node (lf 8389566565) (lf 8781713103371979554824) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537361549) (lf 900827138327379996) (lf 10537361549) (lf 10537361549)) (node (lf 103916399599773) (lf 9371909845535072895004) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658228184424664186958) (lf 129749620252708) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224768237) (lf 8781713105571002810380) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15503515783) (lf 954873085252239432) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 8486529186987256873000) (lf 55531042054213) (lf 55531042054213)) (node (lf 129757741859012) (lf 1112519962998456388) (lf 129757741859012) (lf 129757741859012)) (node (lf 141304358772929) (lf 1062952873400696868) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 92919001325703) (lf 3244349) (lf 999902477678149692) (lf 92919001325703)) (node (lf 106114751783085) (lf 963864887921655852) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 8412724220483030745172) (lf 6107603027) (lf 6107603027)) (node (lf 1144045712696787118) (lf 74772159692808) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 954862087519273092) (lf 3539315) (lf 9445795936206219739228) (lf 954862087519273092)) (node (lf 16711622837) (lf 7895963154052764991516) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253227672) (lf 135799081926668) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9298276040562678857908) (lf 891789696731217932) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12819095707) (lf 900827139132686376) (lf 12819095707) (lf 12819095707)) (node (lf 4362592315) (lf 8264916051025648255006) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918370892693662) (lf 98418102501424) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513900345131228) (lf 8117360110635189665818) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101166412513416) (lf 1008923977362178134) (lf 101166412513416) (lf 101166412513416)) (node (lf 127007083520135) (lf 9150485875051465343020) (lf 127007083520135) (lf 127007083520135)) (node (lf 1108012517094375590) (lf 1153030368271532102) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3514795) (lf 120952453726244) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 8707709976285125509168) (lf 1597573)) (node (lf 7315234829) (lf 1144052856904466556) (lf 7315234829) (lf 7315234829)) (node (lf 13490512009) (lf 9150539919346505515054) (lf 13490512009) (lf 13490512009)) (node (lf 8120770601) (lf 999920075568562268) (lf 8120770601) (lf 8120770601))) (node (node (lf 112711552966797) (lf 3162443) (lf 990899676335702084) (lf 112711552966797)) (node (lf 1532083) (lf 1144016569598197818) (lf 1532083) (lf 1532083)) (node (lf 14832804037) (lf 693629112828510216) (lf 14832804037) (lf 14832804037)) (node (lf 8657707057) (lf 8707709954294892953608) (lf 8657707057) (lf 8657707057))) (node (node (lf 1253513) (lf 3473791) (lf 1253513) (lf 1253513)) (node (lf 1126003273486450842) (lf 9150368772665060474908) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846119067) (lf 891797393312735258) (lf 16846119067) (lf 16846119067)) (node (lf 8523833403) (lf 8707709956493916209164) (lf 8523833403) (lf 8523833403))) (node (node (lf 1297089473536032792) (lf 1144021519413788718) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362592317) (lf 6862972514117985091624) (lf 4362592317) (lf 4362592317)) (node (lf 7181492323) (lf 103366106153020) (lf 7181492323) (lf 7181492323)) (node (lf 9445881521099733975230) (lf 8707755000186771390490) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122437) (lf 3227941) (lf 990888681219424304) (lf 1122437)) (node (lf 129754989985965) (lf 1116978479159509020) (lf 129754989985965) (lf 129754989985965)) (node (lf 1794243) (lf 9371846811632964010042) (lf 1794243) (lf 1794243)) (node (lf 8389501029) (lf 1153052355081388083) (lf 8389501029) (lf 8389501029))) (node (node (lf 113261375897744) (lf 3359063) (lf 999907975236288582) (lf 113261375897744)) (node (lf 1515699) (lf 1117015862554853472) (lf 1515699) (lf 1515699)) (node (lf 103367511432038389123694614) (lf 135798813491208) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056419) (lf 990866690986868744) (lf 2056419) (lf 2056419))) (node (node (lf 981886983952621714) (lf 1008913529116033048) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723839311917) (lf 8265042150715703230492) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218653) (lf 103358119960612) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492573) (lf 990868890010124300) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88255274414894044227608580) (lf 1135014320964337722) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231151800) (lf 8412616109902717845544) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 107757508788275) (lf 7315693637) (lf 7315693637)) (node (lf 8658067553) (lf 891809487940616228) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1630343) (lf 3391797) (lf 882808886426894396) (lf 1630343)) (node (lf 16040583343) (lf 954855489643642920) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 9371900862525073948744) (lf 7449731143) (lf 7449731143)) (node (lf 8523735147) (lf 6936669400828223897608) (lf 8523735147) (lf 8523735147))) (node (node (lf 12147957907) (lf 3309923) (lf 1071977664975962192) (lf 12147957907)) (node (lf 3825639465) (lf 6641539521041959993372) (lf 3825639465) (lf 3825639465)) (node (lf 15101239497) (lf 135799081566220) (lf 15101239497) (lf 15101239497)) (node (lf 7852564533) (lf 6493947545257412608012) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506572230797) (lf 1116999920441557020) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557138589) (lf 9371954881531346681884) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862875) (lf 130849266098212) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105067180221) (lf 846761396367818778) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 26940786663433) (lf 1035937878545055816) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 9298275998224501112872) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 108863664291910) (lf 1892455) (lf 1892455)) (node (lf 141303956119745) (lf 107757508788260) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 92919001391241) (lf 3375425) (lf 8191345264005464424508) (lf 92919001391241)) (node (lf 106114751783057) (lf 1116987275252531244) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698569875) (lf 9298276022413756923988) (lf 14698569875) (lf 14698569875)) (node (lf 7449976913) (lf 1071931485487136776) (lf 7449976913) (lf 7449976913))) (node (node (lf 5838725143) (lf 3424633) (lf 5838725143) (lf 5838725143)) (node (lf 12416524441) (lf 9150341751067296202780) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 1062926485121556492) (lf 1794139) (lf 1794139)) (node (lf 974935) (lf 1062926485121433612) (lf 974935) (lf 974935))) (node (node (lf 999903581552459926) (lf 1116999921246863400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341807) (lf 7379508364282998194206) (lf 4228341807) (lf 4228341807)) (node (lf 70925010329693) (lf 1112510066051481648) (lf 70925010329693) (lf 70925010329693)) (node (lf 9335178535360133824700) (lf 9445525683944693301274) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7181131821) (lf 1144031966183538774) (lf 7181131821) (lf 7181131821)) (node (lf 8486430125394151096454) (lf 9150539918246993887276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121016421) (lf 120954265763920) (lf 8121016421) (lf 8121016421)) (node (lf 3424519) (lf 140746078945316) (lf 3424519) (lf 3424519)))))) (node (node (node (node (node (lf 548869) (lf 3293449) (lf 1062971565098647588) (lf 548869)) (node (lf 1342130966965370914) (lf 1144037459110920259) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 4899528773) (lf 8412724198492798189612) (lf 4899528773) (lf 4899528773)) (node (lf 843817) (lf 129754385449040) (lf 843817) (lf 843817))) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 8781650081564498575420) (lf 7379382255801213173892)) (node (lf 864788446912544936) (lf 900818891184865332) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12544308438262509879364) (lf 9372063005305799114848) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8657952849) (lf 792708306576998408) (lf 8657952849) (lf 8657952849))) (node (node (lf 10671546503) (lf 3219847) (lf 10671546503) (lf 10671546503)) (node (lf 4228358203) (lf 7379472334386467536924) (lf 4228358203) (lf 4228358203)) (node (lf 6376087635) (lf 1071933685114978316) (lf 6376087635) (lf 6376087635)) (node (lf 2039929) (lf 7305703363693911605260) (lf 2039929) (lf 2039929))) (node (node (lf 6509813785) (lf 878307491996762156) (lf 6509813785) (lf 6509813785)) (node (lf 12953575611) (lf 9298194927933650157598) (lf 12953575611) (lf 12953575611)) (node (lf 70925010313297) (lf 1071955129416925232) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634616894) (lf 8707709964190497603610) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597587) (lf 3277083) (lf 8117450194722365145136) (lf 1597587)) (node (lf 59927477755949) (lf 711654512695427100) (lf 59927477755949) (lf 59927477755949)) (node (lf 745539) (lf 7084387492795500675124) (lf 745539) (lf 745539)) (node (lf 8255299691) (lf 1112519964609069148) (lf 8255299691) (lf 8255299691))) (node (node (lf 918828892453707908) (lf 3342667) (lf 8191345268403510935620) (lf 918828892453707908)) (node (lf 11363716799950966136882) (lf 1026930675867746376) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 2007253) (lf 135798813130760) (lf 2007253) (lf 2007253)) (node (lf 1007667) (lf 8117450172732132589576) (lf 1007667) (lf 1007667))) (node (node (lf 50031738707987) (lf 107214867136570) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738222026781) (lf 9150395794262824747036) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 135800021450778) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 8117450174931155845132) (lf 16980599003) (lf 16980599003))) (node (node (lf 124256760676515) (lf 1008913530995081268) (lf 124256760676515) (lf 124256760676515)) (node (lf 4362543153) (lf 6862999535715749363752) (lf 4362543153) (lf 4362543153)) (node (lf 15772475619) (lf 1112510066856788028) (lf 15772475619) (lf 15772475619)) (node (lf 8658083965) (lf 1071941381092147226) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1105927) (lf 3260715) (lf 8191345257408394657840) (lf 1105927)) (node (lf 1433647) (lf 954849992085504030) (lf 1433647) (lf 1433647)) (node (lf 15906480325) (lf 9298276008120105762874) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639781) (lf 6936606350433440595976) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 97316510998665) (lf 3178845) (lf 8707854103567829532742) (lf 97316510998665)) (node (lf 1564851) (lf 1135033559599251558) (lf 1564851) (lf 1564851)) (node (lf 14430036119) (lf 1062947927477813256) (lf 14430036119) (lf 14430036119)) (node (lf 1728691) (lf 8191345235418162102280) (lf 1728691) (lf 1728691))) (node (node (lf 33537051025421) (lf 1144021517937393688) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714830349899919622172) (lf 9371846795140289593372) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298154428528259072156) (lf 7986610212) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68726792364093) (lf 8191345237617185357836) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11745435815) (lf 1008911876090257472) (lf 11745435815) (lf 11745435815)) (node (lf 581699) (lf 8265096200508301541416) (lf 581699) (lf 581699)) (node (lf 64328745918533) (lf 990899682174271556) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926620958785) (lf 1071953475719790628) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 9445615774628938547260) (lf 40134926082057)) (node (lf 3288719401) (lf 1134999474738790440) (lf 3288719401) (lf 3288719401)) (node (lf 16040845519) (lf 9150611991234194735176) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291503) (lf 8191047997842755108872) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147957893) (lf 3342701) (lf 1071986461069115472) (lf 12147957893)) (node (lf 8120705081) (lf 6346436651858344083484) (lf 8120705081) (lf 8120705081)) (node (lf 16711852185) (lf 882803942651101196) (lf 16711852185) (lf 16711852185)) (node (lf 16712114357) (lf 8117261023746805940236) (lf 16712114357) (lf 16712114357))) (node (node (lf 121508719730829) (lf 1008913529518686238) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 9371981903129110954012) (lf 103915996946589) (lf 103915996946589)) (node (lf 122610245099679) (lf 846773494955343920) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224653533) (lf 1062934181702828058) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31339370061833) (lf 963886881576763476) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172895966150788) (lf 8412553061706957799468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 1112511167039520838) (lf 6912794663) (lf 6912794663)) (node (lf 1157564758855778496) (lf 1153029265336860708) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 1153051255569743908) (lf 286739)) (node (lf 3288702989) (lf 1135032463510175844) (lf 3288702989) (lf 3288702989)) (node (lf 4899528713) (lf 9150611975841031946284) (lf 4899528713) (lf 4899528713)) (node (lf 827433) (lf 130853897093200) (lf 827433) (lf 827433))) (node (node (lf 147336437276676) (lf 3293509) (lf 9445804925813288452156) (lf 147336437276676)) (node (lf 864788446778294416) (lf 1144013271063314484) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1531287651155091524) (lf 9372081023002843512934) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 892977) (lf 8781442887394336833544) (lf 892977) (lf 892977))) (node (node (lf 1677910025) (lf 3441021) (lf 1677910025) (lf 1677910025)) (node (lf 8254873627) (lf 8486276978811053899804) (lf 8254873627) (lf 8254873627)) (node (lf 14832853203) (lf 84665818185754) (lf 14832853203) (lf 14832853203)) (node (lf 17249018041) (lf 8707655913298387664908) (lf 17249018041) (lf 17249018041))) (node (node (lf 6510092317) (lf 1116999921515298860) (lf 6510092317) (lf 6510092317)) (node (lf 12819325103) (lf 7084324435803647606824) (lf 12819325103) (lf 12819325103)) (node (lf 15101321437) (lf 1153018270221000752) (lf 15101321437) (lf 15101321437)) (node (lf 141304358985919) (lf 8117450182627737239578) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 872488965) (lf 3178785) (lf 9445615768031868780592) (lf 872488965)) (node (lf 59926403915789) (lf 837755302262030364) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695949) (lf 9150422829054728552500) (lf 1695949) (lf 1695949)) (node (lf 16040960235) (lf 1062971565098647603) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892837521) (lf 3260753) (lf 8707863109667572662340) (lf 13892837521)) (node (lf 16443220149) (lf 1144024266179592264) (lf 16443220149) (lf 16443220149)) (node (lf 16443416773) (lf 846751500763291656) (lf 16443416773) (lf 16443416773)) (node (lf 2056437) (lf 9445615746041636225032) (lf 2056437) (lf 2056437))) (node (node (lf 10404369013426366930962) (lf 125357412974692) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570860085) (lf 8486340029205837201436) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492372788973043740) (lf 1062947928685772826) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816699) (lf 9445615748240659480588) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528894308389) (lf 1144021519816441908) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744829) (lf 7379535391378320605224) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876069) (lf 1062952874139287612) (lf 1876069) (lf 1876069)) (node (lf 70927023808577) (lf 8781641055673546145818) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764917767) (lf 3440943) (lf 8707863098672456384560) (lf 4764917767)) (node (lf 11142328850567662002214) (lf 1134993977180651550) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15906480269) (lf 9298167925027583557696) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413930598604) (lf 8117197971152999383048) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5570256915) (lf 3342685) (lf 8781650087062056714310) (lf 5570256915)) (node (lf 1564823) (lf 6641611576436974796824) (lf 1564823) (lf 1564823)) (node (lf 16711868629) (lf 1112519958971924488) (lf 16711868629) (lf 16711868629)) (node (lf 8121131109) (lf 8707863076682223829000) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241361933) (lf 878300893853155356) (lf 6241361933) (lf 6241361933)) (node (lf 106115557187741) (lf 9298113862040845713436) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690001951) (lf 135804450734116) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672121417788) (lf 8707863078881247084556) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15503515811) (lf 1116999922857476160) (lf 15503515811) (lf 15503515811)) (node (lf 1728707) (lf 9371900844932887904296) (lf 1728707) (lf 1728707)) (node (lf 134706081079493) (lf 1062957276212330564) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002305) (lf 103359462211620) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9740205152083657170950) (lf 3391803) (lf 8707755018878469062716) (lf 9740205152083657170950)) (node (lf 4362477609) (lf 864785696119324716) (lf 4362477609) (lf 4362477609)) (node (lf 6510223433) (lf 9371981927318366765128) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696983758) (lf 846751500763168776) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 954862087519273106) (lf 3391859) (lf 8781650099156684619868) (lf 954862087519273106)) (node (lf 12953526453) (lf 7084306414808068325404) (lf 12953526453) (lf 12953526453)) (node (lf 16711753881) (lf 76971183071244) (lf 16711753881) (lf 16711753881)) (node (lf 16443547861) (lf 792710503452672012) (lf 16443547861) (lf 16443547861))) (node (node (lf 6375596059) (lf 878297596123529256) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808194401632412) (lf 7379454321087469649950) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8265145767599913156766) (lf 891811144321777712) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664527037) (lf 7231916395095520575514) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 828759099802173576) (lf 1117009268907638868) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98530627489893313900199942) (lf 9371810775139363586092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1071965570347876403) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227907) (lf 1062958370958917668) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3391763) (lf 846773492338098224) (lf 1106053)) (node (lf 7315234853) (lf 1144040762276560998) (lf 7315234853) (lf 7315234853)) (node (lf 5436416009) (lf 6862999539014284247086) (lf 5436416009) (lf 5436416009)) (node (lf 991305) (lf 140746079264848) (lf 991305) (lf 991305))) (node (node (lf 95118293082253) (lf 3227975) (lf 8707755023276515573828) (lf 95118293082253)) (node (lf 417827) (lf 1026922979286351930) (lf 417827) (lf 417827)) (node (lf 121510330785989) (lf 135805658841139) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056849) (lf 846751502105542664) (lf 1056849) (lf 1056849))) (node (node (lf 1253527) (lf 3383707) (lf 1253527) (lf 1253527)) (node (lf 855787295844221082) (lf 6641611578635998052380) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846151899) (lf 846761396367941658) (lf 16846151899) (lf 16846151899)) (node (lf 8389615723) (lf 846753701128798220) (lf 8389615723) (lf 8389615723))) (node (node (lf 10625756967207314882584) (lf 1035935128356700206) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 17114325167) (lf 8412490009113151242280) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668572) (lf 891816092325429308) (lf 140752589668572) (lf 140752589668572)) (node (lf 140203773386943) (lf 9445615755937240875034) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630618117) (lf 3326241) (lf 8707755012281399296048) (lf 4630618117)) (node (lf 130304007577741) (lf 963856091828633628) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695939) (lf 9298167918430513791028) (lf 1695939) (lf 1695939)) (node (lf 16846282987) (lf 1071978769118249054) (lf 16846282987) (lf 16846282987))) (node (node (lf 95668115996806) (lf 3424597) (lf 9445795923012080205892) (lf 95668115996806)) (node (lf 417831) (lf 1008923973939626070) (lf 417831) (lf 417831)) (node (lf 12618104422856248672278) (lf 1112497968739041288) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056439) (lf 8707754990291166740488) (lf 2056439) (lf 2056439))) (node (node (lf 981871590655615122) (lf 878294296514854936) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738221977645) (lf 9150449837458353291292) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053766813) (lf 96760446189604) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 8707754992490189996044) (lf 2072701) (lf 2072701))) (node (node (lf 88255274378863047984037892) (lf 1008913531397734458) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728433) (lf 7379562412976084877352) (lf 141300197728433) (lf 141300197728433)) (node (lf 59930162520101) (lf 891820483057057843) (lf 59930162520101) (lf 59930162520101)) (node (lf 8658067577) (lf 9445795899922336022554) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3260721) (lf 9445795912016963928112) (lf 13355786375)) (node (lf 131404458762415) (lf 837761899331797032) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376005711) (lf 8265096218100487585864) (lf 6376005711) (lf 6376005711)) (node (lf 9298226494919463764140) (lf 9445363544462503018504) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1728659) (lf 3318163) (lf 9445804931310846591046) (lf 1728659)) (node (lf 9076653869361316282518) (lf 9371846792941266337816) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868617) (lf 806229005090111500) (lf 16711868617) (lf 16711868617)) (node (lf 8389566549) (lf 9445795890026731372552) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684861595) (lf 963877533110681628) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021037) (lf 8412724189696705167388) (lf 139100906021037) (lf 139100906021037)) (node (lf 105784551419033653416149022) (lf 129754385448996) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224768221) (lf 9445795892225754628108) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8486285992611741450374) (lf 963880284506996808) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953868501719538221060) (lf 9150611973642008690728) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134155788370116) (lf 1153029268759904324) (lf 134155788370116) (lf 134155788370116)) (node (lf 141304224751841) (lf 1071960072789655588) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 92918464454789) (lf 3277117) (lf 1062952873400860732) (lf 92918464454789)) (node (lf 97318524526737) (lf 1008900884195442732) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712428351662) (lf 990866690986508296) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2080579607) (lf 3252619) (lf 8781713150650979549278) (lf 2080579607)) (node (lf 12953526441) (lf 8264898035527627112476) (lf 12953526441) (lf 12953526441)) (node (lf 1117010369560772760) (lf 990890333708189708) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 991351) (lf 76971182948364) (lf 991351) (lf 991351))) (node (node (lf 14966579355) (lf 963877533915988008) (lf 14966579355) (lf 14966579355)) (node (lf 4362592303) (lf 9371720695450234617886) (lf 4362592303) (lf 4362592303)) (node (lf 9371950412022486253726) (lf 135801497845808) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513900345131196) (lf 8191147086930162090010) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 828759099802173576) (lf 1035945575126450262) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 127008023044231) (lf 9371846803936382615596) (lf 127008023044231) (lf 127008023044231)) (node (lf 1108016365720617126) (lf 1153057307581481030) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3547567) (lf 122052099571748) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 8781496952580097933360) (lf 1204359)) (node (lf 33538393350181) (lf 756688309945958424) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490495625) (lf 9150593962542034059310) (lf 13490495625) (lf 13490495625)) (node (lf 13282196221107966115880) (lf 1062970470351863900) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 774704907479523460) (lf 3195211) (lf 999906875724660804) (lf 774704907479523460)) (node (lf 1466531) (lf 1008911879311720512) (lf 1466531) (lf 1466531)) (node (lf 16443482325) (lf 806229004821676040) (lf 16443482325) (lf 16443482325)) (node (lf 1007733) (lf 8781496930589865377800) (lf 1007733) (lf 1007733))) (node (node (lf 1515673) (lf 3539327) (lf 1515673) (lf 1515673)) (node (lf 1126004372998078618) (lf 9297942725255005323292) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029675162) (lf 891811142845382682) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266875) (lf 8781496932788888633356) (lf 8255266875) (lf 8255266875))) (node (node (lf 1335331) (lf 878304193998700596) (lf 1335331) (lf 1335331)) (node (lf 4362592305) (lf 7379481348182792060968) (lf 4362592305) (lf 4362592305)) (node (lf 106993846205060452603936802) (lf 103362079621180) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 9445881518900173848766) (lf 9445624763136495632410) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 999895880608383024) (lf 13221568645)) (node (lf 129754184654988) (lf 1134992877669023772) (lf 129754184654988) (lf 129754184654988)) (node (lf 1925315) (lf 9150539925943575281722) (lf 1925315) (lf 1925315)) (node (lf 7315693613) (lf 1153057310265835630) (lf 7315693613) (lf 7315693613))) (node (node (lf 113261375897734) (lf 3408215) (lf 1062958370958999622) (lf 113261375897734)) (node (lf 1564857) (lf 1135030261064368224) (lf 1564857) (lf 1564857)) (node (lf 14967038163) (lf 990890333439754248) (lf 14967038163) (lf 14967038163)) (node (lf 2056403) (lf 999873890375827464) (lf 2056403) (lf 2056403))) (node (node (lf 1286173) (lf 1026927927625547800) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 8412616103305648078876) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976811344076) (lf 107764152565796) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889492541) (lf 999876089399083020) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1368103) (lf 1144021520219095098) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151792) (lf 8486403086197690269736) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693605) (lf 107764152664132) (lf 7315693605) (lf 7315693605)) (node (lf 8658067521) (lf 96762392346660) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 8117450201319434911804) (lf 13355901063)) (node (lf 1071961176731410598) (lf 1008898685172187176) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449862223) (lf 9371909869724328706120) (lf 7449862223) (lf 7449862223)) (node (lf 8523735143) (lf 7231817306008113594376) (lf 8523735143) (lf 8523735143))) (node (node (lf 14295474323) (lf 3309929) (lf 1153042459476590672) (lf 14295474323)) (node (lf 3825639449) (lf 7895918118056491204636) (lf 3825639449) (lf 3825639449)) (node (lf 16711950549) (lf 806241099718197260) (lf 16711950549) (lf 16711950549)) (node (lf 7852433461) (lf 6936669403027247153164) (lf 7852433461) (lf 7852433461))) (node (node (lf 121508719730843) (lf 1135014318951071772) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472885) (lf 9150611967044938924060) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025195679) (lf 130853897093156) (lf 123710025195679) (lf 123710025195679)) (node (lf 139105067049149) (lf 882790193923653658) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2751782921) (lf 1117002671837872200) (lf 2751782921) (lf 2751782921)) (node (lf 8412670172896167502018) (lf 9372062974519473537064) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927779) (lf 135802974240838) (lf 7449927779) (lf 7449927779)) (node (lf 1157564759124410592) (lf 990899676335603748) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 110511187435657) (lf 3408193) (lf 8707854098070271393852) (lf 110511187435657)) (node (lf 106114751766697) (lf 1135001673762045996) (lf 106114751766697) (lf 106114751766697)) (node (lf 8043744303020015894674) (lf 9372062998708729348180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449976881) (lf 1152996279987765256) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671562903) (lf 3449251) (lf 10671562903) (lf 10671562903)) (node (lf 16711622825) (lf 9297915703657241051164) (lf 16711622825) (lf 16711622825)) (node (lf 6376104027) (lf 1062947927746248716) (lf 6376104027) (lf 6376104027)) (node (lf 2040055) (lf 1071933684510392332) (lf 2040055) (lf 2040055))) (node (node (lf 2080612377) (lf 1135014319756378152) (lf 2080612377) (lf 2080612377)) (node (lf 4228341791) (lf 8264979101420431556638) (lf 4228341791) (lf 4228341791)) (node (lf 6510338141) (lf 999895880608145456) (lf 6510338141) (lf 6510338141)) (node (lf 9445872510601273245884) (lf 7231970438291049119770) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1342104577880981538) (lf 1026943873429831776) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8486466154191170060422) (lf 9298113870836938735660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6913040457) (lf 135804450734160) (lf 6913040457) (lf 6913040457)) (node (lf 3178761) (lf 999920069864292388) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p40833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49fe4748804a4fb00dc2de87f0a4f71f943ef82fb077605ec12e8573088219d293cc3cb008a0f9224bc4810a8d01c6222849680df09045f4400180e2000403744978796125c29f527787321e72933c6f50d9112a640892290339125e254849724cd49d64828886918323fc4605273838e097a938c29d063149be02a80c1017549b63c89222a4d7015401d80c1011149a62ca8544906f21ec41b52678886499631b86350d91498e0b18544a4c342fc3a390baa4bf0e8c0cc5221a4420c2492ec84724b7209c096525985de0eea92bc3cb007e107c1f15255a4320efc929c24114dd49461208b04a49f22d4860845f217922d622c8457219d207640e88b4a32f143490c91970ae549360138442a497043407647978f2e15ca924c7910ce9491e370877ca48b1bac36452438e520c62920c443247f0f44364523d85f20eea91dc30924420d1c91cc843120a21ca2bec57d0a594886212922091c3455c4705237880601aa91ac1431f31489e91a8177244d48d609f9211244d48ce4748876844f089c1128f36a4630c241a3481590f62052917c10d00d148b624e8540a457143422681630b2246f2914c8e91069489e0a681431dc5489648388c8a447164c2b952218612080a90fc50d0ae5487605e80bf2437015406452198a1a1e442c88572a42f0834108906ea42b015406080b8a42703543bf521181aa146409b520f8a7a48365f680971541482e0178090a413163c2b952078e0a1c042bb5205890246ea901c7050e0215b2900c5bd0b8a40328ffc2c90d8a17ca8fec08f10162034482890710422004095800900d547ee2c690f0a3f3127c38684f4a3ef00bc03551f5843a024a8bdd17b01d9209e4748826a3e712840b285428ecb00fc04547598eb21d9436451f180ae106c1fe51ef894a03b28f6c43123d70a8414f802aa3d307840d9485991ae21628f3c8b1119e11c4211852aa37700dc8dd51e5808a111425583e091cb235c47245758892029a2b8c575087215c28f1c43b088215ba8c0c701072646023cec7010f39478601f841f07c907de17f81f6a3bf1c5437c87a70cc61e1218bc29d062d47763f084df0fc9476e0d09116a3b312842a351d7902a189443d88a7914e10b28eac8891155474e01b91d1812211c48e7c81510f622c218bc391062d4736048880f239701ac401c8f7100521fe43f82a6a39313542bb51c7829e3dd2188c295024a0c428e2c2950621245648b8914a38746e40484889920e22228e0c80b011d46fe88c880aa37746ec04751bd894215028ddc3d72373205443d8890a36f234448288a89107220c4428912a36b0474043485f91fe217a436c91710d946ce0e585f485631ba417b829b06be0ac28d8c0fd08e612e28d7c36b0ca546b634e86930d12439a8bfc6ff22fd46ae261856ea353124436451a78dfe0bfc8bf51a5872e19ca8cec2cd057e07da388c6ff05fe1c4245ec6ff0e21218e8ce88bc8fef1fdc43142a785260a9a8d1c7010e461e628d0c90d11691fd63fa8112a33f15dc2cb51838e06460a8cec91711f1466e239848aa333220447ec8ff11f9240637487788feb1fd4480518b853a462a8cbc7230eed465642e88faa32712840795191901a463e4838830a31b1fdc441518b870e0c5a8c4c6ff0dc6460c1608710a30f1bfc37382f50e212076486881c91db138c07847fb8ff623b43555185a2da206a8c1c5a10be921fe43f885d921a21728c0c72f0f3921963fd8865057544968929112a2ff1b84388517d8e461b228bdc35d01e145e63918775046a1de240fc10b05ad1fd63fa881ea2ef0a74380872f0d9145d614d82b0a2e704740455171842a085c787516f9f8a0874777516d922e22f28b5c7230f3545a610e8e7a8eff144c09b477b8efe1abc3bd51678dd21df48b2c6bd0ba5458e14e83168bb71bac3be45d58e06073c2d485f28787175435885da877f0f0c15f83bea23710b404a911b1139458615f82cd03e9457e37785d0a2bb0bf40fb5109808202821dcc3b907620b5a46fc4c307f51fce3f988de91c7238c445c8f7111512ee37e84ba923b11340208163014123ae021910890d3093c15d884f11fe21a21fec3cd07f92146021844901451e2637c83850f12093c48e88eb10a107e60e585f683e707cc16081f8a2b7074c2d085f2a2b302e405d8089010e04241ca82fd221d44c62079130a2af24144215155878a16f401983d88fe3024440787f111160f628a9c0930a5a4546408914f91d2232a8a6c3c50b920f628a5c3c50b9200e41ec51498b7e451e0f281b6a28b18bc0d39143839e073433951418dd21b2289fc03103ca01aa424c7f3109144f63178442a27700e41e283d9037644e6447883f91ae20fa89bc5150d9144d628c8442a22f00d488b8090a26700e40f0840922630134035512f8c520924100512d8072078c2e281b6a2570224043912985fa07c2893c4b7224b1aac45f9123921a23ba890c83911272414449511f9076241c400511d9086446e482880a81c30e6439180e0a23324144105117836e4456407883d91ee20f2889c473096d038638085650f9a1e7206dc0db01c200aa888c4670ced443e38181cb05ad44361c9872f0635442e23580bea21311241f151078e0219b40e985f8a20b17ec3078bd8a207072c2f95101812e091287fc05f080143f616d832307552b4e16d82e515a5) (ReplayFast.packedGroup 6 0xfee1e683fa8b5b0f442d643df87960f7a1f3c3cb07cd0f961e583e487c70f2c1f141a7853e069a264c705099128c62358a308d771aec8ff51e587964792475c3cb11d523a6240854091ab23a446a525391122002928c4630885089e2888226a43b0f1490e524f879a10648f25247882a4172916c445245946ae23091aaa47710bc21c8540a46b094416b522b87964a02913c46b244709643395221807e11141e5849d083e0f8290ec21d24f9486601b822f0b921fc290bc21d0121483e10e8094901321ec40452099156481e406808ea3f31ba43bb51ad8e8e14b259cc04d23ed01be0378b390d1e41da891c5930fcd2f8e15d86ab2246219a59cc4550d2a41ba582c423244128c602d825b0175232617782f901d521de0b982d68f2f055407542278a1e1b22037c06f044e1e5c11388218d1e42fa3cbc45b0cd71a3c870446da3f21b2218dd24f08b61174871422788aa115c34a90cc80df01bc18d92cf08aa11b40a68151044e2474582446d86364b3c22a845d235a0e8c13083bf00de19ac2368821041a0e8c13083bf08a61e5c0bb92b702ba49523cbc3a30a1a114c106826114de28c4120920f0ae605ac3cb446d88aa11748d683a304c20efc23688218ef62a82236c20d0746114c236816b02ee1e5a335c31b259e115413083bf00de114c5f18b050a1a19ac410817724112086229845508ba46b45f18b050a1a08341d1826114de24a45188aa30482027422187a70c6e3854946831d152119ae22a8be3160a143422e91ad041a0e8c13083bf08a611b42b2926324a511b62868261017a02e433580230886113492a431b80de114c59c831b08da04fc95b929088db0c6c1068b390846481c0b5817708da15e41d188211192485a410c3a3084621dc184812d10422414417819890ef3e843a38fa488db01bc18d846d041a114c903817b02ee098493d873710ee0c243478fa490ef0e8c8b18261084a2a441a383bb05ee21dc52b88e904ce211c10152179f424a2c942520788a611b459c806f04c2164c05c8017003e02f412e879124f615cc28b83190bb60eec17c82ef01e146f60b48a2a88db0c6c96392c286372ce413084550d2a11b490b831b25852fb60a6928696732ce41068453243209842c8927b00de05ec48e8beca32f21244144bed84c209041d18a6f07761f6417b8a7d0c32294a59ccbed08ba2ce4962486b857622144354bed96721644130845325864864106927b02d605dc39b923525a12ce62c8806f08a6115434a846d258648640bd817722c63e74466c30915290c663f292470fcd01be037826108a62334967845508ba46b41d1820d160a2f8c0a883bf0ef62fb418c809716712f8e3a0874721d12c1686d869321bd0c661df80c9063205dc928431980aa0efc90e825b04ba0904582898702d2146401e80d5240e00ac09e829f06321af431b87950bea19ba466c593119923260cc88c90a59208e4838822906b49fc41a48cd919a1e44037826108a649ec5f1817b015a19d433b86350c6e1c0c3be86e1254e1f9a5f1c45300de2334130927b0f2215cc2b884410a2e1c1433a866f0efa096c5f1518f85ee0eea5f1c6b10be9233696488cc9193463c46448cd80de114c9618791242e233493090bb074605445f1922302d605dc9684be388a6110428c867524763e62466d2c3242e01bc130869508da0c6e86383a30b2605443c88453084649ec39b852d119a232446b890710f220c41a3819902d615cc28c83091f3901be03791bd04c20efc967858f08aa11748d6820d07461434229922b0e6e0c6c0b581770f2e050c7d286931f511e5e10687970d26489a3cbcfa9251a4a1218dc44d0a1a1e5c2b991970f2a1ad437586e10a82057404b831b17d22fac5f187c3251948ae2269263251146b68d690eaa37b48ac03742279e821a4c7a2406f8b1e09848de83bf2596089c22a820d0d1e43a41d1806f0f621ef43e1824117da2fbc5f587950dc21dda037c3a304c201ba94bc56b09e546f6965822708aa0834286826108a6164490c927b259a05ac0bb8737237a1a3c1d19227a52e3e928dec435027e46f2113d2cb04c2489c11392cf0482164422992cf243205dc0b5826124f61cdc3ab92af25a21a542368f9d06122f92968cf9907464a5a967d2cf217e1a7486a52cf8d261a5486152cd8f2248640568674a5974b0c964c455258f1174962c68f21cd4b0e96190bf08b2434a961c67f0d2a430295bc51902ee4ada76fcf851dbe051478c4f858282053c7c252c183d2000295fc801101b241c40652bd879e110a95dc80d120e200495cc02f2531443614e910c8f5b27244e987ad139d232e46588e911194ade09b92b5803e02e291dc247247549d6396879ca3fb00bc8fe4843a4ea210a959c00504014ac602a803d01091e4e3c9825d0ce94abe14e839106354ab60a6814302a23b9a955c6bd0c6e17d433c5289a5121512954c58b0a5949460b49250a54f0eec16085f4a54b100c04352a3821a4a8615180f0a53f0b0412f529d8b1e46f294dc79120f54a660f4913091df23bc355529786124a162119284a41b483459c5295825e003c10252938082055406a80f2a523050c0a88fa0a51f0c24731528d86123ea2945c3091f414a2604b8beca50f050c7725285868e04b488c8872a4c7113439b9262a507050c918528189560f9a93dc79124f5)) (q (ReplayFast.packedGroup 6 0x3c5c6ce8da11f9e4e9409f81411f06144c8f2905d11b641dc225936f27354e9674b93b3274a41729d9d36b23ca41ca9d8c1e500010afe15f817ca75f05bc9d6c50b02554cae207932aa72f165429f532b809a41cc78b91e520ba4cac7e7536b9e2e3a5c017936b029e023c407888b272e4e8c82e53ab848e096483c93a98c5208029d3c46b01714e6602c805b05ad4e5e78b802f029e023c407880308324e5c834487782ea21da9b5c4031e2e3a5c839939920d2106482e93a5027e05047c1851301aa43f4250813b02ea4e9c83b844b26d54e9e90e8f16a74b3c5c017808f101e222c9d1d2df1f9d4e86245939f9172227a9cdd34b08854e668398e971e2e4e6c2259399027e05047c18513273b035487e84a126d14e669cc8e96a73741cc2018f1720ee4e6409f81411f06144c06a939b20ba236c7e7539b8942011491684eb01d94e6678b802f2732023a25bc473096e122c8d088bea7333c5c017880f10064e5e9b28fcea72b035c9b85393888e4b629c8c8f30aed4e3e022938d888e4e2e25283e0a713498c1ec5387823e045c16b5385805e202c407889310060fc49c1c60722614d6e1e6935aa2e700f48b9538181aa4dd29bfc11505ad4df603082d6a6f703549bcc03d26eb12849ba5377807a4dd608e80eca6e70f449935371897e11fa9b7c44b0eda12b42a3536d8c5e44d29b5c8850a8d4da62a3813b26cf0e4444240f581ea1b229b2c1e522614d8e01b85bd26c34d3c047535f861a0c3c5f1535da25a20fc44792dea6b718bc928535984420242379c0eb0de603b29abc1e323b54d561789174a6a700dc11085c526a302449a7d1b907b14d364068090a69718cc9a4c6310d914d1e07580ed0de645d29a2c5dd0ce54d0e11386c90c66110a9a0c63326754cfe3088afca67b2064469533b8796111c22153398c52206296dc45d25b54cde8c18672a66b105499551ef808a47ba07ac0d708fd03be07a801901dd4cce11081e12663482c95f91f6a65f083c048532d8016445a995c02f03ca4b7c92991f687bb111c2e685cf07ba089c2a3864708854ca628d86c8a64f112c32792bd8eda1d6c11392bd0d914c961c78884a647088498fd31f25714c7698e808ea6430884899931fa57e482a96ed2dd24154c76407880300d14c6e2359214a6330bfc0f85317880e4c2298ac41f010d4c4e00583f0a6230684896530f88964c363b3864ea61700d40d08095223a44ba984c5c507b14c1e3f592fea60b08dc42853038e6e193a980d15725ff202c04a52fd89460f7a97dc7e90fce1c8c3d052f987261cbc3d052f78b4217ca889c45d22254bd6217843b0ca54bce04a911d0401451e2d79146a5e312941f352ef907a203c04a52ed8c5e194a975c82708594ba62d78652a5cf18cc31884a38926128c36452e58a0a04ba971c4ff0a554b8640a808ea5b7171420392daa5bf171420a83d8a5bb00dc2048b39035a0f6296dc3d90bc6221c44983f0a5b300fc25292c2a5af1bac3bc52d591261ffa969c04101e54b464248200a59f1e442b652cd820a041c01552cb842e3f3a915c043089a48aa964c1a104014b1e15185af037944d62339134a58b1bbc2e952c3883e0f8295bc05700554aae26183f8a54f16bc0db528b8c4a2062944c0ed0de20bcc8ba52878a0a13fc7c188b520e94a0693e8200a4ff231c295527d9096229a93dc44900860282931c60d0c1e01aa930c46500ba091c05f52558a0a04b248fc871123d490e02283e6a43310ac29651ff8dc646c62d085d2a28b446428291450255456688c8505025e451600887fca227178c1f850fd81aa04da48bc02f011d243622280452455242e31287fc920f096405e490588c60fea47fc8830e9923de232805d017d23d62b988f38e5e0e4c93848f183d607b416b48ef88ca017405c48df8872451246ec05522b11ade35b92aa8fe300dc3f848db878a48623c9c46b0f25235e37e91b091a3082c8b8478788c2237a1ebc3c507ad0f6e1e283da87b30f141ec44bd8dfa12f225bc6fd096d1c2637e91128def1bdc38444b98dfa12e237cc6f90f0d1e1637c878487db0f1c1f643f1878e0fc2154c29305510a9614982a487df0f1c1f748b786ea43f2442c29d24850c6e442831a916b11a495b488588aa22d2068c88501a121c64428870913b23fc44e47ed91fe1fb243dc8ff116d212e43d884a908321ec420482b90f620aa40cc9071031005648380149077241c41d48c391b6230a45cc8db1171229648688ee8ff324343fc48a3921a242a437c90d10dd014e48b80528b3f235c2cf487991ae21e23f7c8f70fdd225e47b88968ffb24143fe47eb920a1faa450c90511a11aae47a86aa913f23cc355489d91e21aaa2cfc8dd0b3d10b6451842c90cf22842164819913e10b240bc8a508591ff644e842c8577219c15d40d1903203423fcc81701a1014e3fc80528fdb1ff402940158fda00523f7c7ef00291fae3f58014a3c300fc1f151df879647821c2c38523bd46ce38191b2a2d71c048b5515b8e06456a0fcc70303f1455620a915488030f3420043f9879a0fe287fc3cd21fd1e66380879895a70b9c569431f853a0c7a18ec29d06391e8638087a08f371c043cd447f879e11fa1f0c3cb07c11e7e380879e8beb1c0c2fa45f98e0617e22f8c7030be1440e38191028be71c0c2f945f78e0617da1ffc3cd07fd) (q (ReplayFast.packedGroup 6 0x506402e83cd1e2e058c83981551f06141402088ef017605ac123812b0196003c015940d0baa096480b430d948e417474b9069081201340198f1702c641cc1e2846902aa3e0c28280411b3a368418690772842082404b8237202e3f3c89981a103c2200400a883b11124ce406581b307ae41e41518481146203c408f811705ae05ec12e80bca8433c5c227816320e60f140aa8f830a0a5084a11880126724bb483c533988ba4ce2a11c409009a00cc9f8806aa843102402680330b5e0f6444893f125672024035430d948e417474b9069081201340198f1702c641cc1e2846902aa3e0c2828d9b1b3e18943479017018650841048fcf0b9206841ec92b3111e221c448816b107e212488c87fd0fd6202409681b7040211740668069061a0ba40ed8868a84318ec523905d1e2e030c7e785c9042e0f0c53c541fa46a50760bc80b8a837007c07854038b421b229cad40302554ace1e38f17017a241c9d590791092117440b4a479e2e11241e58469008236746d084a507ce291c83b85cf14ba110c9ca934a94bb145c28a93c4948f3a5c78b8041089212941f093f10806446c234816320e605547c185052836508442892b3283a3c5c0208449094a4fc41f383cb08d236746d0941f00b601645238a5d02f60b5c08f82f101e15086a0c8f16a5673c5c74b80410892446c25283e707c2100c9f8885128360f2c31d906908d23c5c0b1907302aa3e0c28280411b3a366c6cf8da1283e016402d9183256605ec16b916305b2047c07882f505e20bbc8b38a6514ae287c5318a5914ce1b443dd86f706ea043c2f3886b1205507e01580bb0b4a07340d3541d82d64ace05e8247041218ec834804d078e3c5c31292b31136229c889806f20f2241c80b52b39012212c9599130a8373c5c0208449094a0f8488d9069009a100c234816320e605547c18505003e032ca0d816b0256209444b911320f2506405d8259282d506e00f8f1708d202e4a0cc0c3282f1a3c80b5415912e219a925c4c707f5166601983d7249601a2280c5030a0200cc20483ef00d203e42cc524b8902492a9dbc7fb276d16661eb83d907de0fc42428599224d504e2bf819883bf16c408881df26bd4a76286816325394a2606a92892525446e252911aa82348541ca926ea81f11a40bd9214a81b18941088200a81704ec9b38136a8130304a03c41d11b94ffe9ff83d691bb119402b83fd11ba0feaa02c057079a10743c35403801e0802a00c44d02ba02829ffc8cb25c54ff6169825ea7f74c5c89c912ca7f3081442183d8a7ef130c2f98400a77f4efc3bf53f58a8a150437587250d914fce28684c30b1e1004334856ca7e307947e753ef89020f5a1c9c72f07261e6a9f6c39102754fae234817724294fa6451874aa7cf031c9f2c237014520d641a8194a7c7147428d93c4a77711241e580c302ee146405c80bd0886007c12a93bb02794f162e685cf0d91241e0618906a703453c21653118ffe224c88952c781822372923c49d223710641f04f179e2e491c01e911b027e05040a78f83270241ca88dd11b08ca3c5c7e78035278a405c0478813107e4b1c988905ca58f446c2329247007a0f3402a841b07fa4b1c9f0c0d500564f7e0e785a9034d4b1e92380552236119478b93df1f9e00d49e29017011e204c41f822102d24b1a9efd2472236119478b8fcf006a4f7c82e93c5202e023c409883f26233f3c9888f16a7bf106c8f2531184424c4288dcf17248e446c09f8141029e3e0c9bd9072a7af0154062923511e24f5a88dd0691e2e3f3c01a808f101e222c88d931720b94f762c7853ea58f00f420f811d094a022c1f280ef03b24b1a88dd11b1e2e3f3c9e290170442491c02a81a1007a107c08e84a501160f940ec93758b5e445a88dc46b20f211a483a845320d20f1c78b8fcf26ea41cc27f911aa6eb491c01e906927ba4dd47c153dd88d641e4234907508a60f1c78b8fcf0a16446a9edc2a303654f6688c93aea23700d410a862922354f5e08d92b0a78b3f3c0d08f171f9e00d49238055018a02ec10a8095223a4eaa9bfc03f0796111c8f083e10b9a4b9c9e284a2824304849bf53d58a1a112c2c785410a8a127c24892418eb64d2c920527f8a0a4ebc2bf911924fd4f4e37485d2a6eb03540ac9374a7a3117c3fe5235817248d405d53cf88fe1b229a7d34f01294f361ea89ca87db17ec1f653cb84b6097416b53c989324d2a9e3c17902f60b5a91ac39524694b8e2bf92e2a78b147422153c382b24f0606a813aa77f05d49dec44302764eee3989270a7731d9c286853ea76b203448b536b843a2054048532b82d602fa923cf171d2e00bc923814f011e203c4458fcf27723f3c78b8e97005e491c0a7808f1022453c914880b114244649b58d9d1b420f2c9da906908ca01743c383fb07fa41d425884c70afe13fc295848126564ef40b581752776155c086845f20f2011406a85eb0bde4e341f280f10ba60ab416b53bd80ba11947e78f171d2e00bc923814f011e204c42488ef017e032410a81a127554cae022932aa77705ac0bb81950afe41d29dcd2df20b94ede484874aa6573c5c0a785211f0605a499553b59e2e00bc0a793b3811e203c4019364a74b203c4459154a65715fc0b793af032a032c9255247a6563a5c9b5907323ca491a995ce9726d64cac834805d08ca0fec26083cd20e6) (ReplayFast.packedGroup 6 0x18949658fcf040a49f601c88432299405e6ce905d1e2e16d474b816d027e00ec05080c7202e029c1048fcf2273068401c85c5225a41a689c83d89b43211441e912c9b3b3c5c2da8a471d2d0c3e83483c71e2e16d474b803b02da04fc6ce8da100aa0304050809f085e10c4226844f242a49bca08907320ee091c0a292871f060c3c06a9017005601bc0cf862524fa50322dacf170b6a112482e841502da3c5c2da844d20e605147c18433027e035409d830508924174019844f20ee18947e781a10b92085c9fc474391120f5a2dacfcf1e2e05b409f91090186405c02080a70e8616d2899c62f0ce91d0e3a19132a42305dc9085289887202bc87e5133a0d23c5c8998264a45b010c94451478de245d2899c5af1e2e05b409f804327e215d41048fcf20f300c483ad365100220ec6cfc1a1036d366e275922c8e873c5c021911a83bb07949d1416d9e2e36746d0804102da077474b80c12212027c217844f242a49bca08823d061f4f5c13980ff256107760ee90771e2e01040b6844f014e028406190171f9e0c3c2dad05d03420824019935c83bb0c3c82e8415282e1894187905d03ba119402e80331e2e030c05d92cb1f9e091c2e481a107b2210c10041e787b2223c448883f101206dc005806a83bb0c3c82e8033078a05b478b804120d2013420481dd20ee113c05080a71f9e030c104901703c244cc0d088010ffe1fac41d8889019606cc15193ef01e50776834863b0e86405c03781e70b6a07722e3d2eb025d07763a19017061e4174204804d00660f140b68f170082366c6cf862503b916d678b844d20e610cc0b6850509fe3e0c83c907483cf41a43a190170c7601bc3a19017061e4174204804d00660f140b68f170082366c6cf8625228e077643388a71006222c44b882b00d601a41ec859907ae0fbc0f381dd021e16d42e380cb01aa11cc7c1935f025d451e0b684fd228e41d427f850b20e64e747c1514789fa05b478b929d20e614147c1907982ee43f23a1c30f20ba102401983c502da3c5c02080c32212247404f8fcf085e10d483982090b924a1c1ec86250342223c44387fd11ca212422e845b0c8a4eac83c90750e7a4a6c33a430f9e2e0104224911b061d199e123932a861f3c5c0b6927b0186405c834804d061e451c83b430f9e2e05b4a0c927a84cb112402092f082db3c5c0208d9d04ca05b4a048e9682db3c5c0b1907302aa3e0c333905d04ca0fa40b690750082366c6cf874320ee4a8c0619017082a00cc9ff8485090614140b7857f03d20c3c000806b021e0444004804b275e209488c8823111620bc46388d307b2066429685b1073e21ac46286ab09721c542ac430f8a0a2004402882311124894914812d07b214b40cc830f0b620ea49db52a3889e119402e83cd11de02ec0518395046e05f41698105021243fc12f802b0bd6069a3a1cf1728323c5c0aa866720ba0994232805d02da23bc05d839502fa0424a1190fe8ccf3c5c02084492236099678b804120d209943339077089e1d0c74b80c127ce028ca1490168e87199c83b826520d23c5c3a1809728411d0e132803302da41d478b816320e641a420493ff090201343339077089e0f1c0aa8f8302de15fc02080a31f9e082411b81a1202e07848998801100a20ec00a92290366032c95181948e73043407846679e2e1ce474b80c100aa058c839826502da41d4834845b078e05547c1816f0afe14140208d9b1b3e18943fe88a7118e20ac295812b090612140018009023a4a9433347399e2e058c839826502da41d483481551f0605bc2bf8d9b1b3e0134019840927fe120c242866788b60f1c28286250ffa219c40c88a7110e231c44b88d310560f6429683f10ab604b42da86430e721cf41c088a5272a2464333878484cb3c5c82e844925b241748348e970e8609929d1c0310b7e4d9488f81b68e873c5c026905d0e8641dc11b9147202d1d0e78b905d089205b483a845b078e05547c1816f02c641cc2bf85050082366c6cf86250ffa219c40c88c7112e234c295852d0aae120439c874309660f84246840311660fc42f087fa84cb41a413290771e2e214406190171d2e01348a3cf1708920104252938d07ce100c7e781e900620684105806b223e451a132cf1710a2099474b5237894a03c2132cf1702c641cc0619017009a11240b6907508b60f1c0aa8f8302de15fc28280410c4a08449ca87fd114e1ffc417882b094a066409583e104ca000c91b416d82da50146d08d9d02da3c5ca078469242a05e49eb90170182010483493a320ba509483b844f014650a67e7820903424feaa13c11d25614fee01c93faa84b3c5c0b19073274641a41e38da11b3a05b4a078469242a05e49eb901724de091c0b581551f06141431d806f284a08249cac625114e20ac4259394a84b18ec82e8da11b3a05b478b940f08d248540bc93d7202e03047e783c30b92088c53c53a382da3c5c523c44925b105b674b8a4720ba00cc9f8816d04123f3c0d092df0b8a0c3689c81b682db3c5c0aa830d079a01740b190731f06141474b8a4720ba11a42618401284641dc020844f27e21e1c20180331b36367c05180c3202e4e8c443888d112244648a7880900d60004004804900960444095812f02da061c18782bb0a5a14ac45184850d321d2a9d1ce9700664e8aa11d155111e221c42491191e2e)))) (q (q (ReplayFast.packedGroup 6 0x1db437586e90ec6021c85b8445007e0f9a043c7630dd61db43768771100a535437086e900ee1ac401e80f1003e021c201841d23664d8430585fb158901dea678ed7010201dc1f290b729a22fd2a6ac13f01dd2fd68748f57211a53540408281201e08ac2088bf4a9ab1a6c82b54d182c603baa67c90d216e00cca678801101a5342a67c1d9299e534e077853d09f5533e019840300d6533ca68c0ef027e058c0478f56a99f202c88c94c7809a435400480ef027e14f40ac8fb7275e43e426184f4900b1dc43b687630dda1bac374811d298e201448690b6900b423440294cd029a3d5aa66c14325263eda402c10d1dae5334402922910022034019908d011e3d5c87480c3089a043482b8163074606742bc85830a82143487c54cd83b2105400054c78eda1d8c08e8ed70dd21bac3b8908d03b20434a63840300022004406890d216e00cc48e8f57029a023aa65c22b0129531ea6390b7299311141ef54c7a1d23b5c08681d908260004400880d123a3d5c0a6945aa98b28cc51a83d51475530e0b280eea9831b4437b54bf8a721bac3ba54bd87321e7aa5dc44d02ce029aa45ca7708de29c25e0d48b1782180c5df4bf597e2182c5fa519385360a848c954b9a9323c3aa5bc54f096d52d6209803300d152ce01b8090a963104420b8cb2a5a70a6c15092d2a907520ca498ea4a95f1dac2a154ad904e22baa55c5bd295310441ec54a7907a2092a52c08103e5528e2089361806e4d82a50c5eb0801527e347869b2141527622084390e061c0433c549b846208bc7dc5499a93240741158fc4a93308941108fd4a92f087c77e5495820a00aa38ac71528821d344518918a1ff17ac87f5493882a103c84854838822102c20b8ea2a8ff520ca3f5491888210cc327548f8db20d0c15387530fee244aa46c86d1211522e30c860718d92f6630286170c362f628e1c03723860f5aa44c7030e0219baa43c05f07f91fc61e287f0a90b16f42df8d3ea907185c30d860d17ad52061f085d8a8ff51fc307861918cd51fe5e0860b177951f60a48505025551ee8a8852aa8f313fc22b8818a8ef473ca2d5475899e0fea2a4c80f101a222c45583d708e212042bc85438a8610cc2a45473872a097aa38c10701fe021aa37c03727c151b60438089038e44a2a35c0870112071c09053e780764f9a465c3d7119614aaa34c17502e64f5aa33c44f221151962029336a8c70aac07554618c4a0812a2fc04d07dd51760a4945b806e023aa2cc46b0175515e10e8a2aa7cf113c9f3465988d649ba328c651086a1962a2ac1c703e104e628c81388e4f00ac8f581cd05ad1c9639287270885514e2eb85d3271b011420c938ca8a30924101544f89fe205aa26c40508e1512e1e584450885512638e91c4a88f1b5c294874ca88b0d741de544380ba119405d54418e2a1e12a1fc6d705ca0cec15351998da21ebc8cc86f6a55f04c4957543d8c5e1952a1dc7230f3915f627f857ca87314342338442a86f00d41178090a86b16fc88b4623878e188a888c791222150ce0a79209266d50c61cc87a0a85f165494d542d88fe4d2aa15c43b23c7478c2b683990f354dce31793730885140602684ff0a014fb69f690fca853013401983c510022254455806907de11c40878583031a023c8dd880f096e222c36d83d8a84b1104329542388821502a10c059077146668cc83aaa83301040b180a6a82f124424f934aa813055487e53f9a7de4fc68e79336a7df00bc9f0c14f011d4ee69508470a59f119c96753b78a0a14aa9a4c6590ca61c949a45307842a068498353ab8fde203a9c2c4ff27014d76220864e9e2f091c05e42658806108478b816d04ca3a547408455078e030c93d8851123a055411b8e991cba4e1474e426584ca05b49ae90150d1a41bc9d1c237273b030c4285395a28a22a29aec5af008611549ae803103ca06849b28801100620ec45681b7266e0824053885102c6030c80c535da6ba3ee29c2c625266e4d36282934ca6bb1a340618851046e3f529a6c7fd11514cde2c48470a59700c40f281a1009a11549439364908321044734623a226188ca0a52a1901222c2187c30f07e13c5e21080451e2d3e0e22a8f829e2f108425283e70b5e3a5c201816d1e2e3c547238f1d009a3bc401881e526ca20043ff88031076224c4568d9f2226082478f862f0caa115423886970b123c843b38f18802b20ec00a81b901964a8278bc4a502da3c5c74a8e9d08aa39bc01a82150122203445584710d2e15e42c185891d423a6c9dc8e989e2f0f9c2d78f1725954cae10a91da9e2f00bc22a905d0d2e3c5c40788ad011e11c409f8141029e15e42c1932b042a3f447ec87670a914cae7c3921121094b2e7e681a1254b0794951c215222d4a6e3b3853e9e2f115478b528790021ffc41d8893036e17ec1f8505d88aa00bc9a6905ca0ef225c45650738c5e09642358a31266e194a78bc04d1006225c78b505d809a200444a8f16a02f11a42b74f83809a4e140474f1787e2181c59c4e978d1a05b26ced1cf012116d62828818861f1804898416d8b6a3a5c1878057079a3c5c01d816d1b3a100c80b842f089a0ff4839814527c23e0a80bc16d027e3c5c2da8e971f9f00ec06080a09b3b16d474b830f00ae0f3478b803b02da04fc6ce905d202e10cc226844f20e641dc0a28f8301aa00ac09d819f060a) (q (ReplayFast.packedGroup 6 0x420c226929d20e14da6226816301aa144c9b494088e37156c2cd84730e364e8296fc58920e34234833841320e222ac44492deab5f011c2cc55ad82aa03542cc52dfa11a419c01992df1fb141c6238845508b241c4847805d0d364084ad5c0c328b156a60aa9210a53b160c94e9088a623002c0db508d82da4c44346908cab4f01743c355a5878e13fc22d87fcab4719cc33883990c6e567e2b2879c8c47103c3115311a71a41c4988959eab43111c978c04525e1567e9b28fd8a6234e34838804d2b3e05b422a87ff112653c42ee8803115a1ffc4508455088e4cdc8419311211e18bcad08f8b266e420c1e5846b2872512c84484fd0b0605bc2ad87810cdd5686289846b2895567e9c6840f20e153262958457229e5322acec03f08360f82923c445248d0c3618683d8ab37160c238559980861274a6f559781aa04f2acac041014d4ace9598890a6fb13fc9e84863881e444a33bc055018a51621abc357264912ee07c937d10c612ea338c677087619c2ac9c44f014d171e18486290b8d564606a8134ab1f175c22385d2ab1b1e7c8c0838d06dd562e38c874cab131b5438c863d0e951b7636e82a69dbf4ab476f54e38a9e538aac3c5252335561647e86f6ab0745b4484556f834255baac0c813012155fe27380eaa22b44546cf557d85de55ee3769174aaf31b4c9be55779eae55d610b8f00aae71b641534203922a1e12097d1572232080c0ff842b001e04baab8c8a311f555be04891150375543e282950f237e024aab6c5790ad91be638e86f8aad716bc9b055698c1e4d82ab3c38b077955963c887e085eb0bd43739174a46702541a492331021558e3b38240aac31da432a555f8ee61952a35c39528d546d601e91b4aabb1b8c388551b8a0a0c24a8d919728a1556e1b083beaab3030448e5557829e024aaaac1a1225d554e01a93588ee31dc436455518282023aaa7c2a70dbe1b64297554d80ba00aaaa5c5ef05ad55260aa9108aa8f1b2493283d12871551628283092a36003c78b554382ea03549de54518c525142aa0c46500ba23bc1fd816b0962155aa9fc44d253954f60649442a557118495554db8986536aa9dc2590186510a8acc3090c524562a9cc10d033954de282951aaa6b151c26e8544aa6710fc0155531a12e42d4a97c2592885516612c9458aa5b005c04f54f9805e53e2a95c0210baa0ff29b2c03126c954a602b83fca5ab16842f8406da5aa01b2a93c8ab101a548aa92c0352a470854048552186ee21a2a8fc04d081e4c448984429884e0044214951b061220a6414951d90920812a8dc309029604baa8cc44d02ba021aa8bc15124bd54567c990af2a27055c908551181a60454078550f829204aa8a8d1510125543622c8457216150a622a9428a84b10cca12550b807e0f92a84c29506fe21aaa83c46b00ba17ac1fe55058066540e45588a9115a22244498803061e0f620d7c51d062a06baa80c62f089650e493a8442a9ff189410d8309085a205c4138849025e003ca30514d80724534447884911ca17240d082170c4a44eca30864505460c1439b8370a9fb14140a2812aa58700ec22492c2a9f705442bf84ff235953e60a680949e2f44648ab812d03fe05ac78b54f78066104c1eb54f5a4de5044a3554f3806e0f5aa78c04d07e123a609f88e8a9df053c970c52d25c2233aa76c0d908fd51eea3d80948f0f0f3420c8786a9d746fc04754e980ba539e1e68786a9cb1da4328542fa8f6024a350c50d091f112ca174489891e1a8424454e381fa1c22a70c5230dae123a9bec2e10ded017e02f937ca9bf11241f054dd82ee04f2a6dc50d08c215b2a6cc04307cd4ee69dc8068a9af01342048068a9ab17149b054d3804a006c07854d180fe0322a66c38b05f1367623882091b3953264578470a4a305d493850f9915643e2926c3cd24a143e62088470966b0504a2d480580ba11941fd453b81fa12da17cc2f9077901de3b68763100a01dc08e8ed6835f493409d40878076028203bd0f90a76201403b87710eda1d8c84686ed0dd61ba437081af1eae021c8748b35021a024440788031116532402690d529a242dc59bc41907bd06be29e81ae966b00b401994c7216d06be84694cd035e030c82b83bf07462cdc59a861315dd533e2098470835f28ec5168a29035e403a87cc76d0ec6533c37486eb0dda1dc403b88050dc2043487c908d1eae053476b802f010e025440788031116534c8748f571dae5354201841307be42daa6ac02f000201a402690d50c1e4d84a3f8419216d534e76b8f57005e111487490b729a3104c1ec860f00015326a5a8069216e100ca6450f9821a4234a66844d0082058c949854101e63edc28680cb21f24ebc0b79119105e06542c190e8a99f047440254c7888a0f9aa0dc16b2215201637686eb100a03ba918c283077d20163b68763100a1dc484686e90e6e04fc807890d02c6056485b8f571f6e00e404380951026203c43c888b246200e41d19057018a4b7c76b4bf5901e222c562c03925bd20163b68763100a24747ab48058ec61bac3b686ed29aa01dc374890d216e00dc047880f1116201476b92df201d201601e941b0109021e115900e80ef1dc43b687630dda1bac37486e1100a01dc48e86e10ec61bac3b686ed100a3d5c0438ed7005e53540ec808f1016203c88c880329a6100ca6391f6810f) (ReplayFast.packedGroup 6 0x72c0fa82c305e20d640be84bd159f0db40988372897b1da4a1d435984c2196c15a82b7016218bc91381cb159e093c42788c1153a07d4178816b2abe11ac33a86a905720a54149854b02ee15ac1ac8d1d18520fa425e4acf953a07d417e82f1050a0a541498c19182e2b3c1ac818b02622c5a058ca9d006e091c0588259015602b469e8ccb1c3616bc8ad8e238c521a0c71e4e1b806e50943288773193a3576047881310921a0c9574ccb99964a946ae4d3d806e34f26d9c2ef2acd34f66688219029a0244afb88132b9e3572668c295052e00dc6d98d3d0c520854aea4497892e00dc2a285470af212041ed88911116205445680912b6a4abc22c94cf19a1352e09f9495029e05dc7118df91a9638a470d950f0b2e08542c68d298f06303268ec299052a00dca4a808f1016203488c88ab025234a4691944f1a39327664e9494a55f350c10a95ea9c6b11646688413299e4fe42c68e2899a31a1c6684c9d827e43f2593c299052a00dc0a0808f1016446409493af02d602fc2348e350d063802592c28905160bdc0fa4aeb8526194c328842f08961ca4abe80bf2aa24abc592860f15d50d6654e81d903ea0bc417f83590b5e32721acc2930ca619442258359292a2c943058b26aaa305340a78da2a0d3104c9fc4c9d993a41a46a14c9d852e0a4c01b8c9d0372348c41f81411026023a834cca31a1e104c0a09360993b0a5c1498037037241a441f84131026554464e5495829e05046945069852e0a4c83481b8a603101c1ec52a380aa23c403d94949c1b00dc0b68e0d1bf20864aee814f2601447637485d69c7b0a5414b8207108a222c1ec8403080e0ff46ed4d31822a4ac254ec6771a62112c54e843b0caa1d9c71e86830d02384a71ece0d0d2e38f254ecd31254619dc0628055052a0a4c05c80bb072a091c88e95c10ece45ac4428a9d1506461c54c86830f56384aae0c44b052a0a5c32a86510c4211042d78497040d447614a8297006e36cc10c8091223a07fa951cd310ee6112c32a8651088216bc24b95e7008e1dcc22586550c4210ec14a8297018a02ec12382069bdf22ac406946e9a635704a2e92a31a620f4c33b8c97086e10ec23286530caa16bc3748def2ba6015401e80d50056575e2d285d69bdf38346d98def080a054c9b055c1abae4a8e69892a32bd956361ec91d5a3aa3e2a951c297018a19dc64b843b0ca619542d7958d03b2570434192a31a85570614b82931c1a357420895c0abdb19dcaf68e22abef00dc047881310f20a54149822b29e60d242d795f38e6e1942aebc0371b4619dcaeb8e22992f517414a8297192d563614a8293051e0d441af8a829a6310bc14a82971a62517464bc055018a325c05d8629048e081c424881328dd561e2089469829e4d82698d5f30d0619dc7114c97818a015405c86770522325ca348d30aa37031405d430d80720c328acc14b22b14c1e01a9306a3330b9c8cc52c780764b1a25dc6d30975543e8d1958ca9371b7cac35493841a546aa32c1492a1d513e22a94649f0700bc7c1522da45a53629fbc457289d4b6e01c92daa4ff051493f530b841e4c2a9f9c46127ed4eee23093f2885311a49dd4013802610a2a2ac22929352f6620b949297832f645e0505d881e4172a22c2ef28894c5e17f94548b3f00e498b43c98792167a068c29901a11fe614c87f8a043113c8105511807a544237cc3810df1528623194a0a1ff118c87f5449870251229b8c51526e1241e2358906a237011488d5419889a5062abec35f2af9537e02194dea9b31124a6c55f588761952af9c44b1bf157c63b98650892f00dc42288491116204c1ed945b027e125aaf7c773089608d432a55ed8d0637e2af5c295052e57a63148204abcf00dc1e28299052e1fac9d58887027e125c1ed55e58b8a4d6601b9358aabf112caaf55e38fd61ffc03555e19af2577e1128091211f204c43c908eabbb18a4ae655db8a264932aecc4072225575e14a8297043218a4aeac091223a0812ae9c6831a4557468ea83d8aa3b204c314951cab9f18a442495cca9e700dc11594f30121573614a829704320812ae5c15926f557263b99070ab8f2124a305359a6b20884a79c813107e53caa3cc4ff0aad43e6314857b078a51e487c51b7a36e156aae2c3d525c5518e08f9462a11f089484755c38de21742ae0c215227551760a4945d237e56fe14c829525c94eae14c8297006e4eaca2d51a5a34a19baadec0d52a5600aa881c5a1220556ee0f281b8ab73202ca3755b7883a45caadac2151ab953ce14b8293006a06ea474d4f311d2516aad9c3c523754e2e022938a8aeb010c2ba521382b2484a8f0c41b23c156064249580ab630a5c14980350365423e14a8293029a423a9eec5112789423e1d18344a11b0134a5a508988aa1034a78508388961dcc838817d20f714349ee50718a26057c2a350218472028a750cea120f53c8601b932e9d431a6c810908f1e4219dc75050678d3605b241ec83d10893f6606e802a9f17115c2bd84709e434234833803320e23c840b684131fb20f649b0888b027e053c0a088ad21063e2cacd851321fa05dc844508f8d06423a7ecd08d20ce17147ec559b88ae566a9dfc4ff0a594a960d085c525494e963fd89090e9948fe1e7923ea5bf00cc10e93a501214a7630094f0a0e341c483d4019803200749df5071a5be))) (q (ReplayFast.packedGroup 6 0x100246ec0c52886095447784650cee01540f688dd00f60ff41fd86bb0212443a46ec1ed018a510c12a825111de11941e6867700aa47ac46e80e108021c0c2ea92a2993b06849d44c9788964d0a617c14f25c530b6225864f088214fa613c44b21f61d9c9ae848e983310bcafa4ba788ba517a58bc45515d70134a824a9d88d209643179248909f5744acd484d88ae1d2628587fc8d533afc76186a789fe18a49e846a3901e200c405889308b64a7459c4581809a576224bc50509fe3e8a1b8c0c5023a4ac40f6834988d20154062941e868b142c0b7812c857314b4298842307aa11c215bc29b053a0dc215ac2a1053a04ea14cc58323f50a5e05c81732469093e2d7932680a70a64029869b057101962c0847080a7014c104803701220a5c409887910920a640328521056e0ad414a863b03fe57ac127884f109a228c24b86a70d460a54149816d029a0d241a283a50e91125e43d85210d521a8c245841123850a6614c84968fdb16bc327449780a608d469b8d7300ca1dcc22585c5092d0ae654e816c80cb019414cc69b2bca350a032c05304120ae414c82b7056a0a5414b8037078a0244409880b101a21243f588ab00ca2bac11a8b17174e5174ae695dd03fe348c212824f289e1624a6787ed109d01960298209006e024440688ab102602340328b17183235cc6b1944f1ada309c031841301923e2c47781771afd309e01b83c5052e0a6440587eb10262124029820905720adc15a82950fda213caee824f03fd30660328053041200dc0488813162e55441e282970532202c3f58047101a22ac408914f101e222c450887910920a541498ba7069230a460c8e0d1c02573412c846b0c5e442c33a84ff0afe10940b587810ab53066aa88c19184d30a62348177017209dc05f4c27984e104ca7b852308e21094ae64c279946330ca7995c51f15306664b8453182f104499b4ba7806e024440688ab1026212414a829702da33442c482050cee1094a678cae962f21e442482090d4e0adc15a86a3052a0a5c149863b1b4605341a483452bba07fc1d2824f0e92228c426406580a608d403285c51a6d2a7601b95de903700dc11092ef2259019614b8293006e0f146bc814f28de4eac9b08813107e01940dc8d3680cb100c02381d900ca45cc65442b38a3a4ca2058c037162e0f62029c053016200dc1598c170b5e02c4208803707b2224440a881a85670acc02985af01622a746134b17a3724cba54ec773089616bc058869b092f0f1454e8d130282125c9d5936102de011c2018405174e35fa159c053016230641598b17056616bcac34c1980a63064a4a8c291bf251746914c298b5e528a60cc0530b5e02c460c8c279ae64d646a14c198b5e02c401b8c191e42203c44594a8983300dc6bc946f029e03540ab880f26c2222c20983db195212049bb4c179ae6577c0b6481b903602425d3d4e71ad92c9e0bb9212962f35cc0b6908f28dd2bae689945d1af12a762509070905b10cc220865682e3100ca7340538162194439b8171105a0acc0298d7302da0a5414980371539014e02982b2953b08940a99232905b02c414a8297006e112c32986212baa206e10782191ac51a7690981592a850ace01b95e11b4505c632887690ee61cdc0b88e131bf25174a37814f1a4620440ab914f242215f470041718e6e02c434e8053a8de053c2c480531022104c9fc914f084614b2029d45d05720acc15b82b5078a51bc0a78589102220349d59229229e22ac296944f09fe1fb4029882d103605c408981948d3b1da43b98d790d3a38a224bc299052a00dc0a094eb02510d6623480be820f10bc21d865681671abc35e85d6816302cc14880b11a7a0964235862f244e516433a8289051602f4083839905ee443a059c29101622c5c54e80b311de125c66540b3852202c458b8a9d0166510c14481d915d6332a059c0b3016a0a440588b1706b2456c12385af153a00dc7118cca86b302c41e294250ca21dcc1ac8c9d2756011c97a80b886b302c43288291162e2a741ac4b1784b211ac317922728b20a2414580bd020e0bdc1d6910e95a32cc430c8aec86df12442a340e18e0a042416b40b1953a02c40708ccb06de23dc24bc68315d632e40f28d4286df2a740708ccb1a7a02c40548b2706b219442d795d306de0a1c1db8ad10896057c289849686df02c407080a9164e2a746658d3d06b21944ae98177015e0f4c0ec828522062b3c37881570bae0dbc97c8aeb0b4610041fe955f15a213443f24aeb806e1a0c65c951f1bb52b4601b8d4b011e204c4068849115638d49574359999600dc3b987691a963572070c0b1078a18bc913835901c2442c00f804700b601749d59183027e05040a69425026e345a070c3590c5e11ac0588675244e0a5414983d301520e64070828715a216842eb86af0dc61bc49388c2f0c322e9a568c29505261944575957d185a183c5d340e187322a7414a8293050a072c0fa82f105fa0bfc0708651287a16bc2d0844b2b1e5544357936124e2185c61740e187320a54149888501c2309c568819118550d66317922701620f14aaf83592216011c02d805d2756460ca128c9c86b318bcaaf846b016219d4a44922707320d6414383b3076e2c5c25e879d0ca250f435786bd2b1d2c5e0b5829102ee05e4aa58d1c86b318bc23580b10cea0e649138a9d050a) (q (ReplayFast.packedGroup 6 0x593e2508542ac9b0e1c1a88884860f0c1c5f1564b8b2a1f7ab24c45b0e91591e28487faac8b07a4a8f52bb806e4aec99754eb828253acb1d56438d1e0fec1f68ff926af08842e29356ac8316f420387f0ac7f0ea40ce563d880e4302b1dc141275d0fb620883fb07da1a6c3468e8d254a3f12b1cc2ef05ad58de26c8400ac6b17141865631901e482644595dc87db0fec1f6869b006e501490e904f2c624824acd563380aa45ca1f6c3fb0d36487481b963107da5762b18c13f0282053c7bc937b20910fb622a8037011e4d84405880d112622ac238944f2b3615e42c69049209e415c28692cf09620fb2b17c05d08ca0ff48dcd44303a646e2b16c2ab01dd58ae22f8748ac5318a412481a11b424b22b13c00f25015896258816b28f148be401922ea69b18a49a6562388b23b42b10c6a71151587e9458894ac3b092431481a12501586e1049544ac231d1c0a5852c861f0134019830eabcf130c2b8551d878a4a2a25dc38904bd0fee1fd951d09765844af390411f7e452c447883f0b9200cc10b961983ca367ab0bc5bd11c70f644718644ac2b034c015525f8286497a185c143275e0d1418580cf2741579e34795e6a4bf497c41888232c09584e1e288930a021ff2893c4850906449ab08ce870d1e3b02ae2c38d0f3d542624a9508897754741fd84bb2b8957e6acd9046aa8f1d5c3b19546aa8b052caa244bb8d1a12ea6c2c731063912ee34d84bb2bb12f460b7850b0ab512ee34d8fc508d63a3401983d31b0a40dc02e81f307862b140f285c5111e2244427883f0fe62024827800100d6130c005840117a206e42ee861f0d2e12ea6c2cd831b0a115458b959b289e533c82790490af21634226850d20ae4b3c3c895f92c1f14fcb06c4cf0fbd582e58b94ceac1317bc2005607828658161848344ac0703540be550981ae4dc2462d509118958061049418abff12fc9674b298612050c594541b808e506aafec305068d57ee02e84c3080157e6226850d259e12fc3ab80772a8d4e7e239939f233557de1e684650d3957d622681630a8d4f060aa93c0abd711cc5f14739832a032c39c551daa3a57ac6bb868f1c1557aea8e83fb2bd61a6c6c295f50cfa3622afacd850cb2091c93e8d3aabd75474681869519c154761fd951d2bd63c2482095f50cf6410aafac659048e3efc93ed27d2a6957b6285933d26b957ae347951d07f6579e7fc9139841644e2a8ec68d2a394ff61239534859f0b3c9fe55e58a0a4a02aefc45508ae40d2aedc2a1053603c2ae9c589208d550e00194fcaa3b5714a8e9542ab9b116422a90d2aa875794ae9888f107e00ec06095430d361a0c82a95df08d628c40ec941103e23f1416180390b8a06840be81b70412084c04f815b2039550eae9888f2b9a076441f803b01821a6c7e280390b8a0684aa181b6a2471e4489155cd88d249bca07803b01820154ae6825b2bb5573604281212b9a360aaf2d31b2bb5574eae995e18d3640daaefc0c1284d577601c9308abb71a6caecc68320a95756ae7908aaba71a6c2cf8fc4ab9f058404f55cd810a04848f58d5703c6248a08ac03d022a034c07655c58d1a570634d8f0eab6b566c78655878c4a1d22aa8c1570275552e07f82d6a4bf05bc92f551d80aa0f34a8e80c1007647aca0355438412084c04f8161203954d63128217259154761fd868d1dfa00e42e2884f280a3d3aa8dd1952af153d62829358a9e71a3478747e38ad61f8a930c16b24c1497e0a1925ea95305ec1ffc25d11ed0fee1fd83ff1a3a52a465e84091bbd52a62098405196d34762328d1c87ff0fec3818705080601541ff8411080e377aa4ac2230c4a525295ac46902ee4ad409e54a3882a3a1a919c41124655256424883f1b3e099c964541f8a0a507a1fdc3fb082233c4a4a8cbb081237741e6805d008247aaa4ac055007647ac1e69473880e3772420c6251b3e2104322545d8b2a150aa0fc1450a551dfe00f844d02ba1dfc05480a0a8131474a045381a70253ea9b4c4a126d14e169c294faa83b09740bd910aa7eb0ea42c28198a7a3569446394faa787163c226850d02ce15029d4c5130a8d4dde1068143061251448cb8344a6bb05bc2858556a6b3050ca7f534381aa055407652ef8996151a963c5192b2d4abe9fa8442a37323bca3994429043057c2a143fb87f611942088407104240c21fdc3fb0806104491991b92547101c20a8eb0a467101c79851b980aa030401d94f487f7100c02e83fb07fa104491992c7237147ee0aa9590a37310548fd91b8a53b1134aed52339e821a3c78451fb8d1e3a1a8dcc4111d81423e0a681988d3b144c34e4f858a264f0a71ec58b1c6b0e940cc4e29887210bca9a4e2384aa02f470dc38b0515383602a951a9c0302349568f849bf3565c0b44ddb80b250726d1c2151a8935fe10a8ffc9af314140a4852c9ae717147fd4d6d9fea327486e4d5d82ee442c6a5c01f027934f61e68421125534de21984410ca934c602d92349a47095405e4d1d8e061c1402e84009a2f04fc0a68f85242241f2689c09523720f5a668c037028e0c24a8e80949997141427f8e669987116422a8eb89973115422b8eb4995f08d4af844c58aca15ac27a410b80b205e426280d3022e042a654c5c503420c3246ec8dd018a510c12a825111de11941e68055007a34c495891eb02364f5c0708ca38e06) (ReplayFast.packedGroup 6 0x53c104803707a60c6cb0292f50afe4ffc2cb848109ea59ac8d38650944b5afc03d825504e600f408e83d30ee259e40f68251041229ec6138279083a00dc1e28055018a19dc5128469017205dc6b9808f2376203c240888b2bb60dc4aee86831ac135ce0a0814f2d1d289618d92f50b2e0a6454f8a2508e1309e104808d078a5aa4145937b0b5e1944a128885184e05a4700920501dd309e1e280d50276598c0784a7b83da047401e8055018a112c2508e2926ce576c14582b12a2202e46b9817c944300dc44496ae84e701ec12887712d7e031433b841d0bee09cc11a811d2cf209e453d8a2114de062c2fd936084e701ec6138055018a11a405c81771bb60954046967904e635cc70091bc9ae7047401e850d0b1e128490195db11e1309e03d82470ee25afc01b83d3078a19dc989841d0636309c71480911026202c4078849111635b41ec8d73193a1a9c7fb4e29846a38a2989c07b048e1dc4b5f8677083a0c6c9898c27806e02448e9880f0b12160c613888b2d8d4c4e01b8257012a204c405880f1092224c44583d92bba35cc31482011fd2178c9894c27806e470c04891d30902203c2c1858d11160f642d78683184d4bd63b4969f01661e843f284e90fc138a60b29698856310dc97a8c190dd2175c35c85a52c2a0b5a145d1472af61942082c5950ece1f9205ac439016a04f203dc7712d7e487402a80c50176510c21784390562082403d967901065a54b42968b1bde5a34082828a9bdf37bca274105894205942a3957d298501ee1588055018a02dc05d84690ee259e403d80831c520864082816cacd716bcaae83d909ea221c25888a128f1581610a8ff69c531dc40628055017602dc2349679010601ec0828e28944b2894455818b240d38a6b5f80c500aa02ec05b82b12cf207b410484391c524dec2d792f4a6f700dc9b0884f1a2f053c68b4e2984125b24ab3828a8563031402a80bb08d25afc90e86772cf207641588e291ff20684b624e29806e5b041a8c6832019090e01b808d04864dec04a880f11160f642fd8a7a85630314a2187712cf2020c0f581ed00aa02ec21b803d23d611a421d8439085e114c05b96bf006e0f1433b82b1046a59acb0283510122202c407888b2bba3fec7fb86a71fe90d460b287731c51041611a8439020a0a2c60c80d506a25542b02d1d32abe0a62158c037056205b40a680951016203c88c888b2bba35247fb88772c0a3d8a158c03d006e02348e1809123a61204407857911160f642d7864f2af603c4077951101aa035c0b484c92d9245fc27a4105846a0a2c97a8c1907160d94158817d020a03aab35c2352cd55b26250848ead8f57747ff56c18b8a1a0c42790f69087439c7fc88432d815b16b1a8ff8ad8701548da43c98ee60f22b60d5dd1ff15afe201877180aa03148da475f8ebe1dc2b45c21d2d155a1610e96848533162414c56bd8b164362b4ac21d2d292d065a0860316855aee0a781411cc94dee09f96b126f65ae2094c129025a003c2158204ad7305040a68f86ad6f0e941a3436786ce03c2b4ac2192d295ad6248847ead671a5c76b51ab8a1a46aab58c14d029e41fa1fdc4a107f55abe1ec85af0ca15ab622a944cad070864b4156ab84323a82b4dc44b0ca234dcb4d8544ad5308640b6475b86125a9a07ac44b26de151c3ad80f4ad4f108c2129294ad4b06846685349846a19443b79348ad47161c3a082b8a39b1d042be42e98292470c24180370122203c44583d90db6200c40591191026212409795370612003c00480cd24aa081403491cd070618b42cd82e903822f8ab50c58d23a55a7e11a94e4ad3b11042a345318e8214c2b4dc13f2ad55a663b98caf2bde34dc318936f0bad5a5e0a08facad2b08547ea5693842a356aaf8d3610b5e57c2b48c2151a910d4e1a980f2ad1f08547b2568d842a4002b45c2151fdd5a263b58372ad0f57cc15c5685842a3fe2b41c2151cdd5a063b9844b0cad59fe10a8ff4ab6f015cadb567d84860a2212bc14d02d9094e1298256acf7055c87e5679818a509ab3bc46902ee02e212bc25705ad4ea60a6814f1d314d9e9098f8526ce4ea2acbc1772b2d58e614d9638aceb52bc7315673821e01a2b38c893101546468c8808eacdf0c24a30800f0251597e88c965f017d59b61db8286acd70edc1455473882251cab34c415080e3aeab33c51f08855996353815325fd210e4218c9ca9ff142c0a394fe9a6b17244714d339a6634d416b5663890204fc8dd56618e0219c2b2fc16b02514d462d79350acbb1bfc38087e6acb7087490554e780be539ab2cc7070fd1595e1849254acab224440a94b2a6d700dcb2a936b1121595601b94aa825f0c240a3812f25fd49de1e6924d0cea50e42889276ac87047c25384faa353127c8d453f5828205bc9fa52a98e7a4aa239cd63b02de1ce2689c0370a7e1514240813f1a250f26289815f0a89068e0d183c8a75305649d456419a3a378aad7c01f2b5d4efe2bf93bea95f0c147c248218ed62082a51c309025d07de0e381f69abb14646ae48db82ca150a1fdc165295d0fb61f6964320820fec10e83ed2c86590402e83cd20820fec01b8fbf0b92236c20194e7207e528c01e917303b2445c007819f29d600ac06a8f72ac830fb4b21904107f608741f6964320624104b2083faaca70dd45f1560381a6580ab28c59509f5))))) (q (q (q (ReplayFast.packedGroup 6 0x141418488a710960d220edccf319de102401c83d709060f642dc85cb034218a4026845d078e01a40358111021e076c126884510ce0d242818306849b10241eb84830c52013422e83c7112e1fbc28087f92502093415d424b8c52386c0b68f3d08ba0f1c8ab86a70ffa45641a48f3f09fa3b941828177035337e490840d180a60134204803908ba0f1c0d493ef029e202c40793612376224c45088031116172c2dc848329e22e9c034806b0df603420d4c05301f737f40268409007211741e3865b2cfe18a40d091c30122204c405880f1092224c3fe87eb1006222c6b6834929e22e9c23a80fb00d20f64126824b0e4217a408885cb17c50346b0985010cca043c0d48627224e1fac355857f01a205bc2ad4707807201ec7268ebd029e1c1c44cc45d078e18a410a80951026202c42487fd069213f428283052702398a383c07b1c9a3af40a7816d03d6204c4058849045611741e3865b0d5218a4b5283490ffa398c18284fd2b2d0c2ea61867b17e2095c714804d00723d04093c45d078e5a1404886290342204c40588490fd61ff41a48127060a3e147d242578a42095c0b684090a4200e41f4807b061610842e285e303ca16040368899021a1fcc30f84a10d021c1cb288f4486170134204803908ba0f1c029814d2376516c9b0880b101e172c2dc91191126200ca788ba700d201ac37d830a84af05b4026840900720f1c7028e091e82095c0f5880b101e46ec9b091191126200c2e585b9174e01a4035830b88e6466c08781a9117612dc3f5830b01a12fc6a61867b07d2196c03d8ec11c9a532c0b68235042a544421085c50bc62fc496a8bf2aa230fa495154cb80f6053411581eb10262124b5296750691530e03d91ed1d4951c60bb92c6a7030354aa852db86120d22311c505009a117431151ed80620794a8f51138e7e5ada46ec407243919de02692da80331134a00851302ba0062036c40f009a0794036911286e30244062c80f016b200c9b2407b816a031433b807b1baa23746848e111a3a37cc22a840b1ac2549440688ab266e488471340c5818a0dc246ec0b50d721ab49f384490ba6495a1b8c0b500f61a0c6e140b580f6015433b80b506e24bfc6e9437186e202d446e80c5818a07b602a81ec91bb01ec33b88dd21310dc602a80c503da0dc2706c15524f5236640a88d886e30f1c05a807b018a19dc7f2803d06e242c422d8e0d1e5a24749f393d7215642d483284ff0c4a4e02706c67700f60dc485890a3006a5afca93959a816b01ec02a80c5016a4bfc69f8e0d1b720f34a2191eb048e00b401d947119cd383603d805525fe34fc06283c708ba00f48f591ed086e383412386290342530c673891d0142028c6e381550412579468d54c3848e34fc01a9471842a51c297fc3cb007e47aa87ec50500264d6205ac07b018a02d49f38055236a107c341867b214121368ac88a8816b237403d8055018a02d48da841f0d06424232ec50b02de050422f94eb011e004440588a1109a19742ad40b580aa031405a81ed883e46d20f5c035299502d603d80b50d063c9205ac07b06e259e405a81eb0d06427a0f5c6290d060f1c7ee8f8d006a08540a0964925fd02d60f581ed007a015406280d510ee0a5c05b8437087202d412a802b21fa069c0ab86bd24e118e62d186390d5e174aa38c6292b024b22705c60d0c36367a6afc217043a3bca1a4c1a12bd109ce118822f1f9507e610c82151f9501ee01e88dd04e6031433b807b123a5afc0fc8e0b201a35846af8ff120061894b3c81ed06924024ad288c729f63f5c9ebc2332b9d382e01c807b2d7e07e401e8273018a19dcb3c81d91c1616f48a592f5911e20fc10b8d9e9c170684b1a8209042657520fcc67b04e607e43418ff883f3237433b83d32cf207e40f68273078601ec062891d007a0f1402a93d70d06382c86d83492bba4bd487053d79bd647ac2e285e3141501ee33b807b27ae09cc7aa868d1e854f5e139807b0d064dee33d8f40a62710442038fe8a5eb1a9c4435205843659ba8dec4112c79376e8a794fa94f7104420390be856311a46ed4273807a0ac4706825504a2015406280b9237a08249f3807b07a619dcb3c81ed04f2481453d911d262647ac139834919ea1a0c684511d87a210c421f8655223a194a139c3d304e64bd49a3cda326f63d0a902c03d00aa031405c807b28e248143419346a6f71a047a24f1584263c5270dc21302d9368e3418da2856346f410483d32cf207ac0f68055086e00f48f580c50562095470d80b6a6f31a0c77f53479c1a095433b8d091a0a4f5a902ce0d04aa33d467893d6a37b01ec9f38677237a59e40ec9204a62747ac06a887700561ae40d35205a40a32a43418ef6a37b23748de520599523bfa1edc88b07b546f603d92329c03116422b8f509b471a5c7ac4c278caa194431885d6944b053cb4b477188ba45121a8c1411f5d09ceb01817d02d20b0c07f934684871c1427a407b84e601ec12a82472d7e487433b824311ba59e41a896852d261dc4b4588f11bde034cb46884382ca4de21a8c03710860244407888b2bba0d423b8c2151aad090e139807b04a21dc4b5f921d018a19dcb4a841d0bee090a139c273041201ec12a82510ee25afc1e98055018a19dc20e803d023a59e40f6827914f6309c5128da3056202e40b580e11c025a441b84e01acfe) (q (ReplayFast.packedGroup 6 0x34523ddcd83043a29da1b5c76b06ca35ec0a78a388483233466f81670482359453788ff1af616240a78a390f762afc1b58a770d2e36343b4821d1b051eee14d8a8b05b60a7454a86b5057a2a7c3dd88b6953f1b6443f48ff82ce09045378d65053a0a6c2908a9f152a2a2c55087190db22a8c47f88b695471ad415e87bb8f461eec45e8abc95432afc3b587731b1a1a446c14a9f9aca16342c18d8d152336043b5850d23e529be6b2829d05362a445428a9f0b1a16242c18d8d1af636043b58aa10e321b643a68909122a1be455187910d06361a120c8cd02ce0a7414d832104822a445428a9f06560cbc2c6858914de2a846c695631af529aea028d6e8483059c4668cdf157616246bd85831b0214341d28d8d06420a74b648d83046229ac1208a6c94d7360c4668cdf0462059c190829b064609045354abb853a0a6c54a8323151523360b386c10d6a0b1c15e829d15760eec6b2891d1af616245f0877d28ce05544668d149577059c48e81670d8a1ad46bd858902c2519c93d8d831a7217646b585c91575059e59181671857058402092d3094a35ac1f683c98472564a0b3c1671af60a7c1508cdf0192015497f8d6b1bde35bc1e6803d0055059e59183c902ce12849694be58a260ad21e4cc2b1b02160c59182c70596337c5f2844b079234540be814102de05945704c2b96461434a9f8cdf01922f94910940508961dcc6b58d6f0a7e15141e284052cc52f965f280c896472c8c2c48d7b0b063604286858d1b1a5b2459185891af6160c6c08be52a7e03225f2d22107da35aa5f0c29d05362f845f28c45064630da5f2c29d05360ca419d8c2a97c30a7414d8c3118720cbc6274b239aca0b1c15e83bb053a0a6c5918c3118722724196832b1666449c5f44b23853e0a7414d82a1164630ac4db8339066e2cb45f28097019200f402a802a96470a6c1918327064a2f8459189a7224f025c064912180aa00f48f54e29806e086404a8cd11016003c88c95369c1303b417980f29c0b0864b324dfd886a4bc26b6c1411f3522660a08898974f58dc1fe4835906a000244cd1192c5600449d7431581aa0c54aa847f984ee23da354c4650832017402283cd2b79189e3af853e8b8f4bbc2a245b98b4e17ca126c6f10d91036686f857f21c9034626080d8802b11741e3807b002a0934061891d00824f5c2e580d124f62144706813f0412171c33e85b88b8f3af40b68ec129ea398a2dcc0410186172c03d8629123a3b249eb8e9d0b7239a42828309114e171c425800f2bd116e602080c30b9601ec314891d1d9256a406a81551d9e44249fb8e7b086621242dc424d8d0609322c0c1650a8d0936068801500f639341268ebd029e19ec76084471cea4bc410a807b1c9a00d475e8581113205b22c0c07b1c9a3af401a80951026212440583c7197632f432d86a914ba189a126c07b197632f4255890d0cf63b042e685cf044e123c3408ec481a31a0c8938015802a030c02085cb01a2112442892f1041216bc341867b1ff2092e018824c81a31a0c06840fb909a4cda068c0d125b5005634180d104964b6c00a80fb046a16043fc91ed1c523fd23fcc1650ee60adc1834581a3da352207dc0fb02d901b6201938e802b092c06892db088e011402683c71dee00c40d092f103ca1fac03685af112a04342528014860f111c1e581650ee64794255890d07ba095e21c8546849b1fac890961884974dec12591ed1ff1092e01787f9242d03ee10c87f929f1034607d80d103b7030c093c04127ad0346341862908120f4c22e83c70496049c90e81db049a4fbc02980d11016203c6a38d6c824f0f4c07d824b0812049c11a877314421602125c24b1ded049e0198409009a4dec90e81271ff109361e38f411c0a38246fe93ee81f71a0c07d80c30082172c061891d02da19ec1268ff883b70c1c7fa40fb84ae1a0c3148409009a11741e3816d03b65aa40a694f92756202c40788930ffa200c44594f10df6140407d8ff483b7076c77b4581912a160212bc68304ad17a6234850d0b1e480c920447586124baa12bc5210c5200cc204804d08ba0f1c0b68257029a4eac8dd945b26c2202c40786db11261ff440194f1174e11d403486fb0bd2466c08788b32c8e12da12bc3d31dee19ec12b54c388d24906286844b0942542483d876d24814f96019840901222034a1452eb8a164bac1a253dd88861db49a55371915622a445688891006584a2dcc5b902754b6e1838fdca24f01ec1838e7481b30364b5a501782ee02fa714c7eb2ce24fba70dc43b0b1e12fc8f143db87b6203a6fec80b101e35b644987fd1006222c2804d4b8a3205dc80b4cf381b24dc2677c403266d30b62bc876718592fce2ca8767089630b4a0b864e97e3112c1e44be38b5e30b245dc77320f5219e24e85950ece123c61688638a1e4f72422c7670ca11fe640588930fd7013443147218b261fa2383d07b26e21d7a33bc78316291996182813c8c4f11a41a48c9d060a0c241238e6302ee352c05f43078cf6530c183824a8b97113c9f2424d88ba0f1c86d86290426172c1268fa48b9718a422e83c72b5203540aa90e1221213fc21988a70276212c2dcc30506910c1e33b83068617084c96d4307818601ec76082bb889e08dc02080a28497530c18586770e0d076e0b68f3d08ba0f1c70d862904961ffc44381db049b) (ReplayFast.packedGroup 6 0xb606188ef08b2005468f891d1bc21414542400780f20b1c165854b000e05f40d8802d0186241c477891d020b389400a8de0805b06c416382cb0a9605f42c1845700f60a7c1508241020a3264511816714de0f3402e802d0055288e0a0850b02de160c22b807b04b211ac47b8cb5078e288c33a87810ab6234c40688231032024c0fe834494470f1c310862f2c92331c40591f4820b142c0b7858308ae152c36082c7118233dc0828ceb002a341412c846b14461e741e386750ce218bc2ee8cff2c3e4222511c29d0b2a2dfc5bc830903f6338c5ba823512371a3467f41058a961b0416388ef11ee096413e87a11a0a19ec67f8687020a342a460c50b02de160c22b802f0cba53ac0a08011019e033448b880b1022203488c88a10e9248a4455834526ba156c38f81992b360dd43d98785081a246c46084b8848334ac03d8c9f19ae0b2416382bd05960904699825908d623dc05f8d1f002e10342389193115604fc9da424180f6327c66b829f0542005468f83cd00ba00ac0228d1b1a22104c10a91d283630b1c165854b02fa115c03d829f054213fc54281b1150e0f3402e88f700560964022824119ae327c8348d1a84830f3414f82a100ba00ac022802d00f605140b78a6f0482339c2098a2284830f342c1845727f2100c1204a6f8b06333432e8c988363115c16382cb0a9605f427f8a8500f60fa45448c9914de22ac0d8959a94df20345374a89878e0fa427f8457081a3e2c9fc88ab11522064449862514d52a1e2c18457053632d46758d1f27f2053c48b8413101620446dc9119245201142528738950b030c020890711de172c9eb88ff1a3e37ac6cb8a2d843643f247fc2c9058e0af416583c7002a38ec6da93591a65059e03d8ccd002a32d204cc5d307cd001e03c8167013223fc7c588ab101a115c03d8a2d000e331c5378c991507030c15d4a6faaae08546524007a44a203427f807b29f64a2c1e280071506485c64c4a2d80f2059c04c88ff1f1622a444988ab244a13fc22b93f9144628b453794fb150633ac1e3928a9507030c0208e0d27ae364a537ca6b0186055470694671b9d29ae6758cff002a42246828a458bba290e12c846b0c5e19ca516c07902ce026447f845727f2288c7c588ab11120a6ca7b848125262bac6754a239f1622ac444829f05420f3402e802b008a010466d8ac519cd23fe03d829f0542100c511840d082623fc14d82a11b720114252938f252603cc6f58ceb027e055c48b8d971bb62042511c07b03620a7c15088ff879a017401580452961233603d81b084830a7c150880500ba12c40159479005a481c46941b1881632d20b3c29d1f09026603c809902ce33dc0618155221210cc15a416780f632fc2c18457005e11c4455880d012208546a6409980f6105c65f40798132360422b807902ce15e412083cd119a32ac47f91eb005a01040228cdf1a7235ac20991d30362213a47fc05d048123361e6829f054200f495b42419ade0904206840519562a446b542418132360414d82a1048232ac01e88cd1af63e2c545811d115612040759225027e4b8a466c4a11515090604c8d8102ce1b0416382bd05960a7403182411af63e1468a817d02de165425083c11b1a1e7446680c9148a1ecc52848cd82c64b4a120c0991b02115c03c829b1f164fe44558cdf244a208c6158d6502a24efc971832f09020d149498d14813301e40b38579013235ec1208cab119a35bc22a840d27f24cdc66f88ab1162489441b8c2b2b52359468a81510a0a14ac2968481067654e455048cd80ba0f348f58241195602646bd8041008a337c69c8d6b0f2f053c20994d4848329ac12080991af6015497f8d6b1bde0fb466f844f1f9d131628c92b48483059c2c980991af6059c36086b5058e0af41e08d8d280a2a2c6b784dd094a35ac2028def19be05846b28779074a1d0462440998b1e059a03cc79700f2363416382bd0782059c14e829b01322a0c5428a8706ea0e9427584dd09d235945118a89151a09040c291990b2e290c2628a8e8133026416382bd00f20f040b380c9119a163c6158d7b1b1a1b0435a829b1aca1de41d287411865233606485970f7701040b191928f2f026420b8caa8483163c120815f17c90266537816709ba2a2a03cc1670f76233403c80c9195628b426e85951af60264270829b054201043cb40999b020b1c165829b1a2a05f447f814502de10342098add1ade35ac04c911a945b01e43dd80c9119a059c51684eb15430104aed4a2d99560a6ca6f8d6b08264a4c47f40798f7628b403c8a6f94de4482548c05525fd2a2e01e811d2bb529be14d83cd0796268c6b784051ad501e603f80792bb528b646687bb02ce120451685951af528b60b385791b0213fc0608cdf1a72053c10a942e91ff360416382cb053634540be816f16f923362c981668f77059c2ca85931af60a6c14e8a8302ce15e416382bd1b02090427f87bb2526337c0a78a2d02ae0eec6b28a85064a0ca48a947bb853613742528a871ad610142098d6f19560aa602b91b48483360416382cb053634540be816f1485059e16382bd02ce233412083bb07820aa42c48583152235ea1b5c6d92b150aa616382bd07821e8c1dd832119be0a7414d8a9515160dac55f87190db223fc1b08a770f7618ec3a5890f10be085415448ff9472053c0a08d7b17ca))) (q (ReplayFast.packedGroup 6 0x12fe2c8850d259e1e4425f95472c1d32c60bb85729957145428b844108ce1e44a1e86530cde1d84a01459d8b260efa187c4550a0a0f1c40c88a9112642242ce840d28be22b44018889244a16240a2852d0a561c5c23986d70ff622cc2468033061e0f62652caff012e299a64cc02f01290d6602a83588b53073c2d485f4992b024c409881111ca453c90c864486a7059406a83531f09324e105961c990f306433a4c559926315462687b3190d31563d887c918a9324e3e287c30f563142080c0ff020202e2624c4e328e9311689f92532bb930de9e291e098670f2c22294388ac702ec1ca80b88abb158c2ae84429863112c3b3943c9857103422a93f897c3119c9364b7f8b1658fa5bec20f2aad20ae415884b25292de60038dbe96470e341c3873495bb017423283fc95ab00148974ac9894203ba55dc46724910a7e14f82a1079a5532551c62f089650e2550c1f101092a5e03d83ec951f082c5c84a8d88aa4d141f84a898ffe2a1e20b913e950b083c10a8d3894df08fc5294a6b80ba05c2511c7a10fbd246e235910b243602f22a4c03726c2024409f854891ff112c45d48e98ed2193a466c161014d1e261d189288eef19342ec475b853a0a8409a82b5015210f48f546c18746261a323c3a312a50b2e0b0857482ff0b2c0c3817f16650b2e56a81831591001e34d8006856f0cbca304291894a537a082c44922350396209914c8133059407240798086491a016c80f11161044aee400780f2001c016809907960a7c150810500ba059e022802a820b041420b88cd020b0f2c03d86c10d6a0a7414d82a1008a47ac0238105198a059c65a9471193e129407880f3052232fc22291e5121a14342c7816520f650e426c8647259e1dda148c455078e4cdc28288ab1152206444982418c420fc42ee9226820b0f2c02291eb008e04141488cfb079601148f5804705220a6c15084a501e2043412080690062336a120c0151a0a096423484550ffe200c44988ad14d64cdc31d824119ed0a46022829b054200bc25280f101e6043409f931c820b0f2c02291eb008e0a746758de5005e51c468f8141122e203c4018069021a23fa072c773056d0266016800700f201ec14e80e51f0a02646598dcb19ce346c2868141122e202c4068893115604146dc805d02e2372c286805d052234fc03d8cb3053a3e1468d8141122e2034455880b2232204c4248471084611646e9825905d223dc6e7816b042a59bc348953523fa364c6eb81c10f1205942c8879116b90a4636282c90af216346eb84c3259e4fca082c07b1966005422a804d081a0fbc6e98471096215e42c692cf1bad026614e80e51f0a01ec04c810519f63264675801508aa34143468cff14d62a7444b8d0b115a1634a2642418b1e128402684550a1a1b0435a908907de17742588673259e10d483d854102ca1dda082c52100f609046628de5020a34b2120c07b0a421a34120844b078a143414884130596347c0a0891726c246ec409880b101a16bc2408849223222ac47494cf08b237c465792ed1b2e08243ad48e9889615e42c6853f0ece37d2165c4130a421154a14880d11122c5c474857928990a4603d8167196a18bc54e8455080a57bc6698cb10b1a08648e942419bd6331c6978105880a05049da942881330a740728f85058e0b2c14880990482041412c88f702fa143417492a51aad0ba6225935a820b0174082824108260a747c282c705960ba40be8e311aa234b447788f7028209dcaf881a1042a33446d442e980ba1b1416493f28483017403d86c505923314663850d04810a460728cfb1236143402e86c505920906225935b27e5039636282c90d1a039467b8cfb19ce33fc120805d27e62a7434b8d0a848301ec64c8ceb14d641dca2740e58d1a01ec0728cb31b96373c6e3858927de203445582411b72115420684708483017436282c927e62a7434b8dd681cb1a3403d80e5197e51bc407888b194a52c4aee40e5878a0a4414e841301ca16240a78def28de4fe48dd9361101e20442118459090216bc4459229229e14b439b82411bca32546f594710ca2347c104823505d2365a120c73705360174082825911ee05ac0ca8199021a0e6c0778241158a3542120c29d053651c40b4836d046a2b146ab41058d8a0b249f98e3681cb1b141648e1d1c3e0394120810481cb2a7434b8e2a813301eca58921c805b001c03c807b0d821ad414e829b0542030c0168259120e5164a21816b002e172c04c80e5098a1dfc7188e1d27ae055494985891b521df407584e10e8e2afa0d8c455144503962e586c10d6a24749eb877d01ca06c468c8d971b2636b46d284550c4a288ea278145272906c60d88d2f1c3e37ac6e781430612513ca56925483630a4431281b10612324c68f8d1b1a5611549b8944e83631b1435a829d15361d1c2ec8dc703623532072cc9f196a331c6588cbf078e1154a7a409980f2030c003802d28b2005c03c927b0892172c14d82a1246e1b1435a80e5013123fe14d82a1246d06c62e48a96805b030c14f829d054200b42628e37002a37941e6805d008200aa016c6c505920b1c165802d02fa06c4120c05d27e506c606181b1002a01042e5867d1bd506c66f88455008206c2016c0c311de00b46f88e3708aa11a405c80170363030c2e582c7057a0b241658d33123a4f5c712850511fd) (q (ReplayFast.packedGroup 6 0x33bc81d8dad2b3622ac4448f829b5b493c817465d8b0600dc32e44758c5211d2677d04519de41b268cc43907b933be6d688ab1a323c4c020845b1b1a3644822906f1d224c6c060865900aa2474a358cef209941be206959a9b5b36b481788890b3e3f226d6cdad0806107c748804d208a566c4568803150e3f22830c291205d36b668c8f1308b6418406090451d22160c206804d08e20a446d6902ea0c334647898823113a05840aa8ea12c0e3df244ed46707da49ec81748818e2e05bc1a2855b032a06641c0832905ca0eac440862b1139346682290611d221034026802f0b062304615959b1a323df482688ab115a043406a8159101a222440191ef205e4b747e450618b0641bc02a845b0a9641cc8178def080a00dc1f6884f23a6413431785af04124182839c11d20e541be08e80550a964164837902f20e71294910841f23be165c8b9955d09f541be6f78037209a1974ae58f7ca0db1a0c82c5067879a4d6c26184430c66478a831c68d20ad4186b4096aa83d758c40f54f1d9e3a3df280dc4131d22101480d501d893e41ea80dd4052075097612e910a9fab113c11c95949fa749548cb81fe9f0f113c78e8f7d006610542e281e5208a1a0c5629059111e221c448883f22322024898806b2076002c00483cd061a06e4104884f20a6010455180a7209a04fc0b092e506563a8278ecfc903ca00cc20a8f1d2a9234bc7c1889111162024456913120760f3482286832b3641649b690529f0757747e44f1d889e3c6e82b8ef18d1a4112441c7bf06520eac44195889d3b1c643a5948d23893a6e178957a81c3071c070474f8e9e1a7c3a94c058cda456a600c29b05e20b5a5bad17122dd2dce5b98c0116ea154c6064b73980a2dcc2a68b76980b153c2a88c049c77033cb4a82171de138de341901e9c630f1c026840d2bc538ae2248fce986f111c61b4e2583d2078c737436b865e0daa70fc29f280d38761e5911c9c0f1c34b214df1878e59226f5c411254537960aa922c9bc30f1c99c4ddb841655526e5c0d527d9034628d80d0834718ac0d1477f802e1dfa6dac0071c0d36c622593729b5f0a549af43dd87960f726d6c4152a0936ae6f794289b3718a4a0a87ea819f033c0b64d8183ca32a20efc72b0885033e0678e9d00f61a6c80e40cf83be033c831810503be033c831841929d22a346c0907f08ae3c746c3c41727f136060ef80cf249e418a0efc0cf20c636040ef8a471e393606067906303be3c742248043094a36041f041dfa0de077c6cd8d869b4b14640bb8be09b37033c831841f244200fc04684a5023a477c6cd816901da03bc00f86f126aa022a6cdc0cf20c612948ef811d083e00fc22a80d501e21bc47ea82f522ea00d427b82f1011e12c48b9880b008e224c20583ee9b0f3a746c1c40d1f05077e09f80cf20c63694b5c96b123de47942898d9a819f2a5c74e84131b5a3c74067906f1bde50a483f8d83101a2a34a2d8b272d71033e54b8e9d0826361c6d68f1d078a36bc6d586832116096447b816b1b62108c22b8a8d02ee3e1cb5c9361122e46ec8fe880b101e1b6c88c8803025a04ac00480cd019e077ca5a4db1952e3a742098d871b5a3c74341908b04b201749fc907f1b62245c40688ab299e566c2c68a8d1d424eec55d4db19b5a3c74b5c8a971d3a104c6d68f1d027e484454685832d2a474a6d6ca971d3a361c2098db11a5e36b484582592b56510c023906f08aa5414a264dad9b6a2a5c74e8dad1f0e36c420983c508b218a423888ab11522064b158505151a163c83f4db5952e3a746c38db11a5e104c1e98aa508420174a2c8683211536c62c18589151a54fc83f4dad82aa361c0618a971d3a104c6d6959b116a2a326d6ca971d3a361c2098db11b5a22ac4568889100653dc240804101aa4a4caa495af01da10bc17982969b5350145464da581aa5ae26cbc41d2369361e833901c9b0705b4206845b0b06360cb0590629b0711140b683e900c647946c0c69b04c935464509540951b05b4546869b00f6406a6a6c41102d934b601881e100d52a366968f1b151a05b40618d4c9a5b354474d802f1a5a02426a8cd511fa530b622c868708e230b47504d7b8c0e42226b7c5af101a22ac408914f1aaf16240a796869aa33a6c6a8804d20da355c8308e97271a42126abcbf51d353546407880302da2a1c74d4d3f98564f92697c0c307d934ae04680c8951b3a6c546816d1a5e421c695844b089e41f478d8d3f1a9b1a6c80d4d3f82da516402e8c2b20d934be0b68d2f0cfa4212697c16d08b2112c227844720fa3c6c8349060951b419c80d8d2b151a05b41048d2f1a73516402e90729a5b08547e94a8d9a56419c74d816d1a5a3c6c20b901b02da00bc5468d2f8d06421a546c16d0122202c449862f28b20964235804700ba2a348364d2da0ce406c15d8d2b82da1a348424d1fa8b228c4a104d1988aa10349dc4d158d86174a688c66f234a49d2682c3a91d4133fe20a92c095d710245754cfb807e4c5267bd455293133ae1108229200103861ca80e097d71eac3d98bea87b700dc1ed809499cf16fc7794ce38b7a171477e4cdf8a2605642a04cd7902a4f8218ac51d06290d4e1a99070999b1d9c9344cc78b5e536238dc6db11522284285935d0e9205bc38d4cc5a9b215d43268546997f08e4a5d4cb582c24422659c82b114d) (ReplayFast.packedGroup 6 0x407c0678ea10c5e111c61b87550476195223bc47701911d263468f83088e033a23bc16d1c6e11dc80983ed02ba406423b90131d02104c0198749151a3e2c455888907b216bc227862f185a194a3a4c47720261d0c80a8e810826359a23bc7491d02057480c8d691aca1124a6f88eb0dde05b423b9015081a1a340678fb90d064d9480f8803115a3e2c546849308ce33ba23bc16d0e9223aca6f86ef1d0235a46b2841715ba20142d084b108ee1b246d5815d2032162422b8f8b115222849ae94791eda05aca04503b82ee23da7c1c68d0d2e033c7508dad0c5e1e4428a851714ba19bc1f3864f0bd649123a4c4031d02057480c824f20260f14019816d0842359c2c48d2f151a113c616845709fe3e2c4278041115622a42d79593244a04fc0aa852d1eda1cdc3a486210cad359e1e6816d1d0234bc2278c2d1ad23594341901f0d2e3c746558ea0985b08246c08fb8861b17140f2830c849f112420c826482bb093c781815d2026010c616815d2026093c781959907d2093c781844d04ca093c6b1c0c11e051c6e28683cb089a058c48684ab198a1504afa85910e4a47e20aec24f1e0603043a190151d0205b41278f031a5e11941e6803308260f1422685211ad2359c6b28d631f062a34acd884f11562224a7b84810e363db4289815d01a24f742a3424f9a5648841274daba9d22a32127c16d1b56093c80a4daba02605b42088daa985b491c80a424f9ad2359480983ed080a40ec7b68141185a4d8421b83d1087e093a81dcb27011a0324546902fa442404cacd88ab101a55647818b352b963db26d4c45508ae36a480a501b83ca1054654471b88ae160c38d959a9b5705b41e683ed08ca112c61681410d3a3db2616d45b26c256cc40685af090222ac616959b1b552c5e58b9015011a018c0b680c9203640640a793f926c2108c22b8a8d00ba23bcb3b816b0c1e47f47b6501b82da2c5c80a83cd0066406c59a8f6d07da1194225869ca037203c406888b115652acacd8683019e36ae5468aa3203d2c5e03187428d471a8c9b0474382da11547408409006601343a190192a06513a3a1ce8102da00cc20487431e0636ac406808f166a04fc7b69211151a2c5cacd47438a4205b4019845508120f1c6b38d632a7e4da45468f6d0b06213cacd88ab0e361d0a403c83f100e4d92254d3ef029e12a27eac03b0182028a0e2c1c500553f2639587989f0f112c28687670d421514240813f2b653e0e2278461079a163c28690670886123c3188491093e325a7bec3c50d4d3d7601b8153269d3c76235913c9d2f030c74b82bb019d3c6e3b38542837b10d4a1141b5a7d223ea002c1bd000a06d278bcf171f8207a473b4f1783c607947444f138612581c0d0919728c1188e06785bf1fa23d747eb8e6f0c463f32778c6af22c93a462d281a68d871b0c35e851e9a6b00c4b0c48e18c4a068432288e104092e2601c8d3496f72dec3318b888b5700a40d386c30d7a16acb334d91a2c20a325ebc60717ad363e30c86030c162f526c6c1611fa9362e8b1927101aa14749de4cef879629749cd4881a08a0c3e187840319de2204829901b20c10c3e1879044913b20ac467430f99de2204829830f205e1124831889d209a058c255850d1989227644e8d8b1d21227667780c11139362e6c688ad100622ac411906319de362c7e482391d422204829913f001254dcad48f7c9b1b418c44e8cef1b16025c11c93371f923a84677888120a6115422c903b20b241a4a5495a91d2207cc8b18f7d03ca052c1848aec9b17418c187902f19de22048298d8d1b2215d46c5933708b241646d68a5d2849362e677889d02aa3df40608e911102414c23485890a0a04fc831830f205e11241e58d8d1b2222ac4569225100614ac24094d914ba3f246d68443227e4164310800d08b2206244eccef061e40bc224888120a62474aa4927b10a232d48268f7d027e082475085050b12227482b87470a5a231c88c867d20b2119caa2489d99de0c3c8178449123a41342c48cb51d4255247be888120a636346c88fc903420c242828851041249ec09f84691e2e231c295848129b22974324933a861f3bc481d8cef1102414cad48f7d1e2641346c78d8b289e22ac78d889d01820c3c7484f1b99de3c4c82685891102414cad48f7d028a1414778903b289e22ac912852d0e6e0f1422a88190c420fb422781611d423c6c04b86549e3722ac41188a919de113c44090532b523df423480412c36028a778ccef20d23a441f68ef119dd3c4e67788812a7e414a778cf871f9133be8228f131de241340a7888120a633bc817901b26c217147e44ef199de40bc44090531b1a3644a6183ec91eb1464963967b11e936b63178467267533be7789057088e4b642238f1319de4134748911b208a30ac81d4cef9e362204829904507962a8c83648b1842a382a440ccef20763e0c7898881020a40ba440cf831e264114677903b1b5a41348348e910af6115c6c78d8b0826533c01988ab115222c49128823111220dc1eb848509063c7445084ff028a05bc8a28881277d41a602080c11c3d3e0e78d8f831d22411422b8dad209a33bc81d9069102220348a788ab185e4cdc2408411205e41be223959ca0d34f8401a8fc89f073c6c7c1902f19de4e3481d4f83a08a36b4826845720d136b68228dad08064794208902e9b5b)))) (q (q (ReplayFast.packedGroup 6 0x10f40154a69956a2b0c1ea8aac86fb3e3c534837d14d93e3e5348a7f14fa2a0433186cd0f4e1c5212bc11d04ad3e0e1078b749eff0714b1c83ad03e1095e0398d6905e613ac276829b0b2a51fc7b683ad221e095a7b6d19d078135a6039835d06be03a42a14a4d834e0722525ca4b149934c6039835f06b61942584d1c90b2d2a6e16a8d30953336340644a9580b62d4a527ce4503ca3bba3a4c7491611292e5258a4f024a28e43dc8a3e949f2a6c3dc8a949497292c3dc8a4e949b28f454c812514992d9e51c87b914792d86785820b1df12d4e16682d516a52d7e7a381411f552d5e218843f0cad2d4e39380ba9693111c1f3408396c22d242918b5680e70bcc0418073059a0eea589c43103890dfe21f81c486230dfc1884af9ab0a243a57ac3352b152b8e331866116cd25564aa802a95b328d43688a3c8d9f111c921453b8da21b5c5b44331922a1be2039c0e30662020c07483bf00e61f646b44073866201cc04183bf0d9e03a42ca85431d3614ea367c33101d20bcc2bc957b0a85184e57c860b15f9183617594c08a772d6430c8af686632ac47c180e300e60e2c6338083023a457417a80e9162616bc5af833109d613643068adf0c262d345718b6916a61b6c29d46138d9e184c5798ad915fe2bd429dc5230a752c4e07482f3228e2d7c5a48b6115f20cc478b84eb16252d7e5af8615267d2d7e5af861d15f13a065388a7d0c2229e261bc5130a7d2f1e2c1909c86630cc459f4b138a4618365ac8b570c262bda039cf8307162c4c09f959100e5095e3068c3680e703a47bf8083077e1f6c09f8bc7086a10fc1798c671eda095c7c1914722123a041df87dd09d601cc8ce947e978f0bcc074808318ce3db47bf83bf0fb6095c5e391471906165463c4c83889e193a5e3c2f301d2020c6338f6d1efe0efc3ed82570c76320c2ca82f301d204fc7c78bc701ce3c7e697809e9907020c31d823c84af04fc76f8da704ae19d46419147261d095e217825699072d0c64181431e3e19fc0a68edc9e3f05347754c8382ba19fc7c481411e3d2d0e5a180ce98f33ee40a880ce98eb31d4292852718f131d663a852919053ee606781431f593e3e8a394d89eff2ac46338083077e0bd43ef4bc7978e05440a18f8e978f417c0a28f7e95630bccabd4749827e2ac43a44ab99cca393c0a38e98956f2f1c2948bd294a310bc219857294932adc55c8a510a9a292255cc54f0aa22ae27c1c2f301060eea7b6c08305e60e241dd4f03a74e097a740c2f322ea072435881a69c771004210412f843204ba71bc38b02f907461c481d12c7136ae03084632c112cf63db8b3c96875ae45a14da98c8628fa6d3c4352d39363e5f6816c956f2b0455b8553149535a63ee85429acb1bfc38087de96bb2cf43de87a716b92cf65b487c316b52cee59d8b450a462cf26b1c13b087234c2672c3cb0ba1335e66b86190c062bea66bcafd0c0e2d8a64ac6551a6e50b2597cb2b0c122cba645c3e123ca10bc219919e98db11fc39a86c898cf1c041c6963898cb0e2438181d32c7118362fd860d0c1631b25dfc5af0c1632525a1c1431dd12aa63818bd687eb4874067433195e2184c5a1408385e645d435882f5228e0cc41fa82f322ea1ac417a9147050a07d45df8083155230de61b86050c2e322a61bcc670c063192554c5fb0c1a2aa25dfc2f303ea01d42fa83cd177d0fd65eb85f5079a51fc1fa8bbfa7be0722198c2f322ea1ab407180dd01ce55f417a9147162603a414d8331038a23c65eb8623839e2efa198c2cd086e10c421e843f0a8e04ec61b828504f209fc88788f10c9e19cc8848623137226344ad83311c75188e1e68623255a248261bcbd703a610fc218864f186e0a0c0538c950c1626e44c68a0f066638ea64ac97d0c1e283261bd1092cf92c4e1798387162645d25ebcd8f220a2f5c6454bd585e60a6c1e6805f03912efe0ea81c8956314a42938ab0977b2efc5de86070c3631925decbbf177a18145ea4bbf8bf6183c3068bbe985b164c3ef4c178caa17425aacd030cf634225a8c2310e8e3252572cae519f205446724ae5829e05346d34ae1870e49c256fcadf15c22d442a98b5c95c315442a78b5495bf2b8456f854d15c902de02d8251016d2c5e02d81c896271abc9384b098e9228e42918a348e9328fc55a8525157d1a5634a902d0cfa409234ac6950cfe428a3a1cb0b1626148c58442a989b20ff426441c981ce3f620e2c1c9038907b6ac783e082bb0aa480a874920261d0c0f6815d2d8507b63a49013055240543a1816d080607b480c8d650d1a033c81785e915191d2615481ed20321114910826503da479480c42a983da4064154924f20250aa63a48e81083a0aa23a4c15d03da40640b68413162e247478142a982ba0aa20f6c1ed02d911de31b8442849f335c46741ed849e3a040f6901308223ee4aee888b115a36a499b424f83da404c20883ed02ba2c5c781844f008230b405141ed83da112496c81ed049e0a420f6cf03029e35a46b2804503da3a046c18417202a4fe423284571c6e1d2454641ed83da057623b8d6302da30dc809815d203211dca37880d115636a460b4d6789961f7a61bc15d203205b42c48c37202a11546b3840b08e1359e23b815d2032030478188ab101a4f8401a8fb8986f11dc20d8805098211dc0b680c11ad23594341868d0d2e) (q (ReplayFast.packedGroup 6 0xa5420684051d590a567fd82151e85064e0648575148102de02d838b09b61bfc54a80b71c6e095c234856d087a2d4a05ac2a3021a0e6c039835d06b6020c2d780e706be03a42a1811d02d613bc26d8805052a190c7fa8ebd032602d4419464380e60d2c1ae80ad054604341cd835b010616bc073835f01d2150c08e816b09de136c40282950f72190c5cc8a988f731ee4237840d1616085c73b47b9968a190458346439d9210345958b0703f62c6214aceb31fd600c40d081931062203441d891703763ccc10b8d8d0aea027c69790a884af0e343e983c0844718bc643408381d2020a0d6c7b914ed020e0398643035a020c1db8285230e51fa041c08300e60d6c1ae80e7052a029c321822301ba06b41af82f304ae14945598615156d2ace03e8b1303dd14962928b3a84af01cc1ad835d01ce0a540538433085e06b412b82f314d20f043ee811d03e651fa041c07306ba039c11181ad07ca0d7c0418b3f023a13544028a4094d30e2c1c683af161129066f5948294770a147b642958c86088c0d6807306ba0d7c53c8295010613b4a3f429581ce06b41f282951a622904698829519c5190e11181ad01ce0f9403980dd052a34c41ad835d06960d7c179829b013e28ec5cb8a9515661ea453494c50c8605147744ab39dc23cac0a28da90f5128ee039835d04460d7c51d8ab30a522b0a59fcb3f18b214a46344b979a0633742e48ce8844706b407383e500e60a5412b835b06ba2f9c111809f172e3c9a54ad591270221dc21c843d15292e5e79e811d1c9e104c5534223852a095c6988223172e34bc7a44b97823a088c5f38073052a095c698835b1a5e29e477c8e4f18063c2c67581e1172d300e1db8f4d0d231a4479e422397ce06b407383e500e6037414a82571a620d6c1ae82f31e4e42a40538431213a047411183b70d2242b2111cea71fbe409c11181e1172e07140f74be7835a039c1f28073052a095c698835b06ba300c78f8be72151300e7a48f270b923be25bac21116e9149660185290a4a3182601cc5b0a4e315a5fdd04104163fe25fcc03b013d2f9e2df8fde8b6f32142928c7c852b16dc14a8a7980fa0a140f94295835a0a54a3f4a75952e03222dbc07306ba16dc14a81ad029e28cc51d861114791ea653f8a2b0a5229ca2dbc295035a01cc1ad8e81043a095c698968c852b01cc1af835d035a13b45f3874909b6095c698835b0696039c1f287a914e229d453c8a7f14da29cc53b86fd08e61b5414a871907aa53847ef90a9116616dc3fd47a981ce023412b8d311f065a3411787a897cf01cc5cc811d1a552e661db9186972b58e41d79186955310e421d8c6c835b13bc0d645718702197c38a41ad80e60d741af84eb035a1d242b84a4199ce3caa05bc2d51ac623c405b45718ae2039c0d684d909d61ea403982f301ba0d6c1ae809f075a095c698834b06be0c8414d8a4118ce58e41988e21045e33e2520c09f05aa358c4788a4117f22a0610b8f4891e305f42348a9a8f5301cc17980dd06b60d7404f83ad04ae34c41a5829b1a9e400477c96391ac63d940a09456835b01cc2b880e7075a1364275835b06960d7c190807f050a06b455496390f522f9c5eb8bbf0c451ea603983ad04ae0a145549639076e34c43d4821717ae01cc12b8d3106b60d745e98f49014e10c431147a9a00240143488ff4835b01cc14283ad076e34c41ad835d06be1d0c0418ab7035a1ea42ba80a7086223c4b1c8d5b0b7a35023d4c07306be0d74041835b0e862adc0d68d31073604343d4863f0b16403a3d4c7a9095245a23d4c63f1df915c62758d3100e60d6c1ae835f05e6302c3d4807f01ce15c43a18083150207bc55b81ad29a215d469782111fc52a0603f84d9150203222b8c0730f520bcc03f80e71816136427582571a620d6c1ae834b06be0c842b88a8119d62f9c0f98f170c162e62540c07f0aea029c21784310c46016c71d457186b60d741af8c6715020e2c1d7857119d615d46978211215115c62b88b7321da1a4c8784a8198ce1f7c1e047a980e60c841af834b06b613ac26c835d0e922e5463383311816095c69880e7013e33aa198ca7514fe29b453b87a91f1e2a04484854d06612e56039835f06ba13ac3a48c0b09b2095c698835b06960c8417982cd01ce0f0404f87a319d629e453a8a7f14da29cc7c786fd08e61b5414a8719121e4e9443d85b1090d290653a8a7f14da29f45158a7314ee290438c87b9288e560ca7148fd91fa21ec306919b03e62e525f3cc1117f62f9c6078c0718061c64368919b0f721d3445c89109817039c039835f09d6100c12b8d3106b60d741798fd91816018c06e90131afa41242df9015229a409a80ac3cb29b23dfc0648f1714c1404e3a18083035a2adc0f78b13014e2dd27ecc4eb1f823f143a1863f0105302e1f68c0a98eb1a348244c0b89d6302c63a8e83204e01fc3a44c75a3be304e3468e8c9817302c8ef8e86981740ac81385bf01052ffe1f6902a97a72f4c5fcc22f2d192f4e10e9000810731d404147438e862f4c5ff8c0a97a714a42938bf8956f2f4c55b85270a462bca5e9cbcd17a6149457f47a98f721ea46094ceb99d63d241118ef89f734e0418a9328956f2adc57b4bff8a4a2ffa7c7ca7f14da29f4366958a855f01cc15780dd01ce0d2c1af829b0e0658e40e78ab52a661cd491f8622956b) (ReplayFast.packedGroup 6 0xd2c0e889bd076e0bcc07380dd038a0baa0e8c7d500e60ebc05a835f055e32440e896390e06180c64742eb823a07ba0e8c2d500e60d7c50e835b182a0bcc07380dd03a207ec61242af834a04943ea8073075e0edc3d1832107021c7415788f905d61e1448c886f028a5122175c0b500e60d7c331865f05d618346118c6519190bae039835f05e60bac6108bdb038e07bc03e8ac685d70a6c632910f17490abe4368915062109ae17584eb0dee1b44366861d18b5069614d82f300e60d741ad80b5075e069458886190a4a2b9a0d2c26b05360bcc039832106be0d2c1ae80b509c21e8c1d787d5034a0abc5b48b6d0a7623e43218aff0a4b443c27585248a771c741c0891503f61e1458f865f18ca2d92157c7190c821d2c29d86cd169909ae14d82f300e60d2c1ae835b016a0ebc0d2826b03b215c430c81fb055e2c72321c0730f46138405a835d06be2da43068b4e8ae31864588426b9212245414d82f300e60d7c1a5835d06b602d43d183af0faa06942b8826b162a2b9c1c09441221e197c587457195fe2db488783810e3a1e1432f8b6484d7242448a829b05e601cc1a5835d016a1e8c1d787d5034a15c4580826b07025104632865f15f515c6484891505360bcc039834b06ba02d43d183af0faa069488784eb0a4a2d8c5b583810cbe5102292c61716810696598861915da443c2758b2e824b02d4039835d0696149409281a515a10abe6328cd6834b1f5403983af055e0692135c1fb15d1069609285250faa1e8c27080b500e60d741af8321034a2bf457d8af316022bfc3688570834b04943ea87a309c202d4039835d06be0c840d2853b169a190c5a741a58c322d8c5b4857116d504960d28073076e0d6c1ae81250df209ac32080e70b2a4124ac980b6855f1c0cb1c81d5055d1be60928073016a0d2c1af86f90c32311a37cc1250faa1e8c38a886d122a0c4405a807306be1f5430c8c90862301cc1af832107021c7418894490df21e14091854b1c6e2dec632865f170d1c5638a812500e61e8c05a835f11f21834275861b18e11c56092807309c202d41af87150c3231f21a8c71d10da245418894490df20d445c24715824a138405a807306961c54393c619187d1c5609281a50faa1e8c27080b500e60c8438c864318fe19043a7890910da245418894490df20d445c1464380e61e8c19082eb0d9a2be4ac541258a4a1f543d184e1016a01cc1a5835f064204945e58bcf17622f341c086cd0e2a197c3318bc918ca2e82292c1a500e60edc1ad835d05e6039c06e85950c8601f4292464383de2c4c05380b6824b01cc05a834b06be0c84092452597f202da1a8c1230a9638da092c7d50f4613ac2c9852506a2048c0928e3716e2185c5b74525975e185c5d9435186a22f7c30b8bc486a3512438e88711226511c5ee861717850a26588861915cd0696039808306b60d7451c8595034907b60f685d6834b01cc06e80e7076e0d6c17981a514f204740f789250389069603983b706b604740648f1714a502d627680b4816f2d8410782151f8102d6039835f01d20d6c14d80830de21bfc06e84db153202d42d281c900b62e5205ac2f3016a095c039835f01d21c9c1ae835b09b6047406e80e7010613bc37886ff06960a6c55480b72c720e2c05e8a27032736342ba85d8816f02d4039835f06ba03a404184ef016e149414d835b0de21bfc06e84db1532039c179805b03262d4a05ac08309de136c402807306be02d407480b706b61c9c14d86f10dfe037454c80e706960edc1d6955d2c720a2402d86430186072405781a51f7238dca8486c90a2e15b43ca814f028a3bac00a8ee2816f02d414d807306be0d6c04186f10dfe03a406e84db15320d742a180e709de0d2c1798a37071658e440280b700b602bc0e481a51f7238dca8486c90a2e15b412b879501862c1c00a83511e952c1e6b68f3294935aec7274a378e4e02d414d807306be0d6c04186f10dfe03a406e84db153204741ae854301ce13bc1a582f32b222c1c21784330ade2c6451b9593144e29246338257038a0a2251bc07306ba0d6c04184ef01ce0d7c0748543023a136c05a834b2b2203743938b07085e10cc2b7843516321bc48d88673146e2a045b987d32a1d28de041807306ba0d6c51b4b1996be3b1c7ff8d8d0aea43b48538805229a10248624b0786be1bc437f835b05363254559c3e107852a065e98a811df120ce1c6879c8e4f0a6c039835f06b6020c37886ff01d2037426d8a9901ce0bcc0e840b580e6020c07484db023a039c27780b50e4e20cc1ae835b144e28e66c68a378aea0f0a513c0c9100a190a419c35d06be289c51a8a3f146e28e407e854f0dae12da393c07306be0d7407488330e9107461c481d10e4d2a661e583d1086232542ec4a779696148c5b2483380e60d7c1ae80e9010613bc29280b509b6039c4028643032713bc26d8805023a01cc1ad835d0325190e37886ff06b60d7c1db83ad04fa0a148c4963900b602fc0eb842f18320694a4040b5853601cc1af834b06ba020c37884ef01d2136c08e80dd01ce1bfc1ad82f3071658e4402805b016e02b405780b50e8614940c983b701860a148c481d7005206947dc8e372a121b2428b856d0e561e542218833002a190c14a844708de10345ad8ed90e7a3b52419c7b908de162c86147b9965a07ec58d4643802a))) (q (ReplayFast.packedGroup 6 0x547078a431b6a485c4078045245e576a144c00719e204146ee84490086030c9ce80150b96028410482331c1e35146da813f02da241c0d0816b1c1a34941849461108e209c92a87bb1bf509ae6c6816c83db37740e8c41915b907261e3845d1b3506c60179644835b0a7414d8ba9065e2eb20cdc0071bb9064e0038d7481d3032452940e794ca298c2fe8a6081cb182450640b7800e32ea05ac29d054213f428294dd1a49027e2b5839902121e7435f84c881070e0c07b886480eb173c677407380e60d741ad8083023a027c03a8a39019101d608e809f01d20abc039835d06be0e6c08683b704fa02dc07280750e061c047168cd50ce2053c2548e3f14ee197c5718b2080eb039405b809f050a01cc1d683b7023a0abc05a80830b5e0d6c1ae8075200a0854144819b01cd01d6039809f01ca02dc13e83b701d201d41ad835d06960d7c3a18193036216246bf4193829e02da072c0b7013e09f403983ad023a0abc03a80b5010616bc1ae835f01ca066c0e8814f01cf5aec01782a3028235ccab78f6481cb1c0c380867116ba053c68e8380816f01cc1db80e9055e01d405a80830de20d6c1ae835f016e1ae4380819319f234342c580e503a102de03980e701060d6c1ae81ad016d039617585b70a5231da05bc073075a027c14d835f06960d741ad80830de202d403a80e701d202dc072819b04fa07443a19639055e09ac69b8c1900b602fc71b950926964cec32a84312bae07220cdd63901061bc4039834b05364e047dc843d0b4a2c5a072c74304fa0edc0d695771e8a162469b81b1270203760a28eec816f01cc08e80e7076e0abc1ad835d016e3b347a6900521be15d4ac990ad01ca43d205bc0730106027c07382af00ea02d41ad835d069602dc3e1807300ea0abc04f811d01ce020c0f6835f06960d741ad80b5016e16bc1cd810d05460bac06e816b0186393c77c819b00620684418883b2b7507b61ad835d06be10bc60c80a70d223d2206ec073075a58e404f827d076e03a4073807501061bc41ad835d06be037426c83112a120cc43cd86bd03d90cc614d879524ca48fc3118672862301cc1d69639076e0d6c1ae950f106618dc8a186bf17aa132206ec0dd01d21bc414d8a990c460c44220872d0ce61e6a188c47f0ade543c932867285d71edc3d58c88816f09f405b81ad8aea564c1e140b79e7a16346048c4303f6307a04fc2af00ea02d4039835b06ba0d2c1af82f30536039c07480dd013e02dc1db83ad0e920bac54a9639035a23c47738a4b1e990bae3808e2d1bfe16340fecabd157e1e9456041ad85360bcc039835f06960d741ad80b500ea0abc07380dd016e0edc0748749035a2a546b9835d06960d7c19081fd12423dfa0d6ca2b035a38b454a81411f6102de039835b06ba047417980e7013e037407482af00ea02d41a5835f06420a6c3a482eb152a02dc5398a2b14fe29b453e81ad0da2292457a890f10f623f424484d9082a29c2175c7050e0235f467c8d4f04420cc20d6ca7f035a29f20fec1fd16ce28fa157c0751ad107f63a48a35145228fc56c8a3d145e562cab8860c83a3074459e8b5883a31f0c3de8b6883631ee458541978e6a48fa03ac11d0362020c0e880dd01ce13ac270807516262aca03ac2f303a20a6c039808300ea3db41d6910f04f2039c1ad835d1476027c26a834b09d607f40d884e10af21bc41af839b021a319cb1c86710d7217641f091e5191610bc0b583f916aa065c1c041fd9f0a0abc2cb41b180e60d6c1a5835f1a6e4e04039835f06ba0d6c27082f300ea07440d28d37183203740738d8d14f213ac2bc839b021a0a6c1be84351626111c534859718ce58e41e0910f09aa0474955866f0aee05ac1c081971a1218a40d8419786221ea4175819706a220c441181fd24a90df6039835f06ba0d6c27082f3010601d40e881a51a6e306406e80e71b1a29e42758579016a0d2c190839b021a0f8432a943d14d2165c310863306fe440c1e0811d25561e6cb1c8279017a05ac0d8838506fa0c460a7831106a10e16175835106220e0671380151bc50d4669980151a410c460cb8831105e20348a293ef198632f20d8ccf919b233b467481b119e90bae6b98cf9028a3362157c5192701074627580e700ea138405a80830de20bcc18882eb07820e2c1c681d10b420abc2ec84d519150abe04182f300ea01cc1af835b0de202d4270831105d60f041c481d10b420e341c582cd01ba039c14d82af04463a4432a8c950bf20fdca9943118e062f02175c07301ba0a6c1af835b01061bc427083ad09aa58e454c82ea855f01cc1ad835f1a6e30641ae808309c20abc03a84311612319c175c62303a10abe6d391e52abe0f0a135ca81029e051476d82171dd107be1e58431182d074605a8bc0834b369caaf4125871209f41e0407583de04940d280750a521f5403987a309c202d41ad834b064209ac320814503a21c9c5d841d1855e1b3463f81d1289231ec4378c6512320e1460e42af9d3a0e0463f8619179d09ae5c9861917f907be03983b7023a07ca0e8c3810cbe512448f944080eb01cc1d783b709c20d7c17981d113e209ac5e680e701ba0714b1c81ef0d7201d4526426b80e60c841af84e10f4606940e8834b18821f54640835111f202d41358c7c83a301cc05a834b06be074462382af0c322ed2157c07306be) (q (ReplayFast.packedGroup 6 0x13b463180f7186a038c0398b4701fe060c5c040f789da318c07e8bc505ba03dc3ec81ab18e61b643d182dd09b6139c62f8c5d08e6148c245837f068622cc1978b4722da30f4a71813081ef03dc07e8bc505ba13b463182fb09ce0ef426d8c5d0642317c36f82a710c222e4a4d919b168e148c1b28c7281ef03f45e282dd09da318c1c4838b070e306c5c08c3d0382139c26d80f718ba317ca7186fd118903f607e81bf81060fda07ec2fb01fa2abc03e8285233a0eea07ec7d918e606fc36c87a309da318c26d84e718be31742398523091622e4488875306d6190407e8c3c83871f641fb41bf86420d041978bf7187a09fc1c3923c81fb0d345fb40838dce30d43728c5d0dc231cc385870d037e03f4625808306420cbc61e8387077903f63738c35037e2b5c16f86e518ba0a4c3718c6b0dc231cc0c2833b287e216c43087f722da22e407e84d318c6148c3e0837e837f1b9462e81bf17021b8463984ed18c6148c26d8c5f0d9603dca5b41bf8e161c343738c350dca317436581bf0386312c1c594cd07820c8415382dd1495070e3728c5d037e1b8463986e7186a1b8c63582db06761b720dfc0ff09b6317c23986e118e613b463185230e1a1b8c63586e7186a1b2c35a86ff10c21fdc45c89132936121c5a381c3037e306c51b83af18de18045e241bf837e070e38586e7186a1b84639838b0722312c61e8a6906d506fe386870b0dc631ac3738c350dc231cc0df8c4b067629a42de874e837f5334348834f14ca2fda041c27918361b9c61a82930dc631ac63986d715ae0b7c153885b10c21fdc8b688b91226020c07e84d318c6148ca7083850b7a1d4207ecad70dae12044f18c5f09e61bf423980f90e1212e48cd85790b36116c27f933d0ab5020e8b686e7186a0b7c14986b10386061c6378c6309a6317c37e88d701060fa40df85f481ef03dc07e8ad709b6317a13cc38905f60fdc3718a73178a09e41e04a738c1e31aa534c30109da45fc63187c118e504c60988b8094c70da474d490f86aa04c242fc283155d0a9617b827f077506ae1db87a306421f743ec8c6318e61b645398bf70c8229a45318c1b168e0d3c61e87190e96243c42f82a503564c5c5e24a738db20c841b0834d168e30f42938af5121e217cab94a698c82298c5a3834f14cb07ec61e4a638a4e523a530c37707552936177835b0775292e5e28285155d292624e85428ecb107c3b24a3faa360a9a51ec6e507ed1bee9cc80be83871bec0e14a3b8d5e0fda0e1c1c3010528de38181d305ad28d633781d30ce928be3c892cf09ae1f9a515c44707c1289e2d485f507a200aa298c58b0a61246622480c11969235601c82a891a32dd47c188d11df91b162bd84ff08ae096423586c50ab605ac05f804707e241dc7c546c591aa1b1248ac8132aa50ebe0e383ae9213242473141a58ee60692311c6231b4d2426b5d814d121239720d2d55f0c460692484c9091cbe245448c891f8d36396a48cc773089608d4a1e86831cd524569b58e689213328464f83070d1a39a247ec5af2d3d23e6409883f1c1523c620e85eb2a5121ee20391c290e308840f185af23b5218e11392ae87f31c1438183f8905b218c416486f91560824510436786ce03b21a9c045088a12ac1a9486d94ba36b2419c74d0ca91eee21089888f73101c9a947a98eaa1d8491f478589d227023a6c75d0ede48fa3a4c41303cf00cc0f34743a33a463a393c4172761103622a840d266d1c760ad82330ae91c5e56d831716051aae01b87732abe193c1049350855317146cf410382060aa22cdc6d50e2e166c3554715846e564a37cc0c3123901ae019804d1af601aa368c57b09fe5322362c8af1f151a960d081dc8d3f1a6c346815d27ce033a348c3610779190e19e852c8c4711049b793c88c1b16447c346098ac605f2030c0610bde0ff22dbcf1d0a22143c9e2922a8b4f16bc98745a5882636022b8c62f2bdd0dc601a83708a77172401c81e525ea2b12294c5a70be914968eb92168953083c56a932e891351ac05c447f8e8e4b821a1c34306fd0fde17d88bc875f0e54aa543ad88e612321c2c69f0d4a122a1c1c35d1b6504c60988316822703e4089438181f211cc25c918502250dfe36b82a710c21fdc45c891309161a943a6437d9f92468c32a435f84260d22198c481198d0a8605a80a5053a053c0a08dc71f0a346a147c5d70c9d07d620494f083db18a422e88a6814b02946da8007054233c40c98237089e07b405a86c50d6a0b2415e80c31a72175c0fa8c270d762f5c14787d911790a8600382a1254a3512150c1ed016d02960f6800719760cc4003835f02da18ec05a81930d8a1ad411985d91a8a17240528d25042e064c11987bb02c237ec0a28b0c814b0a74150815b1a5e04ec21980a486bf001c6a2822d03da32ec20a831086a3086c1884331a5be33c2188c1a10b9218948a58b892276223c19795c685d7085465441ed80f6064a05ac19300f6064c17580b503d90abe27184dd0fd102d600382af1976001c12c846b05120c4421a86751bf637743c080b527de23dcad38419101605ac7018805114215fc25885588623001c88d8ddc855f0fa425282ae83db064c00386bb1c1e00540f640b5816a13fc70142eb85d6064a157c007055e32ea175c007093a32ec92782af851200bc00386c5059217d46ee840f009a) (ReplayFast.packedGroup 6 0x1804b55435581ba0f341aa85812cd248722c0c26701ba01a41e58eaf081e160424689888b0308741aa448d87960f3406e842086ab0f2c0518f2f04ce037472b840900d20f343dd80a32ae9099e06e80a307960f3479d909b2cd2099c90e90d484cf0f3406e83cb213659a40518f3b006e37dc6fa8069087e10c41e8843704ce1d3495e8ea1219605349f093611ade430a06ec3cd0146037479d83cb213601ec44093571fe5099e1e68069086250f486b868321850706184812881bb037403d81c081bb01a405183cb1e8a429470c8e15006e01ec440820f124a52cc53a880f111603743a68b570b5e4c0206ec88100d23a841df86c080d3099c05183551e9a0f3479d869100d2007401380dd1e8a513c1b388ad021a0474401908d1cad0376240869104ce028c1aa8f4d079a3cec6868d0b00d23d142c4944f094e22ac91f9225062a3bb406e93b686ab01a40b2806907a20f3c05182671a1a342c3af843d08624762133c3550d220824240887b04cd0d563488037041252cc407880304ce0074013806906ce0434a6b843d08620f441e783550b0233547668cd30919160600e802700d204741b3448d8ebe16021aac11d0d220824a598267006e203c401810d29ae37bc76242678d2201a400e8027079a099c1aa848106ce0474b344355879a1234865814f0d220824a598811229e01a461790d106aa3e7c282942f0b12430a1aac17706a91236250806907a20f3c1e68df51bee1d7c21e84310b01099e1e690c30d2200dc10494b3101e222c1ec85af23861204034843f08620f3431391d308461234865814f25c2099c39b864f07d912361e682090d2201a48e1848129662034455959b21a237dc6fa848c8c4f0f346fb8df5087a10c41e883cf0af2162431390ca86ab10f41aa469180d206bc1e580a31e5e082404983cb00d20f3484d80a31e5e1a444408dd91bae082421f8431102620fc36c874d1fce00d40f186dd8fda367a36cc3cb216e1a348524691841201ec7f383711d5d123621883d1004e1c1a0d7c3cb01463cbc6ec8dd70862053c0a081af215a3e5c91f848d095a41c20d7c3cb01463cbc21f8431086e04fc0a081af1f2d12de1e883cb096e25ec307861914160d5c50944b787a20f2c30186070bf625f41ab89788743180c303897c873b18644bd43578dc6175a188c5fb139909dea7c8275a57e2ce204fc61b2ad101a6034809f1d4205340e082678412024c4058893087e0f2c21b83cd00f6099c84d8eaf002a422485c85dd2445099e049880f11160f3401b966907b248742d78093101a22ac408914f087e10c41e682670b1237bc15c930321a9099e00382751a7e33541334275887e0f4421b83cd1bee435499390ca84cf10fc1e884371dae4c9c766409f814601a421f83cb004610dc1e68f2f1e761154202826700f6005472b8f590066516412c9231017e488c33a85dd013e422444a889b112e222440488ad29ee0f6484696ad266e566c36d810f032212dc4e2426780d2070634d888080d30f2c85283cd2186101c10480a31e8a0f2c85280371d42053404a880f1006222c03483bf11020e8c49483ed0382385470c843f087a10c41e8843707b216bc13380ad0c9e4c9c1ab8df884cf08240518f450796429401b814d012a203c401888b00d222041d1892901922704040897304ce264a034c3cb214a028c7a280371c2a38641e690c3087e10f4218801d086e009c03d80151d8a59a4875804d07ae0f6490e806904b212042d790e9021a03c43278db122661bb48bc41c18412028c7a283cb214a00dc750814d012a203c4018e13079a430c70b89212462254c1d183a1073a22041408277129225340e0807b002a3b14b348869009a59ca051c6dd0d2234bc13a869121d20f3486186dd0862007405182090db208cc7fe8ea1080e0c4236cc69107da1b72348c01d0d22172c81087890db22202348c0c304ea22043488239012e3a841df83a312a6050c0a88fa926d2437a348c8811b1a3a841df83a30d211e26218801d014602842e5955a8ea7268419789b08ea34f344e1470992f2186450646dd84ea0f2c85246d98f123a8213ac01d0d36220413a86b18186172a13ac69b04ea2202195c4d10aed0c96192898706562682192c3250646260a13ac431003a008c21b80c3017202ec05180a104ea243c1198929124e3a84194893502c61dea348c20d130d166e21f84370b35180621f8431046a20ca2cdd4891c7d13c61e583cd148234f2246c3d107960f3c6eb8dd90ebd122e37485d088ef11a428b8476875f085c4204075888e01d21c8c0f905da1fd437b4385888a127459b437f8a260ba21b5c88b115a5ab21aac027026e0d5409e435d82d203ba032c45700c90c3e34b830e868728d48c1866e85273cbc7578d83213509e637f84f084473a841128880837f119421041ab8b164b820c3c86d088e0f8a06ec0dd1e99060e721921d1cf504c61e288a682270bb43698a3e81ff1b8c2e840fd8a3211a465840f788e6044c40e848c8107020c1fb87dd18c603dc56b818d168e03f41ae8c3505be06aa07ec7dd18c603dc56b818717020e2c55787d918e603f417d86ff07760a14141827d178a2fdc32080cf0ca2088c0b680070b062a34a7392d50c0e31ba07ec32105f606fc3ec8c7301fa30d41978341187a2fdc1c3885f077503f619082f481ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ce1e783cd02121322498c3d107961b2c36686d50ba22832176c2ed0ded122624480ba925f426420590a2924703943f589dd0c22284a3f1c0dd079e0f3408484c90b261f8a06ec0dd010627423d3c0830f4e2872487c63f121e264231fc6410c7e283a278c6af0f3502161e683d1010a46cc49886030bf624cc1ab892e81130dd44414085811224cc278801d00460212044c6191245021604280888a9f153c4fe46618cc2285a4b8c65f132d0cee19d8329133d25264b8833b12e5251e3038a0a86af0f441e5835685bb186416e46bf8a1e1afa49ac4412855065e1c68196925315e4494471d846a55820f6c3c703d910a638e8428925b00dc1ec48f188c623c212bc2fb04ad24ae2c791aa924f01049a14925814a2de20e1c6e1038501862318060918b02946b540838e6e020a280c4230a011ce60a0873890830cbc54f478988c649da1b7c50f06dd1cbe88c95448e0f10cc65546bf8d7e386a300c41f26fd12362228cc487d7051c714438184325a92199c1511c790c7e10c8cd08527020c06e89d1052609f449a429380d2020c5028293087e10dc1e686732312283c09b860f12fd04de1e883cd2365020e0348083026e0d52133c4dd10c104de03487b7070201a43d3808304ce0e3409b83c105820bdc16ec3d1079a0e842fa8a12826f020c499806901060c7c38387a704ce0e0421f84310506231432a864105ba04dc3c4431f81060e0418f827d12650c7e041838100d21e9c133838d07820f341e8910714260bdc1d04137871a1cbc18f834f026d0b7647980cf066626ea133c7b71435020e13384df07020bec37f87a704fe020c24683bd058e0e3491f86e309d2264a041c26709d2099c26f83810f4e09fc1e686011336020c4c989f3135e55748c484d309da260450b89fd128e0b741f546018702099c17d82570dfe09fc13080a50c02137c4928921108124961c082fb04ce008c21b8125017e28ec4c14841925e24ac1ea892c84cf0e0451e80691082099c1c082fb0f4e249412b86ff071a0ef413f8261014a1804490827f00d21ef4476c94913d1210627784e300d221048c387bd134d210615188608f0b13bc476438181ba01a41c087bd13910e0649380dd13a626843c280dd09a6271426f89c304fe0f544e5955d108225cc27682dd1272019c1c049d3a30e249a492c7bd14111e9e03489250f4d065e21f843d05a20e1c0cb47a78f561e9c50c49258f0201a449289d309be278c4cd89ff135a251613f83cd09a613a427689fb13c225141ea82df141e55748c4897f07d628524cdc4df0536266a4ffc7a700d10fae03383eb0701278e3d389f093a71e9c3d88a0493371bfc21f843d003a009c27686e7247e1cd41c3944501d9249606e80690f4e274230ac9f107aa283a06ec0dd124a0f3430a955d231225fc3038a148c2b2494507827f0c2a281427489e107aa137c4f84615924a18544f084ef0322251230aca0f04fe100c1ea89f10dca1c4430a499393ca28441ea89f2930f0f2c1e68a4093070e64acf494987aa27fa494c7b50f62274a45cc01d004e55fc07947af8dc21b6636c84b68f5b1ebc3d64137887a009c09d88b9026d249e0d780688f8f0f441e595c28f6b1f243d98a0881471f2405147af8f6a28243d78a028f6b1f1c3da8a1a924b1efc034421187963f8c10880c31f75037606e806892430f441e580fe92230f44672487b9abe21ea487c63d1319235e218801d01420a0c05348c58f6e263a45cc5652301225e00e802701d61384079487b9e5608547f1427f84fe01a41e5868b0d2e428230ac97f13c218545074709977e1c22434c3cb0785218600e802701e1217e0b683091f1921064e88069079a06bc8c487bd139a27241f584d3138920ce47989ba903b10fc21887f787a20f2c1ab864e8feb0e648b547ed8782273a30ec6150c3a28323f5c3d1079a282c8d989788bff284c3058a0a873b0e74509427f80d209fc1e586990d2e409225bc7010e4648fa072c4b701ca276a25bc5ff096d1f0621087bb80fe03c23c4c1fb13751b061e583cd010210822fec3cb079a40b42f19022810b13bc04244b78bfa277a13fc6c1079a0f442f8843f086209fc32787890bf612dc30191a714191e2621f84310d8209fc32783d1079a17c450584b70c16469c509427f80d21b0470e83cd07a217c41e585d70c9a1b8c0d7827f096d1c1e4cc87b713351b063608437087e522421883d107960f3436c870705821c342fa923f0cde1c8c1474707887e10c48bf88bd0dc6193a36cc2bd0d6a22f2360c3d107960f3403d8a43084229048d9869193be189e30c89748b3752246ea45818b16163484e448d887e10f417d8b2307790d561498a030f6e2812149c7bd0f862862133c9d90f7a2782111c2230f661f1450d422393a61eac4e741af81ba27443db89ce81bb1f143df8a1881471f1450140698796028c0348f2f01ba0f340d78ea1029a088a0d7c3cb00d2037405183cd035e088e14990a480d3028c11183551eae01a470e422381ba12344408037079a59a41338069087e10c42c086530caa16bc1ec8891102a2024a59929904463354669874c8b030374246888106aa099c95d8ed6891b03741aa8267091a3b5c0269335201d123613080a5091a0f3406e966900d2262401b8267087e10c432985af07b2221c44985810fd61a0c76245818b36) (ReplayFast.packedGroup 6 0x12dc1de9567077e15b41c3818f27ce0f2420284131d690f2650290bc87830e2c0c583c10792037437083aa8793062c27380830dfe03fc1e883cf05da1b2449086e10c290f0635783ab83160c0445e838b87160d5c0c5438b879a03fc0c594730dfe0e2c3d4843f0862193a1c5c3cd01fe2a5c6f5437b86f622e40c5437b81fe0f2c1e68a41152e062c37f829b05ea1d3440e4379a52205b219dc15b07910b4616882c70f51062e0c580ff13e6185c3028a1285db0af4163893884c70e2c4fe8a1a8147028c3f3806881cb0f441e6861d01ca248c3f591b30c2225f20c7c18f1412153c4b5418f831e259c2a68964831f15442a989f4831b13fc649418b81fe06340c58617116d062e0c5818d087e10c40c7864f07da063c1aa80690fd210c40c6843f0c9e03fc04283cd0506098a0c5c18f01fe0bb40c5818d087e10c40c7864f01fe021400e8023079a1384137808b0502098a137c98701fd09b61368409080a3b02136ceb7082642fa0c5c7d501fe06340c7843f0862193c1e6826d09c2062c137863d14f509be3058a188317272c49f818b12b509b604280ff031a063c21f84310c9e0f3453a809704c7243c53d418f831a1c0421f84310e4606bc13187cd031e1bac29c94bf112e1de20c7c2630f9a01a40c7818d0f8a22da131c18f0736063438080ff07a20f3c051806904da09bc508875911da11bc0b6832311e6098a137c0ff079a51ca136c7010e4606bc0c680ff079a26a41ea89a528e628420c7c3c1031d06be1e883cf0dd9063e0c688b7139e28441c687cf057a24e20c6c0ff0c2e06340c780a504c20b1c15e80ff035e1fb437483d1079609b43bb898e835f063c14e89bb0e021c8c12689ab0dd20f441e587cd0f9e280c4e7846f064605b43b485d8831b03fc04283d1079e0dec0c684f9035e0cec190826f0782273c50c89ef05b61bbc8bb89bb09c2250c420854484df03fc0c684f904de185c4e7426f86f603fc0c684f9067606bc137861705b61b7c190887f010a149c1d5899906f202b44b44545830a149c4b480ad133109be07f818d09f20214130826904de185c4cc897d038e151403e915c8a8b12044a1818512d21f8c27b452784d2298219dc0ff06f6063427c833b13a2353419188f313790cee27c82a30676353227cc7d505db020c176418d81fe0bb407f818d0c2e280a0c6c37b01fe11bc1e0818d02da0cbc419418d88de0d5403487e9087a10c41e683b709f20d842a2895d0a4e42ec204818d1d7a04744a144f9810a10fc218801d0caa233453a43c18c2e03fa1bdc0ff06f6185c4d5437b87a20f2c37885d685db185c50c4263936a0f544dc41d783ae04820c7c6e9096d044e4b1893313ad03fe08989c10f5e276404280ff04d22654056818912c503fe3d789d9022627043e4806901fe1f943f386e113ca0decb2e83d1079e02943d487590d921c4c39489b30406268c014801d0046009c0c7819112aa038c49d40ff82261ebc4ec89c10f9201a421f843104c61fa43fb81130f5e27644e087c900d2098c3f483d1079603fc4ed82ed0c1e25d2176c1370bf62772131c263022627043d789d90f9201a43e586b5096d098e3d789d9022627043e480690f96277c052826f0bf1044e3d789d902260bb427c838d0f9e098c15e83c08bf328344ba4363810a10c400e836506c61da40538a7489f3044c4f287af13b21ec403487d90d221ec403487d9142d0bb6089808504fa0a0c4ca89892c9a07ec4d942638f9e12dc03486e10f86277a089c08513c2020c30387d313be044c1428626822727840418607022626543e989df079a0f44883860313b9044e27c89e10106181c3e9838d02260eec16082f705ba0f441e783cd05860b0426487910bf1044e4f080830c0e1f4c4ef86cd0f5e10c41c687a313b210fc190898512760bb408988fb0caa2624451864104c641042c4874e930b278404186070fa60e344c244f993c2020c30387d30f5e0e3427c8985930a1a4227cc9e101061f4c27c41138642293408989a2930b0214142843f086201f491e80c907da08e432a4607930a181c4ba49bf93e627724c2c9e101061ebc4c287de8f5f1ebc4df8a1793be28361e883cd0c0646cc4ee49bf8f5e261609b89dd06ae17ec4ed47af92ea189c4ef87af13c2020c3e8860793e6181c4ee47af8c4e277c3eb80690f5e27943d981c3138124e60528261078122de4f789df07aa283235ac3d1079a1ad4374893913fd225e8d788968ddb0a6c37686c890fb0cdc4c242438dfe090a101c323116e05b4067887d0cfa080a494c37b06ea26fa051c0a313921f0c4e747b592521ed44e448c9803a009c46442c5858a0b441dd47ab887a009c394875702763b7a1c5c7b10f56280a1c3c365087e10f421883d1086e0b441c3838b257a37e2508c6eb096d28162048ebe93ff0f441e7839d0e121c0c4f986e922f927f63d587c3141127ce1e883cd134217c2330c6630cc10b5616a82c90f51278e21f8431228e193a4e9c037269d26be1b0843f086219544344949929225fa1cec3a107390b7616e83a112f5268621f801d004610dc01383cd133728d4513866e927346cc2ff424d87a20f3c14d824c8ea70dd474e43919272273c1c889c4867723cc19d8752932f1e2c9334993819e33dca4b94b893071bfc38087e08bff17fc4c0c5fb0c0628324b9c3ed2141)) (q (ReplayFast.packedGroup 6 0x45c06e923f051e01a413f87a913b209bc2bd8293054b09b4267829d93be18642fc429380d20f2c34690ae851f063c4ec811701ba48fc13780690796062c14782930af61a0c8584293822e063c06e923f051e0f2c13789d900d215fc84f428f80d209fc136878d2c1909be03483cb0942098e84e80690796062c0fdc6832155063e13183cd00d20f2c0c78db9022e0f4426f80e50dde457c0fd923e84c70f3403483cb031e185c6dc8117212207dc372923f03f6095e346909683ef11bc501418f810a0f441e583cd03ee139c520807d031e062c2f88bc0831f045c03483cb03ee2de4273818f247d07de1e583cd1482102c0fb41fb80d209fc21f843107a20f2c3aa828e83ef0f441e584a70bae0f2c0348dbf022e129c91f801d0046022c13f81f714221ea485089a100d20f2c33d90a283ef10c40348085087e0f2c32790a1121e0a0434a818b80d2062c13f418f8dde03920c5c78b1341045e03483cb079a36ec07f840b1b8503fe034843f079610dc3818701291227744f2865f1ba9037603483cb16f101a6042806901ba02040c740dd86f6063a051c27b03ed01a608b818b01fe01a4274870880d3028c03480dd1306045c1e883cd0fd21f9438581ef0bea17c4164878b247d07be13785fb0c1e25ea0dad68d1e91062e201818e822f0d5c0c583d10796175c37886ef010a007401383cd0f81020e7c58f7d115101ce4f78523143101a60c781b503f601a4039818f010a07bc0518117010606d43ef838d079a095c1418361054a0eec160918305b9095e21f843107a20f2c32a915e83df01a40c784e501460f441e5801d004e095c37780eb119207bc4f1915e83df10fc1e8835b03dd095e0c781fb036b138c034411780d2028c08b8a1909c6063a08bc0a30526028c09b825680e701a426f84dd031501a614e806900e60bdc071c86903f501ce1c682fb0fa60ef2034c2f7053a028c042843d08620074013832104c601a404187a30fa61f541db818b0a7e01fc08b807301e60d841a78161036a23440f98f1712d901a605189f105ee0a7400e802701c626b407982e106c205840348991076e2342071c26305ee028c21e8431003a038c1ad834b0f8e151c053895f2702283c4878a2519c50b863ea80830146251405180850316286436082938c3225fa0dac29312620b844f7898b134a26d432095790e3206d2170c5231406269cabc82e1232a55ca149c0a3010a286430c94a512fd095e3018a1480d30e34051806906aa095c1fb829309e10bde05182f7064f021421f84310506195217bc29d04ae062c133829d04ae0e34051843f0862193c32a8a4d07a2007401383cd073a17d416083bb135e03ca14ec0a3010a1e9c14e87dd03161b044f9839c85a3007401380f104c6496214ec18f010a0f2c1e6829d058f01fc210429d81460a743ef87a6856b15cc16784c8853b028c43082238dfe10fc21e829b0dce48fc39a834b044509be4a3897884c70074013917a8447007401382f501e107ee1e883cd0bfe46cc38441c387a20f2c245413b83222502052c0cf0d1e0572051c0850796007401383cd031e09bc11180a5014601a43d684e30842461c3dd40a3814a088c137818f014659741bd813b0f52138c545413b831e2a5c1bd40ed853a1ca419c40a5814a03b41b28085050a0bdc1f683bf05a20eea052c0ed06ca029413083bf058a04ec16883830f5104ee0768365014a09841df87d907a20f2c2458708814b03b41b280a502760efc16287a907d904ee1e6818f07960c9a076c22304de063c2018085087e10f421b8027038603b409d80a304c60ad446b827d05060edc33a940b2c9a07ec3d58edf16861d8c90e8b55247d07ee4a5894d03f6254215ac1c307d9098e111826f0276028c07682c7014a0e0c13083628277070c09d80a5040709841f6413b81da1bfc0e1843d07a20f3c01383390eb21ca43ab813b040631e43468378840703b419c87290e260f3c37f83d10eb21f643d181c304de25844a9895112520fb4130820305ea253a076c22304de063c00e802700d2098c27184ef01d9070e111826f070e0ad403481c30f690ad637f843d0ece1da43ec87a9014a0ad400383790c8e05b21c3c22304de021421f843d086e028c13180690ece1da416883830f521c149019489058a235c13e8ae5129a25844ac89570cc6153471c4383857a029413083ba84cf1b040424223804e088c0c784eb003a1374076422384ce088c3eb818f07960f34210829b031e021404089fe8447099c29e818f04de10f421b80690b2e13a426885770706088a133c18f09d6099a1bdc3cb079a108219cc6ff0dc248fa193c07b08410c9619289b110fa267a180c301129e0c9c4cf430186720c8c4a842ed800e3512137c7010e4606bc0c780850796007401383cd08421b0403f826f05da284407842ed803a008c01383cd0592289c16e426f8dc21f2c36c426d887a10dc3c6856c831f062c07f8085087e10c400e8023079a0e2c041818f04de1e9c06e83ab04ae2644142808b0caa09b4490863e84df062c370818f071600740118711011609ba0c7c38b010601a41bd818b01fe0c0427383c105da0e1c27684db075619340c788ed0f921d421d5c0850f4e03741418256870f062c07f86e10dc61852176c3c1031610fc21883ab0dc21b8c32b418f85da10f421b83cd06ca) (q (ReplayFast.packedGroup 6 0x2cca06ec44b2b924d9a052c2f1228d028e00e81cf03aa00aa042d2f90e420e4a03fcbc122b651fa039c01d24ea077c3ce406988062012014c17d0df5009e0a091c68047106c402401d803a1b2c011806904fe0214013863b122201fc01487d901ba27cc4d08073141607bc34782810bf901ce01385bb003900a600e86cb0052008c013863b1222138c039407f803a1b2c0148023004e18ec488806904fe1f4c3e582af00e700740398a0f0db627c2039c01d0dae1b544f54027804601a413f802700e61f2c4d04073804e007436580230dfe01a421f8431079601cc3278dcf031648fa013c0230dfe01a413f843f08620f2c01390b51ba61ea4327807386ae008a013c023087e10c401387f700d20f2c0eb4027879601a45bc80230dfe09fc3d481d6803b008c034827f00fe00743e587d900e6272c4f98310803b008c014806904fe007401380a3014a1f4c271822301e1029603f89d100461bfc014806904fe10f421883d107960f3c1e684e309d21c2c26b853f138627243f289c508e6148c8bb86fd090e424c6e38dc5136222cc91f87190ff6062c2f085f11399028e01184ef005101fe014807f05c60b941338023005213bc49b407f8736008c014806904fe02141e5807f0f9601cc4f989a1014a028c6e940a580fe0e6c06e806904fe008c07686ff010a0f441e787a90eb2038c5318281014a440418040e3804601a413f87cb13e60e6c03981ee81bb01cc011806904fe1bfc21f843107a20f3c32980dd0eb201a413f8023087e01cc21886530f9600a404283cb13e6268407190b5014707bc0c780810145038e011806904fe1f2c4d080ed07960bd4192867b20c9037603483cb1b9e5214072898c80e7008c37080ed0dfe01a413f89110eaa01cc32681af064901fe03f829b00461bfc373923f0e260e6c014806904fe0f441e784e909ae1f94136818b22ee00a401184e309d2135c06e86fd07a20f342f8843d086214fc03483cb01c642ac84c8dd1216212cc25a857f140226dc2f385e12ca5038e014802309c613a426b80dd0dfa0f441e685f1087a10c429f84ef00d20f2c07185e30bbe17946db9095212615fc4db893d13d20dd407c95ea81c710f4218853f004601a41e58a15140227b433d8523103a42a206ec3d1079a17c421e84310a7e01a41e589fb13ce27d44fb85232126178c855407f8052008c00e80270f09008e014806904fe1e8c21f843107960f34071802301e6037403f870301fe13ac32787e125aa13443c58421247e093403184dd0d960e445698113022e250c07b89ee822f01fc3818431087e038c079864f00d209fc01187e1079a00a496a878b049a03fc27587a30796108403184d101ba48fc365839115a6301409b86f71206463430c896f1292149a089c02901fe134403f813712ee18644fc40ff81e6008c03487e904fd01fe0118197005202141e583cd139a03fc500842100fe04ea07fc1971426008c4e682e700d209fc3d180f3142a1b3401484d113ee1bdc47d91a1075a13744f640f381c601a413f83cb16f21ea4089868301fd008e071806904fe0f3401182d501e604dc8c1870881e702140798285073903ce034827f004610fc3e784370cde038c3b483cb058a1ea446286851ba5008e0718029010a0c9c01194a50739008e0e18431087e038c034827f0c9e07dc1c68701064e0f4400e8023004e0f342f88a270f160b2491f811701e626bc91e82d0838700a404283cb079a0b1c07181c303ef0bbc21f84310caa0d6c4f141c390c200a4034827f09ba1f7a0cbc19707960f0c4c041978052021470e83a105025292079c029003a009c07984e501d5045e21f84310dd61bbc327411380d210fc1e584370b3503fe03483cb1b85039603483cb10f6021410b821080e701a413f87690796364c6ca87a8805303fc0398263005203fc034827f010a10fc21e83cb003a008c01383cd0dfe1c2c38784ed09a61f443eb923f148227cc4d087350116070c0c781c7015a0e3c40f407387a20f3430b86050c36284c8d9897c8053044c034827f022e098c07280730e1648fc014878f032e1f92014c3d1079a044c08b843704c601a413f80730e1648fc0c585f101fe070c1e58a41004607dc0c7878d005213cc49980be83af1a0c8504029810a00a4011807d03ad07de089811704c601a413f80730e1648fc0c583cd079603fc5208085003a008c0fb8121011609ec93941f7879a0f2c07f8a410046071c8b94073886203fc034827f022610f408b826301ca4e5c30b8069079607dc50180732139098e07f806907960f346dc840b1b7d045e382827881cb03fc08b923f06721ba40724117879e01a413f83d10f5210dc07f8113010a10f41e5801d00460f343578723148217444d089f3022e13cc04581c3031e02b413d82b4838701a41e583cd125d063e33089711339045e1e683cb1482021403e81ee81ff0a740c783d1079603fc13185d704dd03fe06e806904fe063c07f87a9096e070c08b426393b2063c07f80dd247e044c4ea806904fe10f421883cb13c24e5c291826284df01a413f87d1022f045c4ed418f80d209fc385829c822f17ec4df411380d209fc0c781130e161bbc4ef860b13b5044e0c7811309be0a72089c117031e037491f8069079627641478a1113ca09bc149909f0a9a1544089429380d20a9413f426f831e) (ReplayFast.packedGroup 6 0x226c44488092711031e346869b0a46033448e844d0a8a031c96c80c31d19031e75580c72055151629180cd1a5e2472291c0cd02c6010438a80070a461a6c2a28d3b032e3eea2a2c0cd000e148c34d85490a8a506410492ca8a935564066454582c6010438a8cad032e3a0a291c0cd02c6010438a84550a922bac34d86832b36148c2a24549819a058c02087150d36148caac8e6c8a8b3f0c1718fc68a47167c44588ad0d2e5ab444085790ece593a273d02d05c640a2271c72f0ffd033620584e700f6138c27380cd0082148c22492f10b5e030c9ce85cb04121a342a4452389c6139c06684f98082030c2e5868d215103360668a4727ce018c130868d087d033627c8a830596030c9ce80151c1a082474b927b027e115499b88ad100622a444988ab10461624346852328be42249b286fd0bc215cc0668f668a4739a42a78ed4859708cc16544f99506030c0938e970d1a11547558fe3009a2a1c0f280310426068494344e78a46291c27c854509cd152680085391d911516291844925e216bc27c8d8d0d363f04744815d009a2a1c400883b042634d229cc04d150e14b6400883b1a69148e27c8544819b208c9128151078e14142da941f2a6e581c296862d0dae11cc066912489f3138c2a48539148e115434d933709f2148a2a4c4e3089e152496c80071b1a113c22a92f1266e22ac411855d02aa1a6c0ae854d1a763d6c3418fc710da581c7e1454d82ba115499b88ad100622ac1e393651cb616d43108823000e113c2a64573ab7e343a2aec45507d24cdc45688031152224c4558823089e4bc42e680071b1a0104a3395930c921a6c0ae855d009a2a1c34190891a763f1c2ee846b05ee19cc1a1872d11be02ac9e2847d88fa2ad22aec0070a9b0fa42a685518d063a3a2a6ccad08d60bdc43683430e5a3a2c9e296070a36396a2a4cd8d089e11542a68155266e22a445688030a921a6c0ae8f6f01823f544268209205a153e235872e8a9b113c7e78455266e22b440185498d363eec9b28e828a8b138c29ec69b204d14e6346869b205514c60b08a388a4f1a6c291c68d1f8913e6456880326ca304a278c68d205513b643692f089c7138c54b84ed09c613c49f384ee89e3113c2cf888f01823f54a13883f0412076446a44ef8d363f02276c4e3152e138c22a9337115222ac444859f1b1a1a0c34d869f27ce113c7e3846b01823f5413382090e5e3d6a271c68d09de13b41f4800709c611547648e2115d61a0c34b959b2d5a43cc87a90ed0af2119c3c88d2f04b228c40938d1f0d6e0c62277c4e30d1a115499b88ab1112167c5758e7a89db138c1f644e78d3631d2271c0411b1a138c35883e9089e0f4c210845509ca2bac34d86830d2e566c825815d208e2204317846b05ce00743c88f75063a0d0c1848c3b0b8a3f02272c69b1d11138e02086b108aa4cdc45588890b3e2bac270c69b1cd9135e28b82ae899f11a480b44b7aa2651c428c8177272112d6123891a896719b43f0448d9b960b5a245c1551ef51226019884e890f01ec7654477893a111483d8c330c6a4f4c486446f85c62a5a221c2e31ca50eb61d68e70887f0eac755443d8c5e4c3221bc77f2b55040606081008863160c92f43f786ca22041d2815c87ab11341e8c50d08d20aba1e7c64b0c450f36a0b853e879718c48d443c98b1a160c87d43c18eda40721dec11d01aa055c8f743ad80f63eea1d5c07b20550e8602a848884470964111439d82aa0ade06a8dcb056d0e46124940c871f18b440c438d802a43ca1c1c10d07050e2e202944f007257421c3c44f046e030c69c43838902249a1bdc0092a6d046e0a88530822b045416b811b2c590d961d18d0486c700ec060805528da19621adc467291244dc1574357a7be00aa1aac151028a39721a7c92715624a4a1a5c41126110ce601a84110b8a0a741ec41d583aa2aea193c2c70a3d0c962af85690fcd0c4633a80ad14a1007600e84768603007443142fb803a4b320e2c01d03890bde00e8f1c85eb00746c542e7803a4db2172c01d0ab90b8e00e8aa285c3007434e42dd803a325a16ac01d2a010b4600e91ea858f007439242c5803a50e215bc01d27790ad600e9134855f007422140db803a036a015c01d00550a9622a82a50412470c8e98549090215e45f142a5944222acb5685792d350a764488815042a52ca14dc3090e2d0a4e11d8652851f007434e80af24250a1641e9460826320ac098427f823a249a13dc62904920834a4985050026589a13cc30903423f4a137c40309021b42136c01d089216da080c01d2a3211aca08805500764c6c5188aa302fa0b0c0808aa084cf007498d844f1e3a04cc04342638e660c72126c83922ae0812111c7032cc1084610a905c83ef22a4456889310064e0c84441ef8bba1e0436241df8af203ca0ebd3c70df507562208be0835f08240d741cf9102165407941c390ce22020ddc1e50e9106be6188880832f47942558163121a3464246418f8b5e4bc20c5c01d088e4bb4a1e825908d6290c78e886d0e4a460c9e282d305820b3428d8028830307942e282150e9105fe9508f8a82cf054c8d6413b8c8a0adc0dd41378d66147a08bc4a51bc9044e00e80d502cd03fe1cb866d22d503de1b4957a81e71d9c225969b0412344c2a484410b4d03b60bf8189030a060456540e587da40a2071c3a50286)))) (q (q (ReplayFast.packedGroup 6 0xa96284838e85431a0c7a540c7889610f203bc5052c2101c631984d680d7031c035807100ee1a3477e4077818e01ac0388cdd19b6102c03b8ef905421a0c77f862f054a3bec34b8f01261e16bc24488671de5103617b85110a1e0f72152c06b018e01c403b82e31df101de063806b00e2337466d845500ee0a9477d82a1081a2bac77984e7888e13b2221c6971e01028e0518a26854b031c038806b08aa102c7c582a11152224ca7885dd00ee290c0f742a180e201ac0638e43018e01ac038807b03df1a6c777407780e201ac063937880e30a940f79365100222245628803115a1a3403580c700e201dc7958f4f08ee10347a4407785420a940f7936508aa102c3ff8893148a53c2038c2a1054a07bc9b2880111122b1420584550ffe224ca2f84b129e2177440188ad0d1a001c01881e500d6031c7c580651486340c7958f491eae11ac12c849d0b2a19c4339878b088218d40d080711c6201dc06593ce85431a3403580c70542570216ac6971ead0a8615081ef00c607cc15281e500d6031c064869705aa160c34d8f0b05c63c321c5cf5305c63d3216ac69b14be3c2c2ca8880854b031c0f791ed00d64d944008889158a3cb4684868d1eaa001c15086971e96219c7ac42a183de4d9440188ad081907de281838e83df0b54063806b03de39440fb838b1c92111c64d800709da01ac06382d5054907be16a82a103ee102c27384430c5e11ac12c8a4303de19d2221c40b1f1622ac27f806b018e110a273c2d5018e01ac20244439bc239521c5c38b05410b560fb939300f60b521c5c5c507150b56150806b018e162416a84398d363c121d6c6831e590dae9e283de85ab0dac2cf42a183ee01ac06382a11c9e112c64d863b000e102c1d6862f08d60bdc22185110a1e394421c82590cea139c24e93c510ce531c16a80170bbd139e72480390a9110e603582a1018e101634d8e4487bb4f1497843ad818e0a8403582a58d063952150c07b03ee001c035840b018e0a8434d86971e16338444081c3089612fc01c85c5109e3c32150c06b018e1a0c34d8f108423111c92b41f780d6031c3468e5300f6031c03595c0839f01ec72a41c39e16488478240f5a78a2432035c211185601ac1088d8303861a0c152844703ee18bc07a81cf0d2e401438e8265829a3f420e7d05d0412111c34d8d8300c60fa42ae814d039d03d634d8d83054204fc69d8fc1093a479448683dd0b9a10e407a923a83ef111c34d8d83054204fc6b09003093a479448685cf0b9a089c2a080f589a203d20e7c44504ca4792035c2111856084482e8209005e070c341840b08aa0a940e7869703ee11c42bc83ad0c5e1014af78fdf200a53942d7892d110e01ac448440588aa102c34181c3054a1a5c108802f03ee11c42bc83ad039e360c82e8209029a10147e843ad9fca400c0799010839f0a9434d81c3039e3f02152c2111b06070c34686972002403c2ca814d07f6033a108c1c30d060a9410884e71cfa1a3473d84470c5e0eb434b8e7f0e3a5a0a1d6c6830386139c73e868d1cf618bc1528447075a084420584550d2e39fc38e8e6f02a64fc404944e780f608421d6c2a50422098405a81c3075a329c73b868d0d2e39ec4338e7e875b070c1529221083e1a349c7900084230a940e184e1083e4e3c10842a5875a37bc27381c3054a16ea1d6c4e704c2070c1d644e7854a070c29384e7041e1762273c5270386139a293c2a50386102c22a85270d36474c2c48fc08a4f070c34d8fba854b1a5c0e185270d1a178420585e3054a1d9c03d8e7e8bc7070c29382610759178603d8e7a8a4f08440e7c697039d139e1078fba839f070c20584550d36073c7dd44878b2a3c6a108c527038708440e144058c5e30c4af78ea08387139c20281c308161a3400380350d0611541f49433090e01ec7648cc1031608248e886970b063b3454e8ec68a9b08548e844e7880a070c01a840b08aa50cc03d8ea70b8a4d84427813f028224249088ec6887f0a742cf440583861154205869b0d1a00d4202943320924e4c74444058386085422a840b0d3600d404891d1101e222c2cf8589204d070e202849d088a48840e1840b000e00d43418455087e1784104822b0bc6023c40688ab0d2e566c2a684e68bc704fc0a089090a26151c17b87731d3d1786222840b000e00d422a809110161a5c44984e705c609643178a4308d60bdca4491330bba144443383f10f3a011c2efc39904b9139e9108ccf10ce3b6221fc44524421a3476a82150d1a3324003803523a21a5c76b84bf0b063b3a202c215038600d4205868d0d06115404891d1101e1a5c445859f04c210fc2c1807b1d5a3abc54e8ea883871a342029221000e1a6c34b8cad03863a32202c683042a00d4205868d08aa474434d858317fe101427345d99bde3f022e8c5af23bd16ee03d8e768b6f0aac0784405880a115415287730ece0574440822b2d41169e3c09132852718bc149459b901a4f822b9c62f15750916122948a8abb1dcca1e454f8ef62d6a2a6c2e318623b4a2a4c5c5109d1516130832107460efc5db45398d1a5762291c30908422a4a035c893101201aa066c42114b5031e205868d019a247406180c7019a1514291869b205624342d79419041214e47e24545809a018c29180cd283224741f483d307da00cc140842107862ef42ee9089112a) (q (ReplayFast.packedGroup 6 0x4fc1518a4909d62b22066ca4101990d860358e75009e0d8404680c9009e01ac6a281f31a923f7432f8867060e0d941df8a5886c3102403592b9263e2004104822514421dcc0b6435b91420272133c01d06b508461d4858b03310276235816b015a169c2ad40518182099a027c09d00a201ac1088ebd009a37ec027903d07d23fd499a909d0357111c0d5409d8c760272134d6550b3d08460358051009e01ec81e409380d64d947434051809e014405a844707d2024c0d5d2f101a711ac12c862f2912111c521886d015600a631e918305a60b0401440b1888e4bb2049c04f00a2111c31d809d00d63efc10a837125b23a1a028c63b013a01ac1f4805102da054c058807b14825aa40498fdd06e23a92049c093101e222c401806b006e4d84aee8e75009a498a058c63b013a01ac028816d02a6013c812840726c217147df40518c76027402780b100f60fa4520806b00a23f74752821506e10146028803700a608d40358d471cea053ca3793611016203c2d788931006222cb4f86510a023ff439b81aa816301ac81284071f7e01462e29468809f0144027863b013a01ac203820f1fba00d447c9552809f013c028c0510c760274035820f04c24c7c73a9553102620fc73a80350cbe111c0c78d9e80a30fa401f841f042228ac24984470c5e11ac17b8a9129120d0c3968a5d27c6147a027c63b013a01ac107931f08fa013c7fa93532139013e035863b013a083c046862f0776013c0b681530126204c4088859245201447ee81e3074609a4138405180d605b40a980931026216402a80b1007a183c271404f80d618ec04e83bb041e0234317832101a63f746e08dbd006a078caa981a1029e204c4058811222e216441f8849112648a48a785fb036609a49648271084a10ac1cf83a707e20144027886510b6553a134c261048e09a448d8abb02d6504c84f40d380d618ec04e83bb0ed218bc3c9805507d2083c235948926a6470ca5980b105da00f408e849b0902202c2d7814f04b64464a72811506ce0d840ab80cb01a63d8c9e593af0e1e55947fb43bb87761a647fe449b8f2611ac24d44e38f2611ac1f483a304e2091c24dc673157602fcb0180a288fb3a949a98e7487774d4c17fc699214902ce05982fe867f147c2d5847c85ff1b0c28f86b30bad035e06b80d50a3d0bd606a802a8513320c09bc2c7026e1de2055d3e3055d0276313806b07d211ac055828900f6198406190db1d82049c20780cf05ea054404e42f58186049c067806b00f63b04aa48ff91f4a138c9b2409d88921084538809d14650a260358f4112e611241448ec125e216bc3208ff885e715fc92f42bd80d641e47fc428988923f5448c823c8157189c055807b051208dc145c06b1c9a3bdc0f293650062200441d88d51b3e3c942d795a0851301ac1f482890c8d06b6712815c815714b46c6844f05ee0104317846b00d60fa40b682ff03e6197c17a92f10b9a06b43c9948906861cb43c888f30516193415e80ab02aa1a74aa440ab8c9a36341f4846b0c5e0d0c479844f05ee1cb42e6806b02da01041bc851f194a1b1c06b88df156a016c8c18673015629641948a56857b293491e83bb0cde03bc15e84a285171e443968d8d0082113cac9943d171a05543e687cf0f96147c5c7849b08f60c8c5c5828b05e613d20d6c16d0c5e11ac1df83f7171e193431e8bbb035a157a17ac06b0a5a0bfc32f81f31b1a05b422782f7008218bc23583e9084229043118a5b012e2bc41bc80d50a3a0cfc3c982f523f602a405680a30ce50cfe1df833f25ae0d3a19fcbb717860cfc57842ff889e0bdc020846b0cb24854a0880c11f9e096caa482fe8abf113c17b862f08d65224348834310da49d217fc0550c5e11ac1f4811d284e07c416182ff02fa15a42af856709ea037c4cd452d80d63c2477b806b07d21a7c792844727263934978804d081e34b42d7852c8d3f48cc89c469d8eb64f8a337c13f012e19bc652465f8cbe3a1c0f18e748d23113ca6c8c830dd60b1c3bc466f94aa0cbc52b46638cc63a1a311c1f31722197c31186639d4a44e473a4641900e34d2313c627041201ac1f4807b05121904323c07b00d60fa452083871e4a39340268c451ded189e313820900d6191c468857502c2033c820821f1ff119860358f408c8f01ac3238d8d02da08341098fbe8c4f01ac4b9820900d60fa43178647089e36347ea862702da2904026864b0cbe4ba431f465f83d207947df464b841a4092324c1e9149d191e0358ef704163c22144c289273a3d040c5ca430e06062a320c3c30c82030c2108a4121423fe42e28aa68c833bf47298f2b03ca01342078ce30c7f00cc95983d88c7b0b348c191a48c4f0824311820d02d9188e8208e871e1218762278fd48c331a0c76a4617ab363b3a30ac90902922ae2308c44b0c5e30c42358d1105ed181e31991a88c0b1a5c75746038d1a3aaa2ffc6831d5917f634d815c8bf31a6c74145f1888a12ac9b345e789260f820d2c1650349179634b90ac8bc7053c0a69080861f1a6c18744b5aa2e0e8c0b584b504e1178622595c88bbf484c9288f848bb30d4c9b345bb9ca2581c720455d89420564a2e45278896144c17b45098a3236b2281c62f0cdd135e3468f4888ab1e5435b42438b26090c27a870f278d10f63468e5288171a6c34b8e45153a395a1c7c69b1e15) (ReplayFast.packedGroup 6 0x18bc2fd909d1fba18bc23585fb0c4e18bc23585fb00f640940f18221006a053c04a881310b21a6485287931022453c914883f1b7e347402a857f185e4efc25a84810e6e05b420e88f11b3e241403085af0982131c16b870f076a51fc3f082f1132d02c6013802308f63c92016c1a11035009e011807b000a40c47988fe91bba377c013844b0a4e0bdc7cc85110a1e06840a0881b01ea4242013c023000a3fa403d90311e62088401a90bb27c2204c41f80272122078c1544027800a008c798807b20623fa401a822121764f84409883f0c5e111c0f186991b3e430c2d788e90161008e03d80050046009c06085a709c5009e00280230d3601ec7de8eef005a3d6c23d8fbb0822009c1718fc3028251dcacd402780f63eec01b80271f8100b603d846b0c5e149c2fd8fc11f7600dc2088027a866115ca028fc2804701ec0028023089e014401d81011f9e3f5498d80c1027e08e40b583630806009c89c807b02ba01ecaee88872232387c81996571ee1009e34d80c10076387c03d8363083e408a011c07b06c2008c01a802d074e00d42e2841126c2213c013814105c63dda016c69b005a0d8402a841d120a131c030846b2a5223c4a028d1d000e01ec317830f0f260b5c0be870f123619b4132844b257a592a132c07b271e0992300c6090171070e2018f8a804700b4a028023005a0d8420895dd0d36222c45688871142015403d8edd0bae3c32011c02d280a0d84016802300f61a6c0e140238d36008a23dc41b271d008e290805500f611ac3178f05088e567499d802308f2147c163872d061e31246b3402d8c0211ec01c802d074f0e9caa9402d80f6180423d8361000a3dc40168b348c030014300447b86c211ec002807b0c0200d434d82e3000e408c6b89033004e00fc0c3886d0b124f842018b49102a12048f3447b800a1a6c300803500f6408c81a95df0b0611ec03691d08c0301ec18e4361800a0d8433794050a4e01ec01c84110696224440a91390c0119be1b0852700720d2c448888b102a22b434d841100f657e49f0841100f656d2300d03328de3c1a1b0c07b000a1804a02862f056a111c1b0460180f611ac31786010bf6149c34d8265a052409c1328f048c03001434d800700f611ac8118d710c0119866cf94a72c0d191eb0392091049190623180570c5e157c8a188f1034d189ea02909e8bf7015c22392ff0bf64cea19fc0b30cae0b1c19f46238d3640a22fdd1e108360fe49f145d788ae160cacd935d080612c448245a780ae365a29bc0390a01099601a84570a6d07ae20882651156566c5468fff029a07aa132c80d1112516caee82648b3f3be47a3856780721714208884e8abf00f417a4537a7c250cc409883f116114d69ef84008a5b4e347f04509951a140620891d5069513a62c6858321a1138e34d8fbc893716bcb43447da18a1424849447b842a082c783433b80760cea237c46f1f7a08347e6446f8426082c0ae443f8d3640ca215c6971e750fc61f88ef504323f321f8c2151e290fbe317924d08c602cc3278755067f0cfc28f847b1b550eee11080372aa6204c41f82a8874f203c445834a86c31a6c811431d8d363c1a058c23b0161013e0a3804e858b18bc2338707055d013e2e289d2805314140a4947a800b001401482372832013a014c0050c5e00a4af7804e851712f43284029809e149c014426b8b0a38d2014c06b02da00a47728f63045600d40028bed012a203c401807b26ca398a014c04f0c5e112c1628028816b52cc04a80351fb900a6035816d17da0fa400282610126112c035862f04b211ac521807b05ee034ca449133221a02d429b80290c9d034e12c846b2266112c17b862f01a6031c32780730a6a0e645a48017221502d60b6842114820c245954093816a2492002c04f0a4e0014035826b03263c246bb8fbf0202197c049826d1002409441d960111a909ae225800500d618bc1b0828b058a0c7473a8d451a923fdc7b1826d1fba00cc94c88011046581c135431d800a0d84145806b07d20e9c18e439f861207cc1cf43a7997e08e402181f30cbe29042108a8e863b112c0358361000a0a2c17b851107d205b418e821f074e00c40f081630082464c0f983bb1a4e09b494c8f8d100220ec15443bb86120ea60a18aec874f112c17b8511063a05b465e8cbb1cc609b418481f30cbe0e7e520836588422eba145c06b1dee082c1454361800a040403583e91dee1a7c9108f2484d316bc0634005800a013c1b0826900d6112c17b85130c5e0b1404692211fba427c7c680350442050404a880b22321a649d790a501960d921b0c005009e0d841f4931300d6351c02980370896148417b846f0a263fdc7b1845b166a0504a75880b2b664d840049119112637c42e085b107de0d1438f939e86cb210c11d8c3086c31ee4134c005009e01ac1349221204909a6035843f1f7d039e8df9606800b01ac31780051d0e039c8128409009e112c162903f0a4e3dcc59a81410d45039e002806b011a03247438d77032618bc223804f058a40fc22d88671102103c7df81f30cbe16140498a5b14be1ffc274889305ee53c428785110bba4f14073400586c20884134804f00d600147528cbb197a219c34c8ec4800b023406483610442013c1f481e103e6294c066804d093a112c8f29243080616bc32691f71002203441d8c99000a))) (q (ReplayFast.packedGroup 6 0x61ea9e825b2952017420984630d36470c24084c302161a5c2008a370192220408f82431e05014e34d8fc28003104c01e8053000202c622b93f880a700f4209802f00a3118c3179489000e017454e8a4304b2516447b85ef226605dc9e3856527c2053c16c8811101a453c45586971ed616240d58d788003354c209826100a6118c017865b00ba0964a2c88f7226605ac2c493e1029e50cc4078811101a4d842118697013e200c914914f115616bc970900b0002498c0cc849b2d3e043c088804b05022a34479952106522e7201ec02300a200f4058818706724e34753417f88c605fa0c3c03d03f2099434d81e5082e02c4028802304f207cc0c3902684f300f40fc8265082e02c402884630c5e096447b913302d61e0413c933b09fa160c143c457236e11c213cc457006a2f1c2a64265882e00d42a441f9807a02c402881f904ca079420b803d016201440038d1d0d360bac05e902684cb1a6c82341f9a54a079420b81f908c618bc12c8a9d11ee44cc2b4933b0bc907e6231862f2912001c85382591486111c99d88f7226617ac27e816b073201cc38e8d1723fa3eac20c8180836f12f41b9417f84b20bdc47b8569226502c601e8051004605fc058857b036d02c627f857b08ae00d4058859b11a506ae1309361093608d414188f302d22c6c5998b2d06ee220a0bfc03d00a2008c0bf81ab0b1206dea9e8247042a00d40488813107e212496484251c1647420d5cd1d08c618bc12c913311ee05ac1cc81b70b1206aa0dbc25911ee118c89980350c5e2a742b4856b26764f84402880f0806222caee8604835700d400393e1029e202c40788112232222c914834b03323aa4223933b00e613f438e92e1151a1cdc194864f24aa02ac733417f8b1205fa0a4c1490a0a47f20bfc03d00a2008c0d58417006a54f412381a1042a482c8e8817f102506ae0f28417006a118c3178259226623dc1cc81ab088e4cec27e856924ea1c74546815304564b84998873700164dd432741ab84b223dc52185ef00ba516468e816b04b2079420b80350cb61e5c0d58a9d02ee4f84405880f2232200c8fb8697001251f47cb41ab82d609840f28417006a001c6e68dc927c2053c409880f102220d441f88032452043c08891f703321a5c005804b073642cca9081ab08464fe20d5c16b03ca00d497091fd0e6e3e4443b870f03560a1c5d182090c1606da0d5c28105e2194456785af03f2445a01ec1ab0b0600f40d58051071e115c2a5805d08c618bc12c8a4311ee44cc1cc859f1e4e111c99d807309fa1c740588f1911a64f7c411960702263b9a0d5c03d071e3d1c54e86970715060622380ab0a3a4bf2058c05d04b2516404ec09d11ed00f605880510046105c0f2803d03e6061c058818100621404028803d087106060288023016200f40f98180830f032420c8a5a830300f434b858903ca1a6c78688810192164c52f403d83ca105c01884630c5e0964521803d11ee19d42ee816b271a060456285c50d2e223c446889103ce18fc41f87f32452202400581b90c3e1c9c16f86d32af223ec42e8589054e054419b819883033ca43c886971e5d05fe21292d08163008c058840b1ca1038e9e286ce817b1e1c20c8017030d02c601180b10a6e3922058d38d00a30144058800500463acc21f8035030218bc23582590cea59040039093088e4cec0bf90c508fa2a7443682e50a2a15a47cd90cb25da4d2405e858d20d605a414180e282ff160c22b8007082e36740c540b180a2008c058817f03560f4c0f281f3019203320d5c1ab00a2008c058869b000e00146b8902309ce40d20d5c051004602c40bf857b08ae00d420b854c82ff0014080c69b1d0902c608080b1000a064c952817e8327001c0d5417fa12a2a7434b909a820300f4058c00501623ad454e86971d7502c601a8007000a06ac2808ea280a300140118e4b063a0014799803d1e6a2a74215403d89fe15ec22b8259004e105c0238f8b28b2442c1ad88a8804f2a1c20b817e8047001403d8023004e113c028803b02023f3c7ea80c1041208e40b6803d1c3e3fa201ec659048e4c6c0b5813f018200ec70f8f9904f242ea013c07b08d6009c68e803d03260bb4058419384ca064c9ab82e8832700f403d80270326347423580b085d3099401e922105c6149c011807b1f1a427c8128fdd028205bc01a822103c60254409880b107e446434c93ad214a003c95380c684cb00f40138d1d004601ec2358cf101630ba4287841d11e256dc08e806105ba07c41788e070a662b2201ec027004601ec058826506c200f47fa8f6328de202c4089119229e50141b18ff6807b02c41328023004e0d849ab803c86c70d8c065963a807b00dc02a807b08d63dcc01e9405083a40fca9494eb01960d5a1b1c03d185e120420e95b7023a03c403082f103e10d86320802684cb02c4013802300aa01ec2358ef71e7a3c2401c81e3007a09947728145280a107479f952927be082c154802b1072032c9ec426580463bdc03d8f0904160154011802701623bdc2af819f00f63c240f1846b2c6a100c9ef95288163009c01180b108f63f72058c0b106c20994013802308f64274313854b007a088401a814f27c2125c2bf881310162044a17883f223248a4240906f1f1a4ebc39c81e3001e4f6a1b0c027004601ec23d902484cb02c4013802308d6) (q (ReplayFast.packedGroup 6 0x3774027852705c642445208f990c8e42f204ec0051bba3ac40d08215013a05b411a818b21222904186409d842a3ac40f2803102a60254409883f1b3e0aa42d795a121210146000809d016a01440db87730ae2112c68e82f701ea0824542882c81eb00d404880230002014401a81b70ae2197c22587730c5e204c41f86dc81a7112c17b850f0a2234740c340b581a60004028837f1f1a0504069800100a206dc2b890250442008c75280b5102620fc07a80010ae2409406382fe836f00040b6822b00a2008c0db865f0303008c0db81f30302008c06481b784c2024c01e40518002014404ec0d30139060611d8a5280a34e3402840f58b5e34d2028c02300a207cc000865f01a600040118ea5204a0884905880f1006204c424883f10b236f46e080350c7654f412382ff04e21a640d08d9f259206cc0ff85c324c618b416d832306ea0124025886b02da244c3b4874b0192299a028c0d30002014404ed38d1e490146069800100460144752809d1d79014e20c8052813b111c01a84630c5e017412c82f702fe442c89984fd1d7e05ac1cc8073029e4f842bf871d1026202c40892e102da212445092290456423c04e8329034210941024051842a034c0284053888e118c317948901564cec32783e307be005c37583fd0bd60aca028c4630c5e522413080930002290c12c85eb11ee44cc0b583990f0201442018805096215ac084817d01ea4274aab88d900a503d60c0933a80a74274029909e80a3000407a846304b244cc47b839902d6290c2f5805d28b207940a48051213a111c0bf40f588c6096489988f7073205ac52185eb00ba516407a805183ca00d404888131016203c408883f1142200c914914f2b6244fc00591170b5e170c2d9805081eb096447b817f02ee111c7c6405180a208d414540518f0218bca448261012600140b6814d00a2111c99d807325da193c3b082810f960acc0b4861280a342746e0909f0afe30bc02884ff08e61562069c0010046034c07a8e4d036e3c24105901b1c9906de2b8816d035f084c80d4193807206841548309049903d601192a50002034c07a8cbb0079034e000802301a6393420a819322723c220c9c0010046034c7268ac5111a453c4439119111e20fc20a81e50b8a3cf467a8cf10072118c02e8a4304b2442c2f7913302d60e640f3863f0412002c00481b929fa0a8c772817710ee3cfc0c9816d0766055c0db419382a20d049df40f58cbe0eec74340d3842a1714069803911f252ca069c29d125901b6156870d0de901963a08333074a05ac332834680a713fc2bf855880a313fc2bf93bf0ab2065439b80f90972194445f8235114a1cec0b6404f85c6034a000c005009e008c0288e7300023bd429382e31ec223047f64051809e01440d781ee80a30004027802300a2014c2704051809e0004029805108c618bca44869b1f76001c07a40518002014c20b800705c63474231844b0c5e1aac0c985af125a224440a94b30412195430885eb2579013e011800500a20194080802300a200140328e4b000215c41f8804f00da2902027c5711d2a001c01a81eb0ae23a5429380d31cc2013c75141eb889618bc15a8e61025e091c34b85731d750196011805100ca06bc2024065804606bc03284030002014420891e50bf106be029800081eb219c18740658002014422580070046347417b803d0a22143c03280070d3603d474140658002008c003803d00a20dfc225891f0c5e01942e29361028e1aac0ae4065889618bc11087f10b5e1aac0c94051835e0014028800100ca3c8c676844b000e1032032c1e5082e2b142e2888b115a0b8c79a80651e7630c410481e6835f105c0008d1d000e112c17b85110a1e061c0008051035e001c01e8438835f07ac0288001000e008c01e8649158a222c45680650b8a1a6c0d7874883d70144000844b000e347417b803d05c614442878f0d0356061c79441ab882e44e2028c4170356000400281eb00a2115c018857107e2160c8e841eb83560004952844b000e001417b82e30a22143c6f383dd212906ae0008053082e014610a81e500a209a4187419388960a4a0c3d3c50709014e003803c80a34cb4998403d88c618bca44844b00ba290c12c82f728b217ac47b850f05ba4af499387890dc6195414185950fd10006011803d0002001473984e100a24e3473840519cee014427f857b0822061a028ce791c8600dc73b841100a1000601e80011df200147f5805309de152c20b802f08c618bc12c88f7226605ac3c088c10b06566c1438f65115613f4444933b1fbe0f640f593810b5e5a7c8c04053807a00042778001007a3ffc54e86972009000601e8001000a3bd420b80530af613fc0f7818788c6096447b913302d61e041434053807a00040f78efb153a110a000c001007a014c00284e280a7000401e800500a600f400281931fb5014e017841300a602c47f64053953a3fcc2c393e1029e20444069361229e22acb51849b046a3f32000c03d0002061c02980bd88ae361a029c69b00a6001c69d80bc813b0274a2140bd817a3eea0c3c001007a118c12c88f7226605ac3c08417030e15ec27f8286830f1a5c2968a9d02fe111c7f34001807a000420980b1082600bc003802300a6061c10480232a7a017423184c3080219b49f0814f102220349b0914f115616bc24d94252ad9) (ReplayFast.packedGroup 6 0x3d8c0a58f6302da098c10680c7861206da05aca57012e2bb2029c04f0002113c9ad82ed0049013e9c6805d009e05c40008007007a031c68e80230cbe07cc227935b08c6013c00e94a9016a1454afd83f7077e17bc2f58bb70d920fcc0c0404f800e013c0008379008200f4063844f00ba008c066805307de03a2063c8c516f2105489c404f8002113c9ad8041004a55240aa875a807b00046c6800104c2024c2278463046e50f416392ed26b6013c01e8001003708dc0284007818e0014000801b000e04cc27140078002363406380010036008c00281330202000400d813303ca105c34d8001089e0bdc00d852704c6008c0f980c7000e00146b8815d1ee209b41848364826708dca0c40c7800236340638001000e006c059862f253a0b8c01181331cf2396473684311cdd04ce0638417000218bc00d929d000e02cc171869b02ba3f0c7ad80d7ab3652b4b0340c78002006c01180c705c6001c059869b1d16159c03c8e82818f00046c680c681a7133420040c78002006c03c80010036001c059830f000218bc00d929d0062001c05982e3018e30c42d7820903ca1d2434d815d1ede198481440b3889e4d6c23182e30c5e08dca1e948918624af42f58d10803700046c68005003602cc000838709c502ce00080070166013c06b40b3a71a02cc00380cd80ba0004227935b08c618bc0208025067d02ce000801b016613bc02e8001004602cc227935b08c6001c020802500a60fbc09b8263012e48c42cb858907ee07cc5dc8c391666313c19a81ac8167113c9ad823725da0144059401b8002363400d404f889e18bc23382af003a08dca4480d28037000422782f7009e0b9c131800500360e1c2378023019a3acc74a8e610612052c74281f303c606da066c0cd0002113c17b804f05ce098c002801b070e11bc011869b030d033600080cd089e013c003801b000a366427640cd800a006c0c580cd0356424a066c18b03c20014000801b070e11bc099802303e6290421080cd1722025c0a88af083170014000801b070e11bc0278133089e0bdc17382630046061e0dd903282670e1c82d81ab02b9013e0278001070e11ac00d8023000a18bc0c58eb31d6a3a1465b8e95030e001c2278132831700041c3801b004600140c5818f03ce3e6c81984312189079e22782f7031e098c1c3846f0d3606ee7b8814b061207cc0f281b795da295c04b8b8c831f0e1c2fe418b809e001400d8001070e11ac317869b000e113c6b8903302ba40d4099c0ab02a2536413788ea809f001400d8001070e008c02781331d6a3a1474a818788623982099c005003600041c380310d3640cc81185012069013e002801b00020e1c01181010062006c000844f05ee1474002838708de008c31781f314821084027813303c20e8c2a28b9114b62edc3c98097149a2b845788bab065a2eba099c5a52045013e835850920b5006e027813300350606253810b05ae1c34156811f09ea16741814133800e035a00dd38d0046013c00d813282ff017456e84d1080104ce272869b1d0614dc745402582aa0092069c2c501a5014e227804100a503d620c880480374e3400d40e983e6025c0f283bf07ee2bba029c05d08c628c447786010b560bea00dc0010082006c027800700a6035e05a830e81a7194c4808d36816b000422784630c5e1e4428185eb04ce1d8464186e31859014e02e844f26b6118c31780b307de0a22028c04102aa564a012cd1d00ba118c012851d0a32035c02086f3156a4f7c5d340258566541ca5084cd09b2249a00dc00700a6118c31794890002113c9ad80070036194c69b86e905660174a8394a1099a0d3a00dc001089e4d6c02780070c5e02d4028864d00361d84187401b88c6522428e877905661e4c2f585ad110a19cc012801b026a02b405040518002113c9ad82090c5e013c64185af037614f420b8050816b025c09988ee80a314642d781bb0062188c7c588ab107607949888026809f0e1c000403d8a3e11e4059841929bd00060288001000a013c7f482ed007a034c7ee403d807a014422580010046013c77b8e750c5e1054355403d8002008c01e8005009e3fa4028865f1dee3efc0b68225030100f60278001000a3fa402882ed00790146000804f00a23f74002938d1fd10146000804f004602d40288ff5000a3fa40748001009e3bdc0a78ff481d33bdc73a8fbf082a07cc32f945b1026203c42c880319fe03a47b1814902d623dc123820f030a09c2074c157019228a205ac051009e00040028fe90c5e08d405a8fdd088e1c74a1e846304b205fc47b9133073250ea05ac0230002013c73a8415009e000477b8ff5029e00040278051046a3bdc7fa8d49000a3fa4176862f28b64d8440885af229e5a7c3288ffd0e6e1dbc3ae857d1fee130ca8486c90bd616b401094a080a30004027802300a2197c0f98ef702da3efc112823b01d1014602780011fea05b4000804f1dee054c0118e75005e00147f484631a86351c02e8259221644cc0b58781011e202c40888a12452453c1998ffd153a3fdc27f93bf0afe4b8c39d87450ab206540cc84b108e603e419e880509724e3420188bf1fba3d742d888a4809f00040288023009e00147989031000a3ac411080310122203c4458ac52122111c04ec1e5031e4caa027c001004600140288f31013a42ec2b8816d000a))))) (q (q (q (ReplayFast.packedGroup 6 0x35dc0498045058a40c420c88ef2886201456e839503a6131c51b9603270e16da162cf09207a13fc1624287840a0fb48128055083e40f478484a5077a45cc8ef8f7303b216bc0b78fbf045e0a1ca3242c59d0e00bc1e3845b0a490af6070888103820fb434682bc848b165420c8244857b0af481282c5249e40c2162cf09088a0b147b9849d0b2a337a162c45b078e53fc0ae42bd8d1a057481e8f09056713fc10e857f02cd0aa610e822189fe15ec0b340e181c20fb4a4f41e39a3a36ea070c69b01c10716402962511ed03860708a470d1e038408290bf1ff23b040f0844925e216bc5fd82bc833f03040e240e183821a3c0708f411ff2067c91090da833f078c110828b0902174401a8221222e003c0cf94eb1f4a015408940e181c242fc7fc8ec126463d02070c0e124423fe476081e101923d0411081f314dd03867a08ff90442436c145848101c2106c438950a81c33d0401a93e1102248a4110828b090215fc0a78db51d8203240f0846500ba23bca21856302d6545c0ca80cf021a0114b01841901e20d9c40282ab01c2294a153c1f314a50a7e402950709821d620b3c15322a2059a14ec6b31a29071620f92c324f6010c02a926b19f644a406f81c485330bbc8a3428b89fe053c2bf942e851300bca774287801e445a134c03f2b3a0f9421791ff23e107060e082690d1a413a140c8eb29be2b742d092c484d31a6c0e04229870a456c56e42258452078ca1a4211895a126418042058b2a0fea0e0c66b207d04ce10c81c081a7112c3b982352bde34dc1e640658432019204cc0990d2e000434090e2813302643d1800103fd02660698133013104d6b039197061503b63fc88ee8133000434b80d301da02640b68681074a16147a1814d28b62044914908f02d605bc9098fa681331a0411a80011c220262076c69700020812069c5850d2e1e8c000859701da05b41d2813501a60efc11281510e8208448e68c4f089e231c46791a32232224c41b8c5118aa1e0c3708779058e114c23290c104d23b0c06096072a923e9a134c40928be154c1354225a1ba1a2481e4211874a16143d184ff0e82313c8d18c510f060a247a140d3950604d434b80ed02da1a042c2800121ba3d0c27f81510e82034a09ac69701da05b43d185970b0a0004851828b0f06089422782370502084c7ee40ed9b1a1a5c143800105161e8c2cb80ed08be1e0c2c28689207a3c2401b814f026a082404a8f7d101504d678484ff029e000413488d30aaa156c258816b02de3dcc0ab950f15bd03b62c2800121ba410c27f8d8d1e86053c144946f0e6e204491493f504222dfc7d3816b021a055c06a967b01da04d41a68d368517409434490a2850f363414386970d020a2a149cf7d2b710a2e00082350b0a43747a184ff006e053c03d8ec327de4b8440887370f7e48a469b819902d605bcb3d8fa6851300dca7742878d2e3634112c001213a1e8c2cb8f25029e13fc851845f0f0616143d1862900f63a9411293ef25c2202c3df87fd140e57144e3428186fa303213ccd1d1be504960928389253d09be7e487990e5a0aba136c14d122d09a6406945a84cf068410a92f284cb104c8e941378e8204da0ffc30f03fd093601b8e04844b00bc01b8ea4840b1a0485141ff8d021a6482141f98b2657fa0f7c08d0c2907ae233845483cf104c24441a586521d4a04cc099034906ee23484b6836f112c6664181859206020bfc46502fd06b622583c08357128446d41978dfa4e7a0c7c593145d062e10b88e0830f1054186418185a62a6a0a5c2171e2503bea6980ef0abe05a209bc15325c102ce0598aac8203104455240d981b216342c296bc819b1ef4066405f88c601841fc805e81b30a6406c40e98b06574a02fc05f24960b5a069c03725c103363e187c918a5031e0638c850f8a313a063c7bf0f7a1edc62640b395561e94557409b82ea097204bc705194500f6231803c80a70174027c0d315b900f61ff802587320e5433a402380c24e1a003c41708223a4a002c4c30aed00060008d8d000e00140128fe900463ac40f2816d007a377c6ee8001089e149c17b838704da3e64131839e807b00f40038005004a42ec003816d000a00947f4821300463ac40f28001089e0bdc1c381f3009e3e64131814b018d013e0118007000a0094000838703e640c422782f708d605b47f48eb103ca146485e8151074615fc317815515de2bdc1df87db0faa0d0ca48402580023634003816d0046014c73a8001004a013c743821f0c5e4a74731865f03e60b8c227935b04c64a3c04b405380a6000402180251a3a0a7c0cb4053800e05b40118001004a013c32f81f30c5e4a74171844f26b6098c0298fbf1ec608341848097971a025c1d440538002113c9ad862f004a4a7413180070046013c32f81f300a605b47c6885f02c60ea204bc05d08c6025c04d8a310172180417d810921fe069a029c0010c5e009494e800702da013c1718053004a00040b1844f26b618bc94e8263000e05b4011804f0cbe07cc250848707ee0efc5d686992519014e81f8f73082a191a027c261012602ca01ecd8d000100960008d8d271a008c003803d1cea00040d08cbb070e3a1c0b6821f089e4d6c7528663225a100ca7488391d7e446401296071cc500f60008d8d000e00f40278fbf1fea05b4011865f03e60004227935b00a6) (q (ReplayFast.packedGroup 6 0x245c3b6849f027e369a069c59501a50c8e22584650a1a01c415786310b1e130c8d486a1126909e62c794da838b004c0498323065201ac0e2868304f2219c34b90d6838b01ac34181c486671a1c79d432d80d63cda194c06b0d064322191c013249e0c8a114c41904510c8e346938d020f1a0c87940978cae041c04b934a863b160c876430f8002304a186c42500ed0436343805680270434009830d000201ac3469036861b0434009806b06071a0c81c4077828a141403b410d821a004c17f810d00260c06341902c85ff0004278410d8026043420c8805098e0184a8395a708ca017414880c90c02069e0d3811285d71ba4921410d821a0baa17bd1b908010bae20c8805053e0a44064410d8a720bac021844908ca34740498419021a02f447542eb81921064b174027888e18cc973836a8027009c00982ea85df391c7208a2d1ca50bb68ac8e6685d70ba4110c06b04410ba603586831d710aa633e8eb6844300043468eb683a301ac75c40138442028411080270026569c0e84251901a208caa193e083a3074412c82510d1a0174885816b00023b3c73481c327c2000ca3e8827104622bc1754251800210f2009c221004e0aa400986830a42094417441ef8cf6394a009d5a703de4e3433d84591996004a154c22103a3017408993df03a107be74f938d0551004e2908e53019e39a40f7862904320c240098cb285d7234c2eb42e98d1a3b52154ce551daa0aa476842e7a2b239a2171c71d2d3e173c9a540a188320282013c683004d073639881cc84a3106440284c715ba569c232823505ce106456e88f704a20b8a173c17d059a17cc2dc86c3267502f622385cf01790b8e22392f70b72194a086c4190bcd02f69a580aa804f088401380bd02190b6e3938efe81bf04fc0a292111dd502f634680bd08320b6c050cadd00ba112402180c329be02849ef80de817b569c05e82e2821b009c110806b021a3ce4061930503890436013822100d61624049810d038b1a34869410d80d609e405e90cf08d201ac05e90cf27de20540a7841723ce1204367950900e9009e110868d0002009c02e95ab021a0b9c12c81c485cf569c7a741c5882e162422b959b1152228420c81c4821b096401393ef101e20440e1880324520434ad38001200e0b9c7d9410d91ee05ac02e8d1d08d600040bb817502e638cc71790070b12053c0ca8199082e0794543810d0222043c025804501aa446c08984a501e2548420c8435228630045cf41c38af6115c405880d114222ac0e181c4804f11ac000806b004e43341748f37273a030cad58429041208cc7f780471f3a033c3978a8885d301ac000825927de203c4018027219a01947ce8fef05cf105c0f28a8728360522032d3ef102248a44098879029e01ac12c846b000205dc28c80bf003e369486a951300ca033a013c0010a960b9cad58047004d0b9e22b806b0002361c79b42e588ae15eca3c402780d63fbc01390cc82cf08c40b342e3a71a43da16dd38d1ea90b2628c839c834b1b5c0d242c58a0a18a418582131092004c40b429f88ca017426384c30c0108863418220850310cc9e042218502088203bc0770612086c44e4281818601ac14f868d05010a7e061952f0d1a0aec85a4281a1320004a9842218d06088414f8f2c84430af4341822084e705ac0ea422185020884139800120ca08ac035909927de203c4018813107e20540a78589005e148420b81e5150e1c9c9fc869723ce002c086950d217212040d9859309860a8c6a5835c84e70884164825927de2034455806b0d1a425c47b841703ca05acacd814905890886035802f1fca3f6c7e5800104b2054c7f188f704e61d1c2c4822125c23f8428281771ebd0a0615e828105b600047f293ef102620fc10a80011a6a1a5c2d7969f21710b6e9f7880d115601ac16482590d1a425c7f188f702d6105c0f28f8b02925452164c68d21690af615e85fe858b3e4c0bb90ae857b0004301429f80020a1e3468f2a850311646c341cd8e660aba06dc46900aa113c060940f24de3f3c12f92732562073406d41a98a3206a2122c06b206507e6485880b241d037e06f802a83a7212488c96a68397212448a41c19b42376a0cfc435004904763bd83150ee9040622081f924c903be1e28c9280af03840cf8057208201ac81b810517fd0296923903680af0704070819f20822204787806b206e015c0528e8d019223047bc8bff0b2a12744108993048902968208583244240ac53a806b206e165420e810080af03840cf90411e1e01ac81b81c10b06115c82484ff00ae3a3406493ef27f2202c2018d5080af03840cf904100d640dc02b80931102074c81584a52b6e04748ef81cb014a03ba0e9d04100d60a1c81b419f83a60384440819f040a08f4a0c419f8d1a038481e81d3053e07040cf82bd08320a0215ece87057a3dcc818845b058a15d40b08a2d02b90b1681882090d4a3efa15ec291094a055494989271bca15d41b484eb03e6197c55b429f8d1a03841f69024850f29d42d341d38d1a074a0e5c41d100a131c56e8d1d25b212941de95b7086a477c0e5826922060a7c3c981f102fa0ed425988f683a70af4070888103823c2414381d307da409474391e506a6100c7b9850b02de050432f91fc83a707040708881057a0a1c1f69025207a3c2474393ef1022453c61784810192) (ReplayFast.packedGroup 6 0x3ea088c44b0002104c13294cf041222ac510880d0ee6516c59a814d05c23e22087c00101e6116422b92a52011041e0008da30bd234740008bf30b5e079c3418f5081f7116422b90fa81e71d9c20980f30af2533c437826481f3163c0d686bf24064d2a06fcd1d0645027e0098049013e104c34680df01f2115c46081e72b36160c45588a9114200cc44483d70db614841e280fb242605ac5628d551ab216c415281970aae141c9d040fb8b8a3d9a07cc013254a401a06fcf4f19c6079a058c30904365a9a04fc06b0026027c3468f37254a3fba04fc04908d2004c0498d1d00ba027c0b2868d01be03e405892a5201903e632d858f04f224ac10287f50355037e04f816500ba34742348efd03421a0c7aa8259283a57ec2f781870d2e075c104957705560eccb4440b184b25074afd85ef03ae0aac9c38ac8813f017468e8b2708d21a340678b4301620864a59881310162124341809f22323ed4a519261026502c60d78efc813f0964a0e95fb0bd617bc0eb827909860ce2041c7f520f501e60f282130325012602480130066104c1e2806b0d1a01e400089072a7656ac6f48ded02d6431c0238083219a115c2bd84ff1f1622ac45488ad111207dc40c88a110060f5c3158557296a1214241889f01f2230c25c4083920e01aca9d80010186104c1e981771f3a049c06783170a4501e634680490186004c209809300f2027c05882bb00d6020c86940b180f20226061846500ba3474020808900c9020e035808321990286020806480f301ac0618413013e01e40ed95a90576033c86995cd01f63e7203cc0c3013e049c06188ef02d6510c123805d2cee11a415d8c79019e1a0c8068fb504261cbc2c48b0500f1027e06182bb020d01de312807681130a5c232805d0082055406a8e0905ea4f7c029406580ba11944778601021214d417d404b808256b2024c0130066104c04980a10cb60004087868d04b2037c032809f11ee05ac2c4814f27de4fe49b08813101e20440e18423084a212440192291c6638bc9709263032a0664005804b009204440449521040d027e03580b12199019604980a10026104c000810f01be0964035868d025a053c032809f0d2e3e7486a8273029104b604980130142043c06f8413000211ac12c868d0066347447b95fb02d605dc2f78a2527c24f1c9b0880b1022203416c91192452453c455858927f2066415c8423073602243df812d1f6e53a40d1818e81bf000434681b501be115c87641b58d1a000403590c704b223dcb20846b02f257ec2f793c709861a5c87a8593259e0ee40d1c70f0649043e00980a101260964000803308260f1403581a303f606d447b816b0d1a33f46808f4f08ae56347c585c10b6222ac45488ad1112228440183d705ca0a94241889f118612e4024810f296906d6035800108263cd422b84ff1f1622aca8e8f36834701ac2358259000200cc20981fb0d1a340c79b94a911ee57ec2c481770bde3ba40eb8505028a232c24084c3023e090c16a40a589fe0722050c013082602940d181b9036a0914050814f28b64d8440688ab1f161714804424580d6104c0a793610b8a3fc2050c413048a544c0504245882600cc9f0880f10222034445914f11560f642d78245046a355a122c41300664f84407888b07b2200c4059119158a498c7eb837b1ed108a618482192d4d02862f1956b014106e620981a30372053c90093608373068c0dac41308b24fe20d1c6830346171480141a388264d840f3813f028243bc9088fae81bf104c18e81b523a50296009803305421a0c0528f510a023bfa052c4130b1201ac79c8465006657ec06f85dd098606ec7758505119612142418d070066104c77f95dd0b8a07940d0888f110e224431f81a3107e44644048009009601240dc82db25ca0b7c6d740a180ba05dc61481a911ee4c9432840799152533a009c0a100f23a0c052804300263a2403592471d0902960508079061e028403c806b1d0a3a0c00982291d1101e6050807905fe01e4050830080f302841948079014a02840098245020a0ca203cc329014201e41544229845254f2052c00100d6010c34680a480f301ac03c83028553004c05081c58d06412a050c0a1038a0af2110c2a91d71071605081c5044202840e282e8850f01ac75942579092446409941ef8d1a5aca0e2c0a10026493c0e241e383de39520e2c1c500021a3476441c5838a4e3476441c58cf63b2a050c013038a078c050868d000201ac37c90c683c7071400980a103c6030c48e90ab002a424a0f1c0c303c624749d1838d218d078e061891d00d619f486440a1838a030c00980a1123a13e20e2c1c500020a1c03583290126004c12b802f0002078c34690af082e115c2c1887b23a1078e12c88f700ba01ac0f18001098652a46d594a1278e1a34854827906731e5419bc58f2a124e1c2364329838a0a1c03580010026024c194868d218e11dc86688c1065a3e72194c00100ba347420c950700c20ca404d8045094a4e1c06a83e501e21bc42e94329ab4e0004346924f1f5a23048764287838a00040098329050d0cb625584450bb10ca600083290d1a0cb219ad11922ae4812194d24f03f7000426b41c58026024c0e283ad00d607ec194868321310ca603581e308ca1a0c20b868d216a112c19190b11182566c7ca88ab0a26034440682af2696))) (q (ReplayFast.packedGroup 6 0x3b22029c68726c223f476640078112001c9b48052800f01ac0238013019e00040038e4b26d63ada003c0cf0002014c024804700260f4c072800681d31e4413c40e58002017412c84cf087a00040a6945b01bf20344558411243a185a067c04705d2011c0728e9f019e022406f805281cb004c023808900a6037c0f18037029a516c407888b0d0652ac76a40df889657da067c67b019d014e02480890df201ac024804700260f1406f800101d2014c7308e4b1d6a3a5465c94ff1d6d014e00083d300a6001e00380e480a700041e280531c8216ec7288e530a16209c31284570859014e12c88f702d60004208805281d3000403580e9020f392c75b8deb243903a612c800100ba23dc0b5817101ca10f4029c05328b64874409880b04ae39a2072c3f51c8d037e023801301be039472e8e471d3e197454640e58d0639547358ed100a604b206fc06b0112011c009809301be17a411040df81be027e0f181110c31022602480470126027c07280e900d6022475940e981ca027c024804700260f1403580e900023a5ca9d89071d6e05dc3128cb9270a3ad2074c0e5013e0124023809300d6006c110808981860174b3b808881cb011c00980e51c9e00dc9d4945b101e222c074800129563b22074c6831d95039604f8049008e004c074806b04b203947238e9528de01740e184cf15190396000843d02a2162412c83d300021144a37881310222034472914f1156041c20880e4820f00040358177056a23dc3108eb704321d1c15c864481d3027c0248047002603a408381cf1c0243e47284107808e004ca37880d1156104406b40e980d611a428c8177035223cc2bb80e90986392a074c46902ee14642bb80e909860742074c03701fa1164343943301d2164cb3440e988d205dc28c8004813f012402380e9013e01ac75980c32a760aec765867d1d91027e07480470092004c035809f01863a5c15d81072a76162475b80771cc1041e0838e6b0cfa39a2083c589020e01dc76a41078a0a162403584590cfa3adc17383090c5223bc41788c7026205ac321819881d3011c04f80490026041c0748e991cca393c763812d81ce516a074c09f025a0964000809f082203a2096c12d078a39747338e41049a39aa096c3c5025a391c72881cf1c0211d2096d46f101644640968e9f2c0e3b42096c4590cba0bb45464107808e004c0838001025a393c7648111050d04b60098047020e000404f8411025a390490e8e68825b16240968e4705de0c34729412d806e516c90e94331026202c0678849223208a2088ca6b2439041e234809f00d6041c74c8e651c9e3acc765803728b60174184831f025e202c00782472cbd041e20881071c8239ac01b810f88b250ca083c5890206395474f803728b60c2410c94331026074c4054103878a11649a6847081d310f4072c06b243a516c7648ecf03863ada06bc5891f16588c238409f86aa3a640a18e648097012c73e4053828e2422025c6871cfd01260238c13008e00042a840478092004c1f680470026012402583d301f5011e07280490002012c04f80470896004c2098093123a3634147815d00a601ac81a80d71ee1014e0b18767089600cc2098d1d08ca03a498785af07b2222c45694cf0af2150c10885a100a5039602480010096027c03580470026104c0728f07206a566c2c188ab04ca2034104945b144205343b9815c81cb0124000804b008e004c0498d1d08ca01740648563020e1d9c2ca81031892124424f80e4820716543b3944300ba11942258001186e040a083c4650002027c44086871e220f240884103859e180207dc0991101039616e86bd1445012e023804b07aa18cc31880490a1a112c000806b012603946b8858f01f246a494d40e982c60f3ca0c404b800201ac0238049009640e40008d8901260c8a025c0470092004c041806b0826012a041c0010a1a112c13c892b2d92128404140e5808e000404980de80973c1c30686871101011e024801307da012409680130092039408780e9082600cc000809f299e22ac44483d7090222b440188a9089e01ac0208d8d02ba041c493815501aa4a4c02595491c12011c944917505ea1acc9ef8103080203ea083c001013e533c45588a902a205240838f768293208c000809f078a16d43148309068a4142087c0e50092004c6c6815d00020524087842508b201e47e34149ab5200043418f7a821f36340ae8001035e3f1c6c6815d0b122134a6741079efa3dea072c0490026104c08380e51e163c341f6959b000222a47be8f1081cb0124083801301ca043a096c0010389039620983d3025a000407293f8825b104c04f93f8820f01240648013020e53cc024800100d63c1c23091b92bf5041e083810f838a00041f64107820e104c1e9814f26c62ffa083c001020e164c0ff8880820f01ac209814f27f24d8422c9039098623bc6a5816b1ef6183c0a440e588ae039207dd0391efa40d204fc45908ae4142024c0490df2027a07cc50d07aa11a407c40f38ece21142ca86551a6e359429f85a30c0d027e02480130066104c049809f0002112c2f4806b01f60c6c07984e9299e22ac406888907ae0f6424085af020e516c59a814d195e4d9c7c0410780d600041998f3881e7000418d806b01e63cd467681e70b5e2fca07dc5e900020f4c2328107021e1a0c1e481110132) (q (ReplayFast.packedGroup 6 0x96417280b705f60dac080c3b71576448c385810085f7043c0d1850503160b640a78001057209640b681690e8e01dc17d85790b5e0da46fe8aba8317569c00082b908d21124205810701864e7412c8429030208cc07081a325e2460c0b685bf22220d740c5440b80020dca202c685051e01ec08743f587ea0aba1ffc88706cd0ff625282cb1bc90fee33d81de836f144c0af8689036e0b3a1fcc68505bd06b635f81ac82730e4c09c43f5926a0fd42b6430f83c20c3a1fac5170e560aba1f9cd8d02d90fc606a815728c61232071c4a501c50016230800487df10ec22082b6828f08ac0a38c98835b06b49a543e38a26123a1eec1e5013d0f5e2498cf287ab0c440f343d385ce005415543cf85ce073c15a85050612497418543cd85b619ec16f43c980f60ae433d81e287830b7c00a815c877b01ec0f1801503050eee0f38015031d0ed610c821301ad0ecea7580112c550eb64778182847308e430e43aba61605c21d4d30b03890e9e34782e6873f080c9bb81d0873b0b5406b815d0a0a0f1c22e8c92873301140208082872b002c8e5438f8d1e0aaa1c6c0010d1e0b6a1c5c68b03690e260008220870f06e406f85c903150dfe29d80d686fb569413c437b83a205b43a382f5250a28b21bcd49f05410dde201913e86eb041c1b9c68f057102c60588a2c85f7068c17d8625043620ac473864483170c240c5436b8d1604321b4c16d02a204342c5873d0a9d0ce62de833886cf455416d43658d160b3a129c79108ce19d451a825307721c3c891434787461d1c1a3436382da1dec1df835d24190ce6312833880e70d0c31e807284c7361413182ae86c31a4c02b435d8e7e1d1c132435b8b7a16fc08141dd8342085c0ee434f8a260aba1a6c80d052a0252193c327055d0d2e28982af282e03721a0d3d30a8d0cfe17381e7013e05b40a581c8867b052c0d1433984361cfc471433788ce1c6a199c5bf042e34d2194c07703a10b266c682c8864b05140a782d48623376c07c427d88d60c4206dd3e701b5049613e81248267051c09942c19b1a4da20c0c2c103010c8e28d94ec8157111c055431f8b9e12bc36742e3888e0b8a18ec23101290c3e1d1821f04e10c361c981a886070b4c2f99486800f001c3254301800e197a17fc007092d0bee003928e85eb001c42f42ef800e363a14ac00705290bb6003929085d3001c94642e7800e439a172c00719790b860038dfe82db001c0b642df800e3d0a16dc0071e810b660038e4c85ab001c77242cf800e3d1215ec0071c310aee0038e108573001c76042b5800e3fe2155c007217d0aa600390e0854f001c87442a5800e4102150c00720490a5e0039042851f001c81e4287800e35da13cc0071e7909ce00390da84cb001c86f4257800e4362126c0071e7d091600390e48487001c75f4229800e3a92110c007214108460039090840f001c84e4203800e427a0fdc007214907de0038dc283df001c85141e7800e438a0f1c0071d85077e00390dc83af001c87541d3800e40fa0e8c0071f19073e0038fa48393001c7d341c5800e3d8a0e1c0071f4506e60038fa0836b001c7d441a3800e398a0cbc0071f3106560038f728327001c860418f800e42f20c1c0071d6105c60038fe882bb001c7984149800e42ea098c007206104b60038dde8223001c861410f800e3af2086c0071d89041e0038e868207001c7ee40f9800e3fda079c0071f7d03960038ffc81c3001c73a40df800e3fd206bc0071ded027e0038ffa8107001c792406b800e3c22024ccf5000f1a0c024800700f6035c0359405006e1a6c208808300023f1c2a4905080d71a0c0418001000e01ec035809e81af001c03d80d680931a0c024869b000e01ec208808300023c4401d844f01823f3c06d8fc7204241440ae8647091501263418083000201240038f2d00d641a484c40d78d06020c00080490d3640b2041c007152e1a6c34680490756001a024c0d701060124000869700ad035e00394050d1a020c024800100d65782024c06b000e012403d8683013f1a6c81c4049a71a020c024868d013e022482a409f80920434041c07b000d012e3d180568093501400340478f222aec338844107e64b3a009c26111a208fc0f482a6800f001c34d8012800f001c0418202800f012400381db00d6011c0258083020d022613080e08107000402382e90106363434d800681071a6c02540538d4203e2023c69b008d012e0038049008e004c049804b00a6020c21e8083082200dc90e8ecf08ae160c8e882150305020e04180011caa112c11a868701e6395a041c773046a10440008a211156566c76884590d0e11c40ef8ed280a7012c0038049008e004c029843d0026011c02480070096014c04184110111020e009804b008e037ca37405380a6393c2088e51000239541e2808280a7104401b800100a651bc8e780d68107588406b40539d961a1c7638ecd11fa213a025c0470026024c0258053098636ac13c879512560e64380805d278e528419b40538106027a025c0070092011c009809308220f4c025845100a654242618dab1a3a0174a548259221600749c394a10d92129c12181ee80a702240f18037243a043c76a404baa2600040258e4f1cca3b2c0a08052809700040258e551c821624081404b80025aec9b085af2d3e171402540cf82ee23ba044ce4f243a) (ReplayFast.packedGroup 6 0xec00b810327fa18ec05d8469011100ee046802d045232644078813109220fc4058261019200bc312803b288608441e3804d007e0e443f781ef019628c448d8055023e03c408182a323d101560fb8b79278e21dc1018df103a100fe0d08102807700b41148c99102621241239535020500b601f807b005a000454b8378806f0264122402d807600fc03d8055005a0a840358297078a2a5c01b86290116074c06e85e1032a0504b15880b012a085407940dd80f600b4045829700aa01ec01f82a1152e00ec03583c50c52074c01b816d029a086404a880b08be1ff427e848f01f5022e02a803f00f600b41508a9708960a1c04984690a1a1a840d682ae80a704bc3338132805b015401f868503de2a5c225802d00a622ec0b6405380aa00fc34281ef152e022c10794b3101644644098849006e014c06e81c8805b1a1401f81ef152e00b404c81d6805b00fc03d811900aa0f8c01f807b005a046654b8695044100b602a808b007e1a84243813f005a0456081930b03dd00b608a802d013d0456a2d88131092202c01b862907520ecc18840ad8d0a0722045c03b01ae00ec10581a1007e02b202ac03b007e018c19e808b0342012c1058055015b020c0e082de80ab022c01f803b00c60cf402581a1029e4c2c40d81ee8097015403d82a100d60a5c0a78037042a18a404a8813101621247be8c9d03a6091c2349405017e04c40b587710095022e03d80f301031a1404f4053826604bcb03816b048e0d640f3403b80f6018c040808b152e08e40b680ad01e6027c01d833d01b641a418d827b04fe071201dc081015a027c0458a9700f603cc11c816d00760304a008053038a4ddc07c40adaab201ec04080ad052e022c54b823902da018c19e80db20d20c6c162827f032902b60458a970c3a082404080ad034241a49fd8192815b022c54b861d041258a2029c05500760b44029408b807e02040f7807b0d0a0a82040c0c1007e01ec000931b152e05ac11082a10206082c045816d047a0e8c7ea8bf9089a04fc0408206811700fc0008a9703ee11aca0880c11462015401d82d102c20452040c37b27d60d8203fc57f049901f634283a6809701ec0e98177032900fe01f807f00964b0c8ef841f0b5e0f84515842f086a020403e8674810301ec46883cd011600d4048881301020a5c33d82a481170ad433d809e81032124a4a8ddb05cd01f602a807b015a096c895404b80fe1c04548803f23be107c1f08a2b085e0e84040807d053a012c2b29296809700fc20f8a2b0232488402584f309f609a42644081883e58ca025c07b0096165a03fc03f00aa020496191df083e16bc1f08a2b085e10cc05f808b0242071c3b281250ade136c03f4125810200fc20f83e10116015421780bf2586477c2d78a2b0242071c3b28125059a164c778879a824b10cc21791c914a1048603d842f00aa02fc468823f086612ec12f839714a215dc269859309aa1d940ec812502422fbc566818516ed0496072932b059d0486468823f17d5022e02a803f00f64884040841f07c210bc05f80b9258628ac468823f02420b3402b87a3024a1e7c045412180aa00fc03d92210102107c1f0842f017e4b0c51588d1047e12ec12f8397011701ec02b87a30b2e036460687b317d102068ef841f00aa00fc0408a9101160154885825b04ba000409086ad0d72174a040c0552216096c23580b9000201ec03e8081263207c402b87a303fd07c627b803f07c210d41f2846b00aa13ec3c385610685046616982c300f6015408c81f10ec907fe0ff800106a31a6434582a4827718940d0813a85030a04aa4433d880a077a19dc0370072035a165c5e1067601ac10a82cb1092204c24e94b305410b2e19d806b042a0684a5795e880074f840018035038a4ebc07c42b3839200540cb418b80020a5c07991ed0261060e33d8192821f19ec0f34075830601d408780e1057208a41f68039031605b40ed82d9243a0ae410b82d9029e23e404a418b845200e42de874706a2186c1d741838316090c000810f00ea08a40c183bd098653a40dd84030346051454182d929aa03820c1c00103c618a42348107056656a46c6804103460d540b685050612524c106882b03da032c0c184c300ba10042ea802a8567041c16c80c9041e2df4409880b102a212488c9451225e0c1400784c503461414a7e81ed02d60eb2075c01f002e03aa0c5c075021e00040f1845f09fe08a41e28629085a209c0c582d9089e36340b69607034655240618107192603820c5c4ff0002078c22f8229078a18a4453884b1efa202c0c584a9020d062e1148037078a00040f18e0502da3df4443823503160434b4f85af125a100c5208add22b6440cb36418b8a960262077c45f09fe03ba03ac075021e062c15982b900024e341de42b38486062c16582d9029e011427f82e5016e18ec1e48259056605b419e8183083203d488d84c711ee0184219843507e21a2c0be879302190cf61e3845b03f200d407042cba7460b2c1fe82b901c20cf40b6418b820e062c000836986c20ae20c5c1e30d0a041a03ac2e5016e11a40c581e32b4e0ef4252950906d20ae403a86ce86d319fc08342fb94620964888952f0a522aea0c5c18b00020dd20c5c18b05b2000415c810f04b208740a782fb1b4a357408683052aae204c43c91132a2605b217dc0010572)))) (q (q (ReplayFast.packedGroup 6 0x22c01d802d0902501404380092b6646f401684812b66501420383aa812f00ec01684a5007601ec045804b01e502561278c2e810f021c01d408b807600b40008077952e013e2528008807700ec003816d00ea0ae4102836a807700ec03b8001077a0174232800702da08d403a844b0ee60b9405b8491093e0b7404b85a1009d01de172800702da01d405b807700ea112c003816d0ee641c40d180e100020ef4232823503c61e8c0ed816511fe0b64121826f042a050433b407781a60432003c00700ee0382044cd1d025901c603883ca80ef001c03d80f3005a129403b4087894a00b203bc009152e0004040406f948e002201cc035241d001e00384a1005a02dc172803905b201bc03b80010896078c1de8465271a0d2c0048381034501de00384a1005a00e416c814d006a0ae418e8813109220fc472822b0b7e04ea037c007094200b40838373094200b401dc10700021a140f14039800e12840168163123a54fc06181070072000424381e30d12043201cc4a1005a0da4083400780ea00b401c833d00022a5c2528006807301d403d8321007600e4046823a807300b42528009152e000401c8151090201bc16f906901b646f49ff81e680df00b42528009152e000403d807700d641a4060806f01b60c6c0aa82c5032901de01d8209005a12940048a970002021c03b906901b606849fd818e810f00b425280ef001100ee01684a500122a5c30e803b00ef01ec0358a9700020fe201dc07b005a12940048a970c3a00ec0a884810b8a0f6a037ce2b010e00242278a9680ab05340a882788077085410f806a80532fd4a2d40098206001e0148007001236341bc400980520a840d080070012020c01d81d10282045411283888077082c240951304060a2c1038f85060a072c01d4029800e01ec11480310052074402a88491026076ca918082805301ec1148031000e002424081f716f2076c04182150942081c1458029040616040fd84a7092a042c03781ef24ca094a037c009094e11a4003867b002a0884108969f28a61684afd403b834200ea02ac1a1000e002424081db2a26020c10182150516081c7c28305007751841a480ba800f05b401d820702a2001c150805501060e6406185cb00de088410981a102d60224a308847104e453c92a94fb03a201dc1014089860a0a0417a405582da00ec1038151000e0a8403d82290012120411594f90516204c40588110406212488c914f023607ec02a83891b4a02c40e84055800e0a840b681ef002a0c2c2c9821103a2130c6a5403b800e0a8403d822902da00ec041822b29f2204c424816d03420154a30835f017501561828f8505e900ee00386f90541001e00480070942081a003c16d043e00ec02a81d102a20bd417981a10406001c110834724725182003c00101b6001c0454055807605540b6949f0002113c0f78fcf045200fe6ed824922ae214c187403b82da087c0048481010600d40a680951026204443c914f0942081c9718203007e0744a388305068e00ea01fc207043e053401a80951022453c00484810a0a14bc3a3803b87120452004c03b007e002404482a0801300ec01f8055054200240418389044207bc6c6839f02d9015600483990106055494980d51c120154110844f1b1a564c1f7914701ee193a02ac68f054100fe00483990076080c04181f716f200fc0ed806f0b9624740b68221040e18949e8857f04220ca4232805d02aa03540b98e09246900ee004808300aa0e64ad4803b054200fc0ed806f02da172c17a83170442086c536406f920e23bc037407782ee033c483806f842200540f74055841211a400480832b52074401d82a1046e08cc01f822102da0bd448e810305da081c39781a10a0a1d1c194887328c24a0c423818924b500ee00480832b5201540b0803a807f030c0048082807701540e8803b0012020c003c03f04c205b400383a303a200041c48163040e0d8c03b837b145a1e442bc816b2bce01ba02ac1d100760024041802d00aa022e0b683a303a20984234822901161a54110844f0206098c17a81e116521d0c576408b8002527a02ac05501f607ec045949e81f71a4c34480bb871207ba045c20704c200b411487690206164c0f081f3156d015600493c3010500ee0048083027e05140a1820702da3634226850d044215042c8869303f50026016808d00120a8402a8203019200ec09f8141116a074202ac0090542152c02a80898c760d8202ac22100120a8401d814101760742004c02d045200bc02a808b03a2040c0048203028218a410a80950766202a004c0550c52022c0e8814100aa040c00a8211005a08a40178089042a091c04a88f71026202c407816b10924464401812905ea03ec004837729d103ee0bc817b02d6015433d822101160744a3e9083040d037600884270255022e016822900aa19ec11080bb02060054108805d08ca022c1018123005e18a410a81a1012a202c40891572bd248a48a78201048e02fc0b580dd0bc2144c0b6848f04d607ea06ec2030442081c2bf828b277e02640d281988177053c0a682070bc205b2045c05502ee005410888f7048e18a4044813f242102260168229005e099c081405583de0e24016822900aa482c409883f0666040a02ac21d071100ee107803b071200fe34281ee8077023401682291932204c42482610192) (q (ReplayFast.packedGroup 6 0x11a40bb858f0272487a002c4692bf6001407f88f6801b006c1308093001a099417081df01be02b407d8465046a02fc0048215017a569c223825701b209bc694400daa26006c00682450d02079a006c00d021a038c9c68008821b0334081c68b0d020b9a006c08d001903de00d810303ad033600d80f703ad031e06680c6821702ac0bb816d03520e9410c87412bf9041e017815308fe04dc1534103802a044207dc3fb04e503de33d82a681df11ac3c586370ce903ae0c183d2814b043c154401b803602943b587570bbd03861e9867b11ba064a052c55d0035021600480a50021018601482b480370384008801b00120f14030808501d609e416d824d00020b7c3538887158a035a075c01b0012018400880e3014b09cc05282b481c70f140088001017e4fbc405880f11162b1407c86a7013d02fe00892a501bd025696f800880c3006c042802c8073290490e402d8022002496f837e8037021400d8da5012a01840168011081e05740a48171029e079401c4061817e006c02e950700c2069a06dc33301f1025605f801b1b4a0004042801105b609cc154802f012a120415a81e5265616bc93c40bf8036369400080850022100c20c802d016f0ad40f2808a805b00b410e80b6805b00440ae80d7009a079401640b7802202dc905880b1126079407c80df02e25694026845b048102de008821d2416203c4018b3902e216fc05b408b85b609cc155827527dd00b6016815d03ba035a016d1f7257e596a00dc08500361aa41e68011005e02b41e993e10cf6203c0c9880300430f74898401b81e2038404282610126004422380bf017a02b4010843b0e3a05b407180db0eaa306432782090b5e00b400d93ee8043098404980f1017a111c010808b01b6038e249832309a24e2a06dc2610126038a05ec44708ca106407a84c1099602f41ef40bf81e2111c070808504c2024c05f8465083203d456e84c70982009c05e865326760f7c076851d094605d42f680da817f0eec056800d8022003416f8193052a0dc404f400d802200540ae8171005e4fbc31481e51016203c995937d1006003493140ad83be00540a4408b8eaa147431980ac80430084396934080434be42238261012650c43d082cd04aa17dc05f801f002e008409e844127c6022a070c46902ee164c47a40b9835e0ad2042c0c304c2024c07880eb017203841dc80ef05ae049c08f81552a920354493870f0866502c8ee8085278103ae07880c304c2024ca2c8a3104b2241c68f8877051a0bf4178815501d503c6044801504460aea077c07b04aa0ec46c840e1818603840c040b9818602e4070c42f2a91036e16b83b90e1e4bea067c151081e08c413b860f16a102e602c81730171030617c80f0806b00d49d940bb9132470205bc22f005e50dc88b8395101d00e610e80350b7e445401c40b582ee03f447981a881630b1c8a040ad839a1cd204ec09d00eb50142618469000e02ac03a80c9009502ae09f9211064901d6a74846900ba130c2008521000e501403a95a70012177420180ab05be035c0f28ac50342171444781870d021fcc1da82cf0c3e05b42c98769076e5962055d4e90986100cad380090a42501403a93ef26c200a440885af229e027c0dd81c507d605b411a969f01ca162caf98d78813b0044003815d27de203c445809d00122b140b8409d8022001c0ae8447013a05c2052c14f0051025eb5381f4812306c40b8408b87ce16b4251408781e6035c0d8809e8103176c175877c80df10d403740799a3a17348ad83030be61aec47b82cd015605f203bc17b1a4501be3c8827c80cf116c0fc40518112005415d403f8a4201ec03a81d7048a0294088401b9026205441f8d35003500b60ae82df01ae0ed4125401b81f205c404f84ff03d9001e1f980070036013c004800b00022a0c14b8195005a03ca00dc00b000202b41f9800700c60e8c106826102860c24027800900160fcc190844f03e60c0400d80b504c6462c23281bf1bd62eda00dcb8d23162e3a005c00b089e11a4164400b80360b0400083f3089e552406080750016077c06f803f051d002e22795490582030403a80510412006c02780090016406c079400b8002013c004844f2a920b04060807500a20824005901b013d002e0278009078a055422783f30642552494482b709fa0e8c0a882c1018201d4028820901aa010403b80f9049218a42bf845f1efa4a0403787ff105e221c0058271033a019c2cc4077889e0fccaa482c1018200fc03a406f90aa215c91292290a560e0c0ce404f889e446c1f980072746062c2278a4725e216bc9d1830100020fcc106808100621a1483a81928097017417b403b84e60d741c3402d8c5201e2008c00702da00ec0088239152e01ba008c00702da0044a89803b005a01dc0278011011600ec0168481000e05b404380090676012c107809110262044424914f07aa30bcae5833c809701ec14b80f30596012c19e404f807600b4126804f01160b7c22f80d7007601ec0358011000e05b41e28a97036e063419e4011811600ec016801109420cf2008c08b007601ec04b82df00d6004412694050739004604b82d5064a022c16f803b005a1204971927f118e00443534097864a00ec0168481012e02c417f8003016e14aa001c8c7119e446440a8002816f022c2bf81e7261603e2058c097064a) (ReplayFast.packedGroup 6 0x1ec154801d0776007e12c89072b5628c4006805905ae38dc6c8401d81860014477846500ba180408488050806510c12380f900ca49f40218008802f030c00b801b824e05b200bc0170186001400e801b013e071410d8015028605c4477944302d6091c5828a2d123a037a00dc01b004608b400881a10612007a011c0050565006e11680c3000a0044a2182470cf607240a194a300350076061800507a6073c477814302d60f3c48e8272802f030c234818104b200740b682fb000a01ec0088b250412005c15382e901ca068400fc2850665005e06184690302096400e816d05f654ec002807b0022005c00483c30842290448e803b0ef602e43a3835b18d1005e0618469030203c4130809300ee0ac416b8259003a56ac00b801f05f654ec483844903d611a419b808125e2460c14e86732b46499437182ad095e0304063401d818601ec1198b24803720e419940198032057400d824d000a0b54008800b05b6189400e80831be20ffa00ec00505aa002c16d801900360f0412684a508d605bc0ae8023088a243401682cf00e60074220863502ca0d02016c20502da052c06b402380160b6c312824d00220df441c833301ad0076177816d074a1cfc10d9283066a21ca00dc2610126012400c83c1004600b4167800b05b6001416a8011007e00741e88635235241ec39b804702da47e41d2821b121a4a0c041801b10e9011e2c7850d02ca150201fc00b05b618941308093009200641e08023005a0b3c2c7801102ba001416a8435088a489c04185dd081200fc0d58737008e085c06b4047802200cc005961705b500fe002801105de05b41d2873f0612086c94188732232455c4498096805b163c17d806f097d008e00c83c104b2002c16d800505aa0124130809304f2051401182cf05f6075407787910202164c0b5831902da05a410d82830535008e005806c8037222c1b3401980160b6c00282d500220f3412c80192b4e53a40418367111a453c00d8279028a141495482cf0b26011a00dc00b079a006416d80e906c90066002800b079a096447b800d08ca098404980190832446c0cf805e8033002c01682da801b0b0c15f400b84c2001c024800105be024c1e0801508ca002c1678019001a112c1e880710d410036000800c80330984003801b04f201fc126800b059e00041e0800505aa012416f8093002200640b6969f0b5e035c018802301ea130417140238c5209e422f8083078a3df4af68887096201a41ec4019800e000416f824d000a006416a401b84c2001c126800b059e001416a804900020b7c04980d302da006609a80d68017000400383c100161e8c00080070782119416f80150986027413c844b0a1a163c1fa400d813a09e2005d38d0131001600d800b00460064167800d00020f0400280190016003400d82cf004605dc04c400d8022002c0118019010600cc20a801b059e00340b6833905b50066011800d02da006c008802f00320004004814d011e2044914803f02d605dc96f82a704d60aa201fc00d02da006400080230012053403d825911ee290490e93610b8a0ad2002c00501310066130809300a2006401f80f7019a119403a403f803200fc028817702d60044017800d02da0984049805508ca01d4052814d232209aa03ac44b06950156011803f001205dc04c80e080330064011803f00120f140bb8011005e00340b6801b04ca075c7028244807f008c00d9213001200fc13281d701ee033403a8293048900fe9098019801a002c008803f0376130c05693ef0032204a01fc0230132040a011c00d0be2008c223911b04c2024c00d800d0016008c0008051010a01540b68011015a00fc1e083bb0e8213fc1444085888e11a40bb851907ae06a41578393016a0cac01340558af2036407e81770619008e006800b0036008c2bc80b501b1008e005800d02da006c00880230cf6015413281d7059e059c067825909fe044481d824480ab1a2c011c00d02da002c02a801b00220b6c1538273005e041c04784ff10260aa400cc8790215002e0618e0d0186002c006816d0036002404280190ef6008a00cc00b0186003400c843708ca040c07b4085801600340b680b90021008e1ae83c306b62b0a006c023001a030cad5815b046654b2006c00d00360b3c011800100db1a2c16d402383b6003400d9346800b03b447b846500361464afd800522b61942006c00d000201ec008802300da0cb40048a41243a02f2036c00d04b2000400d82610126544c2cb80d900da005c02d8059010a02a4a89831502ea1e740ab80d528c621dc35686ff057a04740fe408582ae0354b3d9591293a0c4ca3182d680db0c54a898023001a0964000801b00f6026c3ce806d0012290490e808480db044c2d486708047055c036800d00ba026c68e800104c2024c06a80af0832008c8f740af811a00b4042406d801a096402e84cf11ee0004235801b04c2024c0af84a11f0a493c8c083c300da05fc0de867880db0c5425080d11a3a17ac2f7875f0d9201b443b400d801a02bc059851301f6038c00440fb88ca0e1431c944a81c7004405fd2df017b4a9415a40b3815e00340708353001102be05f8051001a057c05e801b297a144c130809300f6112c5f887730bc20dbc2e3849d09ba137c24f8009100a4d2c6f580f7069e02bc05940bf801a144cb3d40bd8036))) (q (ReplayFast.packedGroup 6 0x1194003801100c6009400280890002112c1a58017853e000a003c007004e0024082800500270e3c00a4005803e004c0058007004e0024016816d002e00740a88005022e006a002c007004600740b68027000a002200bc01f0026002c003802d002e5062002c21b000900b600f80130016001c01380090892008c020801102c2029c00682090d49004e0168033009e01f40088063006600b422492f10b5e013c02682910806004c298802f04121a3c01e82b4802705b41068033005a112423584a51bca098c0b683a30022018c978804f0026003c0179167002e2e345cd8b8f065e0a645c5402d803e0fe400f838c8027004400f802d00c6009401f82df0002004a016c0332a7e00b40278037056900b6a0c820900664794201890d0b5e0044026803103c200b2019c009004e001c0138001002200cc00f964505bd007e00883e9003e00ec004802726420004048809e8077004400f803b00c6023401280128077007c046803b0021007e008800d008650dc011800123da007a021c00d018a004201fc685001500ee0268001271e00ec2019332807b00c4016cd9f223e34b200cc02d00322962001c003009500ee00180868073000c1a8403780060d8201ac00300ad00be0018300805b000c1fb402b800658ba013c00307d9009600180c88047000c152402180060a8200fc003052d0076001828e8037000c0ca401980060efa00bc003047900560018130801f000c0f9400d800603ca005c00300d50016282801a8007000c0028015039200040e7800b038a50dc409883f0031000e00a801100160984049802f011a050400680010576000c0f3801f2b4e064c04f9365069a2002001c003002e05b2001c16f0a960034000800b028200540088261012600bc0468005046a027c00e81df27de0944001857f277e53ac409880b052a20c439b800f107e44640cc834507360c141b682a307ba06ca00ec0010576002c00883070045005e005801101ce09b2006c017056a007412c800b028200441308093000a008447b80290442446c00684350079008e01480088043004400b82ab0016050401a4017803a002c0a08011005e023c4059119002e05bc28594eb01ba032c0108011001600bc96f80090046019c0b84023808a008a010c00b02820044017808f002e53ac0078813107e08bc010402380ba10641ab8adc80430044005802f2291005e008800b028200bc0478813107e005c06d401d8016005400882e7012a0044005801d01d60504017808f101e200c0058011002a00bc010401d8022002c017801505ce119402e95a70832043ca7580cb008a54ac0154015800a196c33d8015003a009401181ce804b106456e800501ea1304ad3846500a209840498447004e01e41c283270c9d008e0058015003a569c33d8011005e00b4154401d8cb60144005867b00220984049802f000a007c00e82a9005a073a00ec00b0cb601441308093003e001400a8009004a008c0e1814110164464409884900ba1194008802f00a605b4005801d26c216bcb4f8036804b002c0028b35296608540e240238012196c02882610126007c00a880b0072117c00583c508ca098404980050c520a4c3fe81b909fa112c15786310c6646a424780990369005632d8051001600441308093005e008c00a801f005a0eea00ac65b004a02b4005867b07a6008c02880150022098404988670076044401f83bb06361e0c2c28bd111a60c1c406814702d900fe13080930bd10096005865b004619ec1e98015002200bc3148025013a0eea01cc00b002200bc016c629004b050405d401f8022002c0028009005a53a4201921d004a005ca74840300ba0fa40058011005e00e400f808f1026202c42491190b5e002c2348011005e001404e85c5038a037c0298caf02d900e60058011005e0f644488815003e023a016c009002e008c0058011028200a401d401f88d2002c0468005027e02ac0a093d50371007620a8010802f00040058011002e02fc0044017803e18d412c80170ce2569c2fa805b0c6e03c41308093094610d400084692a124bc402286c90162028c371907b019630b400e82ab002201341e3800b000a0ad45129306802f007c31a8637086a03c41308093000211a4005808d0022005cad384a3005a00e4155840f2a1202c483d80b680731e4400e402d803e18dc0788261012618d400b84a3086a490a00bc01f0cd20004234800b000a004400495fb002e00960e7814100c1007e12c8abb0002001400f838b039d007e008800b0002096455d8141003e569ca74800908064874030401f8002002c0468011003a0aac15a804d081e4cd40f282211866022a00ec00b043a00449058813107e0044199868b01c900660028011038a0ccc0e74017801601ec01c8008801b01743c38419001a017a005c00b002e006200dc7470c4a0c2441588e7119e1914198852e802f030c00d8005002e028200dc01d002e03c406182610126001400d83d3039e0ad423589072b5628c40d0800d00b20b5c7118025041208cc310816d061220a4b03401b803a005c0618005003e0c6c00d800910a208cc0b6833f002a00b200dc03b0046030c0028011007e221c8a58409005a006a01fc3c52b0d00ee04f801502e1007e00b80f101860984049800500f6007a016c197029605c200ec01701e2030c1308093000a) (q (ReplayFast.packedGroup 3 0x1c002800102ba002c008938d0012105400c4001802e00140008015003a4e34008814f001200a40064001803600240038001000a007c008846500c607a4012800f1e42510c001820f0056204c12384d909a221641388a1f0322297a00fc00902e200445ec935280370004002938d003d006689c80d6802f005c04980190042009c002801b002900660028017249e005200bc007000a02240088063004a005c0cd81e900460e3c486831f060e003c2e682272d920062011c005002e08440138001003f1a140c94017800e00440318025000a0224232801f002e05645f28074802f00042328016803f009c92780088037) (ReplayFast.packedGroup 0 0x28001004e002400195a70025000e01c80348003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40833 : (runProg 6 (evenMask 217) (s40833,get4 s40833 0) p40833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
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
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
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
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  intro h8 h16 h21 h38 h52 h56 h71 h74 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s40833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R Z7554 u82 82),(R u1 Z3 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4656,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1817,Z5481,Z1817,Z1817⟩,⟨(R u52 Z2651 52),(R Z6609 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z186,Z3616,Z7721,Z186⟩,⟨Z1239,(R Z4812 u8 8),Z1239,Z1239⟩,⟨Z2117,Z5816,Z2117,Z2117⟩,⟨(R u56 (R u52 Z2864 52) 56),Z6818,(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3863,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1430 91),Z5087,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2281 37),Z6091,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6958 u82 82),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4312,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1566 27),Z5276,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2443,Z6474,Z2443,Z2443⟩,⟨Z3211,Z7344,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3441,Z7642,(R u65 Z26 65)⟩,⟨Z1107,(R Z4736 u8 8),Z1107,Z1107⟩,⟨(R (R Z1867 u104 104) u116 116),Z5579,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2700,Z6664,Z2700,Z2700⟩⟩,⟨⟨(R Z295 u69 69),Z3665,(R Z7745 u104 104),(R Z295 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4857 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z5968,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2917 57),Z6838,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z611 108),(R Z3980 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1500,Z5114,Z1500,Z1500⟩,⟨Z2329,Z6260,Z2329,Z2329⟩,⟨(R u57 Z3124 57),Z6991,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4428,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u16 Z1618 16),Z5331,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u121 Z2516 121),(R Z6504 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,(R Z7371 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3496,(R Z7664 u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1145 u85 85),(R Z4769 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1901 101),Z5678,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2768 56),Z6715,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u71 Z380 71),Z3719,(R Z7774 u104 104),(R u71 Z380 71)⟩,⟨(R u91 Z1380 91),(R Z4888 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2198 108),Z6008,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2941 121),(R Z6860 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4104,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1518,Z5152,Z1518,Z1518⟩,⟨Z2377,(R Z6364 u82 82),Z2377,Z2377⟩,⟨Z3174,(R Z7013 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u27 Z941 27),Z4516,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1657 u80 80),Z5379,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2555 52),(R Z6539 u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3280,(R Z7506 u82 82),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,Z7692,(R u65 Z130 65)⟩,⟨Z1201,(R Z4793 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1995 101),Z5772,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2813 56),Z6770,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u74 Z496 74),Z3810,(R Z7809 u104 104),(R u74 Z496 74)⟩,⟨(R u27 Z1398 27),Z5066,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2262 108),Z6056,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2973 121),Z6922,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4188,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1540,Z5181,Z1540,Z1540⟩,⟨Z2414,(R Z6396 u82 82),Z2414,Z2414⟩,⟨Z3195,(R Z7311 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z1001,Z4584,Z1001,Z1001⟩,⟨Z1760,Z5436,Z1760,Z1760⟩,⟨(R u52 Z2597 52),Z6578,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨(R Z3312 u120 120),(R Z7526 u82 82),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R Z7559 u82 82),(R u1 Z9 1)⟩,⟨Z1095,Z4672,Z1095,Z1095⟩,⟨Z1822,Z5491,Z1822,Z1822⟩,⟨(R u52 Z2655 52),(R Z6619 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z190,Z3633,Z7726,Z190⟩,⟨(R Z1250 u120 120),(R Z4829 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R (R Z2139 u10 10) u44 44),Z5852,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u56 Z2868 56),Z6823,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3873,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1455 21),Z5093,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2290 37),Z6096,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3075 u44 44),(R Z6974 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z787 16),Z4332,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1584 91),Z5312,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u16 Z2450 16),Z6488,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3236,Z7351,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3447,Z7647,(R u65 Z33 65)⟩,⟨Z1111,(R Z4752 u8 8),Z1111,Z1111⟩,⟨(R u37 Z1883 37),Z5590,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6669,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u71 Z331 71),Z3689,Z7756,(R u71 Z331 71)⟩,⟨(R Z1332 u10 10),(R Z4863 u8 8),(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨Z2160,Z5981,Z2160,Z2160⟩,⟨(R u57 Z2928 57),Z6843,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4008 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1504,Z5127,Z1504,Z1504⟩,⟨Z2348,Z6269,Z2348,Z2348⟩,⟨(R u121 Z3138 121),Z6996,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z887,Z4448,Z887,Z887⟩,⟨(R u16 Z1626 16),Z5341,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u121 Z2529 121),Z6514,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3267,(R Z7376 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3524,Z7675,(R u1 Z90 1)⟩,⟨(R u21 Z1152 21),(R Z4776 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1938 101),Z5715,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2786,Z6721,Z2786,Z2786⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3743,Z7785,(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1384 91),Z4910,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2222,Z6020,Z2222,Z2222⟩,⟨(R u121 Z2945 121),Z6871,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z680,Z4128,Z680,Z680⟩,⟨Z1525,Z5159,Z1525,Z1525⟩,⟨Z2381,(R (R Z6372 u82 82) u104 104),Z2381,Z2381⟩,⟨Z3179,Z7024,Z3179,Z3179⟩⟩,⟨⟨(R u91 Z970 91),Z4528,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5385,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2560,Z6549,Z2560,Z2560⟩,⟨(R u56 Z3284 56),(R Z7511 u82 82),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3575,(R Z7697 u104 104),(R Z163 u8 8)⟩,⟨(R u56 Z1210 56),(R Z4799 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5777,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2843,Z6776,Z2843,Z2843⟩⟩,⟨⟨(R u74 Z501 74),Z3823,(R Z7816 u104 104),(R u74 Z501 74)⟩,⟨(R u27 Z1402 27),Z5074,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2266 108),Z6064,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2977 121),Z6929,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4244,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1544,Z5190,Z1544,Z1544⟩,⟨Z2424,Z6452,Z2424,Z2424⟩,⟨Z3199,(R Z7318 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u52 Z1008 52),Z4596,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1765,Z5457,Z1765,Z1765⟩,⟨Z2606,Z6589,Z2606,Z2606⟩,⟨(R Z3316 u120 120),(R (R Z7531 u82 82) u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R Z7566 u82 82),(R u1 Z16 1)⟩,⟨(R u21 Z1099 21),Z4692,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u52 Z1830 52),Z5497,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2661 52),(R Z6624 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3641,(R Z7733 u104 104),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1254,(R Z4838 u8 8),Z1254,Z1254⟩,⟨(R u108 Z2144 108),Z5872,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u56 Z2873 56),Z6828,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u16 Z582 16),Z3878,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1470,Z5099,Z1470,Z1470⟩,⟨(R u101 Z2310 101),(R Z6238 u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3100 u116 116),Z6980,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z796 16),Z4364,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1591 91),Z5317,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2464,Z6492,Z2464,Z2464⟩,⟨Z3245,Z7357,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3470,(R Z7652 u104 104),(R u1 Z38 1)⟩,⟨Z1115,(R Z4757 u8 8),Z1115,Z1115⟩,⟨(R u101 Z1890 101),Z5601,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2732 101),Z6678,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u71 Z336 71),Z3696,Z7761,(R u71 Z336 71)⟩,⟨(R Z1355 u82 82),(R Z4869 u8 8),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2170,Z5986,Z2170,Z2170⟩,⟨(R u121 Z2932 121),(R Z6848 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z647,(R Z4032 u8 8),Z647,Z647⟩,⟨Z1508,Z5135,Z1508,Z1508⟩,⟨(R Z2355 u38 38),Z6285,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3149 121),(R Z7001 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z901,Z4472,Z901,Z901⟩,⟨Z1641,Z5354,Z1641,Z1641⟩,⟨(R u52 Z2544 52),Z6524,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨(R u56 Z3272 56),Z7387,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,Z7680,(R u1 Z104 1)⟩,⟨(R u71 Z1180 71),(R Z4783 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z1957 u104 104),Z5737,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2801 u120 120),Z6726,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z429 u10 10),Z3750,Z7790,(R Z429 u10 10)⟩,⟨(R u91 Z1389 91),Z4979,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2254 108),Z6025,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2949 57),Z6876,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z687 16),Z4144,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1530,Z5165,Z1530,Z1530⟩,⟨Z2392,(R Z6382 u82 82),Z2392,Z2392⟩,⟨Z3183,Z7029,Z3183,Z3183⟩⟩,⟨⟨(R u91 Z979 91),Z4548,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5391,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2588 u116 116),Z6561,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3296,(R Z7516 u82 82),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3596,Z7704,(R Z167 u8 8)⟩,⟨(R Z1222 u8 8),(R Z4803 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5786,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2854 u120 120),(R Z6796 u82 82),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u74 Z509 74),Z3837,Z7836,(R u74 Z509 74)⟩,⟨(R u91 Z1422 91),Z5078,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2270 108),(R Z6070 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2981 121),(R Z6948 u82 82),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z750 u7 7),Z4264,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1551,Z5205,Z1551,Z1551⟩,⟨Z2431,Z6460,Z2431,Z2431⟩,⟨Z3203,Z7334,Z3203,Z3203⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4616,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1788,Z5467,Z1788,Z1788⟩,⟨(R Z2641 u116 116),Z6594,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3322,(R Z7537 u82 82),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3410,Z7637,(R u65 Z21 65)⟩,⟨(R u21 Z1103 21),Z4724,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u108 Z1846 108),Z5510,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 (R u52 Z2665 52) 56),(R Z6628 u104 104),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨Z288,Z3649,Z7739,Z288⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4846 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u74 Z2150 74),Z5954,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u56 (R u52 Z2877 52) 56),Z6833,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨(R u108 Z600 108),Z3882,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1495 u85 85),Z5105,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2317 101),Z6250,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),Z6986,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4412,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1598 91),Z5324,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2490 57),Z6500,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3258,(R Z7362 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,Z7658,(R u1 Z45 1)⟩,⟨Z1141,(R Z4761 u8 8),Z1141,Z1141⟩,⟨(R u101 Z1895 101),Z5656,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2748 u85 85),Z6684,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3713,Z7768,(R u71 (R Z348 u69 69) 71)⟩,⟨(R u27 Z1369 27),(R Z4882 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2194 u44 44),(R Z5997 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2936 121),Z6854,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4080,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1512,Z5146,Z1512,Z1512⟩,⟨Z2367,(R Z6354 u82 82),Z2367,Z2367⟩,⟨Z3166,Z7007,Z3166,Z3166⟩⟩,⟨⟨Z907,Z4492,Z907,Z907⟩,⟨Z1650,Z5366,Z1650,Z1650⟩,⟨Z2551,Z6534,Z2551,Z2551⟩,⟨Z3276,(R Z7501 u82 82),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3550,Z7687,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1184 71),(R Z4788 u8 8),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u37 Z1961 37),Z5755,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2805 u120 120),(R Z6765 u82 82),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3757,(R Z7803 u104 104),(R u65 Z450 65)⟩,⟨Z1394,Z5057,Z1394,Z1394⟩,⟨(R u108 Z2258 108),Z6040,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2953 57),Z6883,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4164,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1536,Z5175,Z1536,Z1536⟩,⟨Z2405,(R Z6391 u82 82),Z2405,Z2405⟩,⟨Z3188,Z7036,Z3188,Z3188⟩⟩,⟨⟨Z989,Z4564,Z989,Z989⟩,⟨(R Z1735 u38 38),Z5409,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2592 u82 82),Z6568,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3303,(R Z7521 u82 82),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z180,Z3603,(R Z7710 u104 104),Z180⟩,⟨Z1232,(R Z4807 u8 8),Z1232,Z1232⟩,⟨(R u121 Z2096 121),Z5805,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2858,(R Z6801 u82 82),Z2858,Z2858⟩⟩,⟨⟨(R u27 Z522 27),Z3858,Z7847,(R u27 Z522 27)⟩,⟨(R u91 Z1426 91),Z5082,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2274 108),Z6080,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6953 u82 82),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u71 Z768 71),Z4292,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1559 27),Z5228,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2435,Z6469,Z2435,Z2435⟩,⟨Z3207,Z7340,Z3207,Z3207⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4640,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1812,Z5474,Z1812,Z1812⟩,⟨Z2646,(R Z6605 u104 104),Z2646,Z2646⟩,⟨Z3340,(R (R Z7543 u82 82) u104 104),Z3340,Z3340⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R Z7555 u82 82),(R u1 Z5 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4664,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1818,Z5482,Z1818,Z1818⟩,⟨(R u56 (R u52 Z2652 52) 56),(R Z6610 u104 104),(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨Z187,Z3619,Z7722,Z187⟩,⟨Z1241,(R Z4826 u8 8),Z1241,Z1241⟩,⟨Z2122,Z5841,Z2122,Z2122⟩,⟨(R u56 (R u52 Z2865 52) 56),Z6819,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3864,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1446,Z5090,Z1446,Z1446⟩,⟨(R u37 Z2284 37),Z6092,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6971,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4320,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1570 27),Z5282,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u16 Z2444 16),Z6482,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3219,(R Z7345 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3443,Z7643,(R u65 Z27 65)⟩,⟨Z1108,(R Z4738 u8 8),Z1108,Z1108⟩,⟨(R u37 Z1879 37),Z5584,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2703 37),Z6665,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z296 u69 69),Z3666,(R Z7746 u104 104),(R Z296 u69 69)⟩,⟨Z1307,(R Z4858 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2157 108),(R Z5973 u82 82),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2918 57),Z6839,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z618,(R Z3988 u8 8),Z618,Z618⟩,⟨Z1501,Z5120,Z1501,Z1501⟩,⟨Z2341,(R Z6261 u104 104),Z2341,Z2341⟩,⟨(R u121 Z3132 121),Z6992,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4432,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u16 Z1620 16),Z5337,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u121 Z2519 121),Z6509,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3264,(R Z7372 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3517,(R Z7665 u104 104),(R u65 Z68 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z4771 u8 8),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5690,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2771,(R Z6717 u82 82),Z2771,Z2771⟩⟩,⟨⟨(R u71 Z382 71),Z3722,(R Z7775 u104 104),(R u71 Z382 71)⟩,⟨(R u91 Z1381 91),(R Z4892 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2201 108),Z6009,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2942 121),(R Z6861 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4112,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1519,Z5154,Z1519,Z1519⟩,⟨Z2378,(R (R Z6369 u82 82) u104 104),Z2378,Z2378⟩,⟨Z3175,(R Z7014 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u27 Z954 27),Z4520,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1658 u80 80),Z5380,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2556 52),(R Z6540 u104 104),(R u52 Z2556 52),(R u52 Z2556 52)⟩,⟨(R u56 Z3281 56),(R Z7507 u82 82),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨Z141,Z3570,Z7694,Z141⟩,⟨(R u56 Z1205 56),(R Z4794 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1996 101),Z5773,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2815 56),(R Z6771 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u74 Z497 74),Z3813,(R Z7810 u104 104),(R u74 Z497 74)⟩,⟨(R u27 Z1399 27),Z5070,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2263 108),Z6058,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2974 121),Z6923,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4216,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1541,Z5184,Z1541,Z1541⟩,⟨Z2416,Z6449,Z2416,Z2416⟩,⟨Z3196,(R (R Z7312 u82 82) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u52 Z1002 52),Z4587,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1761,Z5443,Z1761,Z1761⟩,⟨(R u52 Z2600 52),Z6580,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3313,(R Z7528 u82 82),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3372,(R Z7560 u82 82),(R u1 Z10 1)⟩,⟨(R u21 Z1096 21),Z4676,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u52 Z1824 52),Z5492,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u56 (R u52 Z2658 52) 56),(R Z6620 u104 104),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨Z191,Z3635,Z7730,Z191⟩,⟨(R Z1251 u120 120),(R Z4831 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2140 u10 10) u44 44),Z5854,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u56 (R u52 Z2870 52) 56),Z6824,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨Z560,Z3874,Z560,Z560⟩,⟨Z1457,Z5095,Z1457,Z1457⟩,⟨(R u37 Z2291 37),Z6098,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u108 Z3090 108),Z6976,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 Z789 16),Z4336,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1585 91),Z5314,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u16 Z2451 16),Z6489,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3239,Z7352,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3449,Z7649,(R (R u65 Z34 65) u69 69)⟩,⟨Z1112,(R Z4753 u8 8),Z1112,Z1112⟩,⟨(R u37 Z1885 37),Z5591,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6670,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u71 Z332 71),Z3690,Z7757,(R u71 Z332 71)⟩,⟨(R u74 Z1345 74),(R Z4865 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2161 74),Z5982,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2929 57),Z6845,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4012 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1505,Z5128,Z1505,Z1505⟩,⟨(R Z2351 u38 38),Z6270,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3142 121),Z6998,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z894,Z4460,Z894,Z894⟩,⟨Z1628,Z5342,Z1628,Z1628⟩,⟨(R u121 Z2532 121),Z6521,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u56 Z3269 56),Z7383,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,Z7676,(R u1 Z91 1)⟩,⟨(R u21 Z1161 21),(R Z4777 u8 8),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1939 101),Z5716,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2788,Z6722,Z2788,Z2788⟩⟩,⟨⟨Z406,Z3746,Z7786,Z406⟩,⟨(R u91 Z1385 91),Z4914,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2250 108),Z6021,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2946,Z6872,Z2946,Z2946⟩⟩,⟨⟨Z681,Z4132,Z681,Z681⟩,⟨Z1527,Z5160,Z1527,Z1527⟩,⟨Z2382,(R Z6377 u82 82),Z2382,Z2382⟩,⟨Z3180,Z7025,Z3180,Z3180⟩⟩,⟨⟨(R u91 Z971 91),Z4532,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5387,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2561,Z6550,Z2561,Z2561⟩,⟨Z3291,(R Z7512 u82 82),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3579,Z7699,(R Z164 u8 8)⟩,⟨(R u56 Z1214 56),(R Z4800 u8 8),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z5778,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2847,Z6777,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z506 74),Z3830,(R Z7817 u104 104),(R u74 Z506 74)⟩,⟨(R u27 Z1403 27),Z5075,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2267 108),Z6066,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2978 121),Z6930,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z724,Z4252,Z724,Z724⟩,⟨Z1546,Z5191,Z1546,Z1546⟩,⟨Z2427,Z6454,Z2427,Z2427⟩,⟨Z3200,(R Z7319 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z1021,Z4600,Z1021,Z1021⟩,⟨Z1773,Z5461,Z1773,Z1773⟩,⟨Z2632,Z6590,Z2632,Z2632⟩,⟨Z3317,(R Z7533 u82 82),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3378,Z7633,(R u1 Z17 1)⟩,⟨(R u21 Z1100 21),Z4700,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1831,Z5507,Z1831,Z1831⟩,⟨(R u52 Z2662 52),(R Z6625 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3642,Z7735,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4839 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2145 108),Z5891,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u56 Z2874 56),Z6829,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3879,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1476,Z5100,Z1476,Z1476⟩,⟨(R u101 Z2311 101),Z6245,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3105,Z6981,Z3105,Z3105⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4380,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1592 91),Z5318,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2467 108),Z6494,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3246,Z7359,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3471,Z7654,(R u1 Z39 1)⟩,⟨Z1135,(R Z4758 u8 8),Z1135,Z1135⟩,⟨(R u101 Z1891 101),Z5606,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2734 101),Z6679,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u71 Z343 71),Z3707,Z7762,(R u71 Z343 71)⟩,⟨(R u27 Z1362 27),(R Z4870 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2181,Z5990,Z2181,Z2181⟩,⟨(R u121 Z2933 121),Z6850,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z648,(R Z4040 u8 8),Z648,Z648⟩,⟨Z1509,Z5141,Z1509,Z1509⟩,⟨Z2359,Z6286,Z2359,Z2359⟩,⟨(R u121 Z3150 121),Z7003,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z904,Z4476,Z904,Z904⟩,⟨Z1643,Z5360,Z1643,Z1643⟩,⟨(R u52 Z2545 52),Z6525,(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨(R u56 Z3273 56),Z7389,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3545,Z7681,(R Z113 u7 7)⟩,⟨Z1181,(R Z4784 u8 8),Z1181,Z1181⟩,⟨Z1958,Z5750,Z1958,Z1958⟩,⟨(R Z2802 u120 120),Z6728,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3752,Z7794,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1390 91),Z4988,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2255 108),Z6026,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2950 57),Z6877,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z691,Z4148,Z691,Z691⟩,⟨Z1533,Z5169,Z1533,Z1533⟩,⟨Z2401,(R Z6383 u82 82),Z2401,Z2401⟩,⟨Z3184,Z7030,Z3184,Z3184⟩⟩,⟨⟨(R u91 Z980 91),Z4552,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,Z5401,Z1712,Z1712⟩,⟨(R (R Z2589 u82 82) u116 116),Z6562,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3297,(R Z7517 u82 82),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z172,Z3598,(R Z7706 u104 104),Z172⟩,⟨Z1228,(R Z4804 u8 8),Z1228,Z1228⟩,⟨(R u57 Z2067 57),Z5788,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2855 u120 120),(R Z6797 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u74 Z510 74),Z3840,Z7840,(R u74 Z510 74)⟩,⟨(R u91 Z1423 91),Z5079,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2271 108),(R Z6071 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2982 121),(R Z6949 u82 82),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4272,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1552,Z5214,Z1552,Z1552⟩,⟨Z2432,(R Z6461 u104 104),Z2432,Z2432⟩,⟨Z3204,(R Z7335 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4620,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1799,Z5468,Z1799,Z1799⟩,⟨(R Z2642 u116 116),Z6596,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3326,(R Z7538 u82 82),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,Z7638,(R u65 Z22 65)⟩,⟨(R u21 Z1104 21),Z4728,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1848,Z5550,Z1848,Z1848⟩,⟨(R u56 (R u52 Z2666 52) 56),Z6653,(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨Z290,Z3651,Z7740,Z290⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4847 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u74 Z2152 74),Z5956,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z6834,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨(R u74 Z605 74),Z3883,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1496,Z5108,Z1496,Z1496⟩,⟨(R u101 Z2320 101),Z6254,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3116 57),Z6987,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4416,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1606,Z5325,Z1606,Z1606⟩,⟨(R u57 Z2493 57),(R Z6501 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3259,Z7364,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,Z7659,(R u65 Z62 65)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z4762 u8 8),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1896 101),Z5666,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2753,Z6702,Z2753,Z2753⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3715,(R Z7770 u104 104),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u27 Z1377 27),(R Z4883 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2195 u44 44),(R Z5998 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2938 121),Z6855,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4084,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1513,Z5148,Z1513,Z1513⟩,⟨Z2369,(R Z6356 u82 82),Z2369,Z2369⟩,⟨Z3168,Z7008,Z3168,Z3168⟩⟩,⟨⟨Z908,Z4504,Z908,Z908⟩,⟨(R Z1653 u80 80),Z5371,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u52 Z2552 52),Z6536,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3277,(R Z7502 u82 82),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3563,Z7688,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1193 71),(R Z4789 u8 8),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u37 Z1969 37),Z5759,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,Z6767,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z486 74),Z3763,(R Z7805 u104 104),(R u74 Z486 74)⟩,⟨(R u27 Z1395 27),Z5058,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2259 108),(R Z6046 u82 82),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2954 57),(R Z6918 u82 82),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z705,Z4168,Z705,Z705⟩,⟨Z1537,Z5176,Z1537,Z1537⟩,⟨Z2406,(R Z6392 u82 82),Z2406,Z2406⟩,⟨Z3192,(R Z7308 u82 82),Z3192,Z3192⟩⟩,⟨⟨Z992,Z4568,Z992,Z992⟩,⟨(R Z1737 u38 38),Z5410,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6569 u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3306,(R Z7522 u82 82),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z183,Z3613,(R Z7711 u104 104),Z183⟩,⟨Z1233,(R Z4808 u8 8),Z1233,Z1233⟩,⟨(R u121 Z2102 121),Z5808,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R Z6803 u82 82),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨(R u27 Z528 27),Z3859,Z7848,(R u27 Z528 27)⟩,⟨(R u91 Z1427 91),Z5083,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2275 108),Z6082,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6954 u82 82),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u71 Z770 71),Z4296,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1560 27),Z5233,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2437,Z6470,Z2437,Z2437⟩,⟨Z3208,Z7341,Z3208,Z3208⟩⟩,⟨⟨(R u21 Z1044 21),Z4644,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1813,Z5475,Z1813,Z1813⟩,⟨(R u56 (R u52 Z2648 52) 56),(R Z6606 u104 104),(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,⟨Z3341,(R (R Z7544 u82 82) u104 104),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3355,(R Z7556 u82 82),(R u1 Z6 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4668,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1819,Z5487,Z1819,Z1819⟩,⟨(R u56 (R u52 Z2653 52) 56),(R Z6617 u104 104),(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨Z188,Z3620,Z7724,Z188⟩,⟨Z1244,(R Z4827 u8 8),Z1244,Z1244⟩,⟨Z2134,Z5850,Z2134,Z2134⟩,⟨(R u56 (R u52 Z2866 52) 56),Z6820,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3866,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1447,Z5091,Z1447,Z1447⟩,⟨(R u37 Z2285 37),Z6094,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6972,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4324,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1571 27),Z5283,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u16 Z2445 16),Z6484,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3233,Z7347,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3445,(R Z7644 u104 104),(R u65 Z31 65)⟩,⟨Z1109,(R Z4744 u8 8),Z1109,Z1109⟩,⟨(R u37 Z1880 37),Z5586,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6666,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z297 u69 69),Z3668,(R Z7747 u104 104),(R Z297 u69 69)⟩,⟨Z1329,(R Z4861 u8 8),Z1329,Z1329⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z5974 u82 82),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2924 57),(R Z6840 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z621,(R Z3992 u8 8),Z621,Z621⟩,⟨Z1502,Z5121,Z1502,Z1502⟩,⟨Z2342,(R Z6262 u104 104),Z2342,Z2342⟩,⟨(R u121 Z3136 121),(R Z6993 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4436,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u16 Z1622 16),Z5338,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u121 Z2523 121),Z6510,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3265,(R Z7374 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3521,(R Z7666 u104 104),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1147 u82 82),(R Z4773 u8 8),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1936 101),Z5691,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2778 u38 38),Z6719,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u71 Z385 71),Z3724,Z7782,(R u71 Z385 71)⟩,⟨(R u91 Z1382 91),(R Z4895 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2203 108),Z6010,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2943 121),(R Z6862 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4116,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1521,Z5155,Z1521,Z1521⟩,⟨Z2379,(R (R Z6370 u82 82) u104 104),Z2379,Z2379⟩,⟨Z3177,(R Z7015 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u91 Z964 91),Z4524,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5381,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2557 52),Z6545,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨(R u56 Z3282 56),(R Z7509 u82 82),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨Z151,Z3572,Z7695,Z151⟩,⟨Z1206,(R Z4796 u8 8),Z1206,Z1206⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5774,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2817,Z6773,Z2817,Z2817⟩⟩,⟨⟨(R u74 Z498 74),Z3816,(R Z7811 u104 104),(R u74 Z498 74)⟩,⟨(R u27 Z1400 27),Z5072,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2264 108),Z6060,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2975 121),(R Z6924 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4224,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1542,Z5185,Z1542,Z1542⟩,⟨Z2418,Z6450,Z2418,Z2418⟩,⟨Z3197,(R Z7314 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u52 Z1005 52),Z4588,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1762,Z5447,Z1762,Z1762⟩,⟨(R u52 Z2601 52),Z6582,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨(R Z3314 u120 120),(R Z7529 u82 82),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,(R Z7564 u82 82),(R u1 Z11 1)⟩,⟨(R u21 Z1097 21),Z4684,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1825,Z5493,Z1825,Z1825⟩,⟨(R u56 (R u52 Z2659 52) 56),(R Z6621 u104 104),(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨Z247,Z3637,Z7731,Z247⟩,⟨(R Z1252 u120 120),(R Z4835 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R (R Z2141 u10 10) u44 44),Z5866,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u56 (R u52 Z2871 52) 56),Z6826,(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨Z565,Z3875,Z565,Z565⟩,⟨(R u21 Z1461 21),Z5096,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2304 101),Z6100,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u108 Z3094 108),Z6977,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z790 16),Z4348,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1586 91),Z5315,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u16 Z2455 16),Z6490,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3240,(R Z7354 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z35,Z3463,Z7650,Z35⟩,⟨Z1113,(R Z4755 u8 8),Z1113,Z1113⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5592,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6672,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u71 Z334 71),Z3691,Z7758,(R u71 Z334 71)⟩,⟨(R u74 Z1349 74),(R Z4866 u8 8),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2162 74),Z5984,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2930 121),Z6846,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4016 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1506,Z5131,Z1506,Z1506⟩,⟨(R Z2353 u38 38),Z6274,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3143 121),Z6999,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z896,Z4464,Z896,Z896⟩,⟨Z1634,Z5352,Z1634,Z1634⟩,⟨Z2537,Z6522,Z2537,Z2537⟩,⟨Z3270,Z7385,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,Z7677,(R u1 Z92 1)⟩,⟨(R u21 Z1163 21),(R Z4781 u8 8),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1940 101),Z5735,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2797,(R Z6723 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z417 1),Z3747,Z7788,(R u1 Z417 1)⟩,⟨(R u91 Z1387 91),Z4965,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2251 108),Z6022,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2947 57),Z6873,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z685 16),Z4136,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1528,Z5162,Z1528,Z1528⟩,⟨Z2388,(R Z6378 u82 82),Z2388,Z2388⟩,⟨Z3181,Z7026,Z3181,Z3181⟩⟩,⟨⟨(R u91 Z973 91),Z4536,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5388,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2573,Z6551,Z2573,Z2573⟩,⟨Z3293,(R Z7513 u82 82),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z165,Z3589,Z7700,Z165⟩,⟨(R u56 Z1216 56),(R Z4801 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2019 56),Z5780,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨Z2850,(R Z6794 u82 82),Z2850,Z2850⟩⟩,⟨⟨(R u74 Z507 74),Z3833,Z7834,(R u74 Z507 74)⟩,⟨(R u27 Z1404 27),Z5076,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2268 108),Z6068,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2979 121),Z6931,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z727 16),Z4256,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1548,Z5192,Z1548,Z1548⟩,⟨Z2429,Z6457,Z2429,Z2429⟩,⟨Z3201,Z7332,Z3201,Z3201⟩⟩,⟨⟨Z1032,Z4604,Z1032,Z1032⟩,⟨Z1786,Z5462,Z1786,Z1786⟩,⟨Z2636,Z6591,Z2636,Z2636⟩,⟨Z3319,(R Z7534 u82 82),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3380,Z7634,(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1101 21),Z4704,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u52 Z1834 52),Z5508,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2663 52),(R Z6626 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3644,Z7736,(R (R Z272 u5 5) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4842 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z5919,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u56 Z2875 56),Z6830,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u74 Z593 74),Z3880,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1483,Z5101,Z1483,Z1483⟩,⟨(R u101 Z2313 101),Z6246,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),Z6983,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4384,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1596 91),Z5319,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2473 108),Z6496,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3251,Z7360,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3472,Z7655,(R u1 Z41 1)⟩,⟨Z1136,(R Z4759 u8 8),Z1136,Z1136⟩,⟨(R u101 Z1892 101),Z5616,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2738 101),Z6681,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u71 Z346 71),Z3708,Z7766,(R u71 Z346 71)⟩,⟨(R u27 Z1367 27),(R Z4874 u8 8),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2188,Z5994,Z2188,Z2188⟩,⟨(R u121 Z2934 121),Z6851,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4044 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1510,Z5142,Z1510,Z1510⟩,⟨Z2361,Z6288,Z2361,Z2361⟩,⟨Z3155,Z7004,Z3155,Z3155⟩⟩,⟨⟨Z905,Z4480,Z905,Z905⟩,⟨Z1645,Z5361,Z1645,Z1645⟩,⟨Z2547,Z6526,Z2547,Z2547⟩,⟨Z3274,Z7395,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,Z7685,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1182 71),(R Z4786 u8 8),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z1959 37),Z5751,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2803 u120 120),Z6729,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3754,Z7795,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1391 91),Z5005,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2256 108),Z6028,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2951 57),Z6881,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4152,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1534,Z5171,Z1534,Z1534⟩,⟨Z2403,(R Z6389 u82 82),Z2403,Z2403⟩,⟨Z3186,Z7034,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z982 91),Z4556,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1726,Z5403,Z1726,Z1726⟩,⟨(R (R Z2590 u82 82) u116 116),Z6564,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3300,(R Z7519 u82 82),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z175,Z3601,(R Z7707 u104 104),Z175⟩,⟨Z1229,(R Z4805 u8 8),Z1229,Z1229⟩,⟨(R u57 Z2070 57),Z5796,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2856 u120 120),(R (R Z6798 u82 82) u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u74 Z511 74),Z3841,Z7841,(R u74 Z511 74)⟩,⟨(R u91 Z1424 91),Z5080,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2272 108),(R Z6072 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2998,(R Z6950 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u71 Z764 71),Z4276,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1554 27),Z5215,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2433,(R Z6462 u104 104),Z2433,Z2433⟩,⟨Z3205,Z7337,Z3205,Z3205⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z4624,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1801,Z5470,Z1801,Z1801⟩,⟨(R Z2644 u116 116),Z6598,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3337,(R (R Z7540 u82 82) u104 104),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,Z7640,(R u65 Z23 65)⟩,⟨(R u21 Z1105 21),Z4732,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z1853 108),Z5556,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2667 52),Z6654,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z293,Z3661,(R Z7742 u104 104),Z293⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4848 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2154 108),Z5965,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u56 Z2879 56),Z6836,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3884,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R Z1498 u85 85),Z5112,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2322 101),Z6257,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3118 57),Z6989,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4420,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u16 Z1609 16),Z5328,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u57 Z2499 57),(R Z6502 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3260,Z7367,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3491,(R Z7661 u104 104),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z4765 u8 8),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1898 101),Z5671,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2764 56),Z6709,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3716,(R Z7771 u104 104),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1378 91),(R Z4886 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2196,(R Z6000 u104 104),Z2196,Z2196⟩,⟨(R u121 Z2939 121),(R Z6857 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4096,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1515,Z5150,Z1515,Z1515⟩,⟨Z2371,(R Z6357 u82 82),Z2371,Z2371⟩,⟨Z3172,(R Z7010 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z909,Z4508,Z909,Z909⟩,⟨(R Z1655 u80 80),Z5376,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2553 52),(R Z6537 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨(R u56 Z3278 56),(R Z7503 u82 82),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3564,(R Z7689 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1194 71),(R Z4790 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u37 Z1970 37),Z5760,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2808 56),Z6768,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u74 Z488 74),Z3773,(R Z7806 u104 104),(R u74 Z488 74)⟩,⟨(R u27 Z1396 27),Z5060,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2260 108),(R Z6048 u82 82),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2955 57),Z6920,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z706,Z4180,Z706,Z706⟩,⟨Z1538,Z5177,Z1538,Z1538⟩,⟨Z2411,(R Z6393 u82 82),Z2411,Z2411⟩,⟨Z3193,(R Z7309 u82 82),Z3193,Z3193⟩⟩,⟨⟨Z995,Z4572,Z995,Z995⟩,⟨Z1752,Z5415,Z1752,Z1752⟩,⟨Z2594,(R Z6570 u104 104),Z2594,Z2594⟩,⟨Z3309,(R (R Z7523 u82 82) u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z184,Z3614,Z7718,Z184⟩,⟨Z1235,(R Z4810 u8 8),Z1235,Z1235⟩,⟨(R u121 Z2109 121),Z5814,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2862 56),(R Z6804 u82 82),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3860,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1428 91),Z5085,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2276,Z6089,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6956 u82 82),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4304,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1564 27),Z5237,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2438,Z6472,Z2438,Z2438⟩,⟨Z3209,Z7342,Z3209,Z3209⟩⟩,⟨⟨(R u21 Z1051 21),Z4648,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1814,Z5478,Z1814,Z1814⟩,⟨(R u52 Z2649 52),(R Z6607 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3343,(R (R Z7545 u82 82) u104 104),Z3343,Z3343⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3357,(R Z7558 u82 82),(R u1 Z7 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4671,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u52 Z1821 52),Z5488,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u56 (R u52 Z2654 52) 56),(R Z6618 u104 104),(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨Z189,Z3632,Z7725,Z189⟩,⟨(R Z1249 u120 120),(R Z4828 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2138 u44 44),Z5851,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u56 Z2867 56),(R Z6821 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3868,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1449 21),Z5092,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z2287 37),Z6095,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3052,Z6973,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z784 16),Z4328,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1580 91),Z5305,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2449,Z6486,Z2449,Z2449⟩,⟨Z3234,Z7350,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3446,Z7646,(R u65 Z32 65)⟩,⟨Z1110,(R Z4751 u8 8),Z1110,Z1110⟩,⟨(R u37 Z1882 37),Z5587,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2714 37),Z6668,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z298 u69 69),Z3670,Z7754,(R Z298 u69 69)⟩,⟨(R Z1330 u10 10),(R Z4862 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z5976 u82 82),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2925 57),Z6842,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z637,(R Z4004 u8 8),Z637,Z637⟩,⟨Z1503,Z5124,Z1503,Z1503⟩,⟨Z2345,(R Z6264 u104 104),Z2345,Z2345⟩,⟨(R u121 Z3137 121),Z6995,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4444,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u16 Z1623 16),Z5340,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u121 Z2525 121),Z6512,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3266 56),(R Z7375 u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨Z88,Z3522,Z7673,Z88⟩,⟨Z1148,(R Z4775 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1937 101),Z5705,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2784,Z6720,Z2784,Z2784⟩⟩,⟨⟨Z391,Z3742,Z7784,Z391⟩,⟨(R u91 Z1383 91),(R Z4896 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2205 108),Z6018,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2944 121),Z6869,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z679,Z4120,Z679,Z679⟩,⟨Z1524,Z5156,Z1524,Z1524⟩,⟨Z2380,(R (R Z6371 u82 82) u104 104),Z2380,Z2380⟩,⟨Z3178,Z7022,Z3178,Z3178⟩⟩,⟨⟨(R u91 Z967 91),Z4527,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5383,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2558,Z6546,Z2558,Z2558⟩,⟨Z3283,(R Z7510 u82 82),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z161,Z3574,Z7696,Z161⟩,⟨(R u56 Z1208 56),(R Z4797 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z1998 101),Z5776,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2824,Z6774,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z499 74),Z3817,(R Z7815 u104 104),(R u74 Z499 74)⟩,⟨(R u27 Z1401 27),Z5073,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2265 108),Z6062,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2976 121),Z6926,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z717,Z4228,Z717,Z717⟩,⟨Z1543,Z5186,Z1543,Z1543⟩,⟨Z2421,Z6451,Z2421,Z2421⟩,⟨Z3198,(R Z7317 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z1006,Z4592,Z1006,Z1006⟩,⟨Z1763,Z5448,Z1763,Z1763⟩,⟨(R u52 Z2604 52),Z6584,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨(R Z3315 u120 120),(R Z7530 u82 82),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R Z7565 u82 82),(R u1 Z15 1)⟩,⟨(R u21 Z1098 21),Z4688,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u52 Z1828 52),Z5496,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u56 (R u52 Z2660 52) 56),(R Z6622 u104 104),(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3639,Z7732,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1253 u120 120),(R Z4837 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R Z2143 u10 10) u44 44),Z5868,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u56 (R u52 Z2872 52) 56),Z6827,(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨(R u16 Z570 16),Z3876,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u21 Z1467 21),Z5097,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2307 101),(R Z6237 u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u108 Z3097 108),Z6979,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z793 16),Z4360,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1590 91),Z5316,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2462 108),Z6491,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3241,Z7356,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3469,Z7651,(R u1 Z36 1)⟩,⟨Z1114,(R Z4756 u8 8),Z1114,Z1114⟩,⟨(R u101 Z1889 101),Z5595,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2729 101),Z6677,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u71 Z335 71),Z3692,Z7760,(R u71 Z335 71)⟩,⟨(R u74 Z1352 74),(R Z4867 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2163 74),Z5985,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2931 121),Z6847,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4028 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1507,Z5133,Z1507,Z1507⟩,⟨(R Z2354 u38 38),Z6282,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3144 121),Z7000,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z898,Z4468,Z898,Z898⟩,⟨Z1636,Z5353,Z1636,Z1636⟩,⟨Z2541,Z6523,Z2541,Z2541⟩,⟨Z3271,Z7386,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3539,Z7679,(R u1 Z103 1)⟩,⟨(R Z1173 u7 7),(R Z4782 u8 8),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 Z1941 101),Z5736,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2800 u120 120),Z6725,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3749,Z7789,(R u1 Z424 1)⟩,⟨(R u91 Z1388 91),Z4966,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2252 108),Z6024,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2948 57),Z6875,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z686 16),Z4140,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1529,Z5163,Z1529,Z1529⟩,⟨Z2389,(R Z6380 u82 82),Z2389,Z2389⟩,⟨Z3182,Z7028,Z3182,Z3182⟩⟩,⟨⟨(R u91 Z977 91),Z4544,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5389,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2584,Z6558,Z2584,Z2584⟩,⟨Z3294,(R (R Z7514 u82 82) u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3591,Z7702,(R Z166 u8 8)⟩,⟨(R u56 Z1219 56),(R Z4802 u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2028 56),Z5782,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R Z2853 u120 120),(R Z6795 u82 82),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u74 Z508 74),Z3835,Z7835,(R u74 Z508 74)⟩,⟨(R u91 Z1421 91),Z5077,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2269 108),(R Z6069 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2980 121),(R Z6947 u82 82),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4260,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1550,Z5198,Z1550,Z1550⟩,⟨Z2430,Z6458,Z2430,Z2430⟩,⟨Z3202,Z7333,Z3202,Z3202⟩⟩,⟨⟨(R Z1036 u82 82),Z4612,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1787,Z5463,Z1787,Z1787⟩,⟨Z2639,Z6593,Z2639,Z2639⟩,⟨Z3321,(R Z7536 u82 82),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3403,(R Z7635 u104 104),(R u65 Z19 65)⟩,⟨(R u21 Z1102 21),Z4708,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u52 Z1837 52),Z5509,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u56 (R u52 Z2664 52) 56),(R Z6627 u104 104),(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨Z287,Z3645,Z7738,Z287⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4843 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2148,Z5946,Z2148,Z2148⟩,⟨(R u56 (R u52 Z2876 52) 56),(R Z6831 u104 104),(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3881,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R Z1494 u85 85),Z5102,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2316 101),Z6249,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3110 57),(R Z6984 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z800 16),Z4404,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u91 Z1597 91),Z5321,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6498,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3257,Z7361,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3475,Z7657,(R u1 Z42 1)⟩,⟨Z1137,(R Z4760 u8 8),Z1137,Z1137⟩,⟨(R u101 Z1894 101),Z5636,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2740 101),Z6682,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3710,Z7767,(R u71 (R Z347 u69 69) 71)⟩,⟨(R u27 Z1368 27),(R Z4876 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2193 u44 44),Z5996,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2935 121),Z6853,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4060,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1511,Z5145,Z1511,Z1511⟩,⟨Z2365,(R Z6353 u82 82),Z2365,Z2365⟩,⟨Z3158,Z7006,Z3158,Z3158⟩⟩,⟨⟨Z906,Z4488,Z906,Z906⟩,⟨Z1647,Z5363,Z1647,Z1647⟩,⟨Z2548,Z6533,Z2548,Z2548⟩,⟨(R u56 Z3275 56),Z7396,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3548,Z7686,(R u65 Z118 65)⟩,⟨Z1183,(R Z4787 u8 8),Z1183,Z1183⟩,⟨(R u37 Z1960 37),Z5754,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2804,Z6730,Z2804,Z2804⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3756,Z7796,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1393 91),Z5020,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2257 108),Z6038,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2952 57),Z6882,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4160,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1535,Z5172,Z1535,Z1535⟩,⟨Z2404,(R Z6390 u82 82),Z2404,Z2404⟩,⟨Z3187,Z7035,Z3187,Z3187⟩⟩,⟨⟨Z985,Z4560,Z985,Z985⟩,⟨(R Z1734 u38 38),Z5405,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2591 u82 82) u116 116),Z6566,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3302,(R Z7520 u82 82),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z179,Z3602,(R Z7709 u104 104),Z179⟩,⟨Z1230,(R Z4806 u8 8),Z1230,Z1230⟩,⟨(R u121 Z2093 121),Z5799,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2857 u120 120),(R Z6800 u82 82),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3854,Z7846,(R u27 Z518 27)⟩,⟨(R u91 Z1425 91),Z5081,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2273 108),Z6078,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6951 u82 82) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u71 Z765 71),Z4284,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1558 27),Z5221,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2434,(R Z6464 u104 104),Z2434,Z2434⟩,⟨Z3206,Z7338,Z3206,Z3206⟩⟩,⟨⟨(R Z1040 u116 116),Z4632,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1811,Z5472,Z1811,Z1811⟩,⟨(R Z2645 u116 116),Z6600,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3339,(R (R Z7541 u82 82) u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z7641,(R u65 Z25 65)⟩,⟨Z1106,(R Z4735 u8 8),Z1106,Z1106⟩,⟨(R u108 Z1859 108),Z5569,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u52 Z2671 52),Z6662,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R Z294 u69 69),Z3663,(R Z7743 u104 104),(R Z294 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4852 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2155 108),Z5966,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2915 57),Z6837,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3886,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R Z1499 u85 85),Z5113,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2325,Z6258,Z2325,Z2325⟩,⟨(R u57 Z3123 57),Z6990,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z830,Z4424,Z830,Z830⟩,⟨(R u16 Z1614 16),Z5330,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2511,(R Z6503 u104 104),Z2511,Z2511⟩,⟨Z3262,Z7369,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R Z7662 u104 104),(R u65 Z65 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z4766 u8 8),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1899 101),Z5677,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2766 56),Z6712,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3718,(R Z7773 u104 104),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1379 91),(R Z4887 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2197 108),Z6006,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2940 121),(R Z6858 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,⟨Z1516,Z5151,Z1516,Z1516⟩,⟨Z2376,(R Z6362 u82 82),Z2376,Z2376⟩,⟨Z3173,(R Z7011 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z936,Z4512,Z936,Z936⟩,⟨(R Z1656 u80 80),Z5377,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u52 Z2554 52),(R Z6538 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨(R u56 Z3279 56),(R (R Z7504 u82 82) u104 104),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,Z7691,(R u65 Z129 65)⟩,⟨(R Z1196 u85 85),(R Z4792 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1972 37),Z5767,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2811 56),Z6769,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u74 Z492 74),Z3799,(R Z7807 u104 104),(R u74 Z492 74)⟩,⟨(R u27 Z1397 27),Z5065,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2261 108),Z6054,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2956 57),Z6921,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z707,Z4184,Z707,Z707⟩,⟨Z1539,Z5180,Z1539,Z1539⟩,⟨Z2412,(R Z6394 u82 82),Z2412,Z2412⟩,⟨Z3194,(R Z7310 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u52 Z999 52),Z4580,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1759,Z5416,Z1759,Z1759⟩,⟨(R u52 Z2595 52),(R Z6572 u104 104),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨(R Z3311 u120 120),(R Z7525 u82 82),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨Z185,Z3615,Z7720,Z185⟩,⟨Z1238,(R Z4811 u8 8),Z1238,Z1238⟩,⟨Z2112,Z5815,Z2112,Z2112⟩,⟨(R u56 Z2863 56),(R Z6805 u82 82),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3861,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1429 91),Z5086,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2278 37),Z6090,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6957 u82 82),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4308,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1565 27),Z5251,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u16 Z2439 16),Z6473,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3210,Z7343,Z3210,Z3210⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4652,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1815,Z5479,Z1815,Z1815⟩,⟨(R u52 Z2650 52),(R Z6608 u104 104),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3351,(R Z7552 u82 82),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40833 ok40833)
