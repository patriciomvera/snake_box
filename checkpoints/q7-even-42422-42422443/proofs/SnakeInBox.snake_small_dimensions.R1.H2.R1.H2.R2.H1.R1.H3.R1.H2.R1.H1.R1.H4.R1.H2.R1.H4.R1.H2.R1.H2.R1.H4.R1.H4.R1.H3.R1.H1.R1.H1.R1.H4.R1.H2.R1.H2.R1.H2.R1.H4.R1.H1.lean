import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s17023 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 999883785980477466) (lf 286727) (lf 286727)) (lf 12953575611) (lf 8855513644349823500462) (lf 693629112828510216)) (node (node (lf 116560313385106) (lf 1071977669405294684) (lf 116560313385106) (lf 116560313385106)) (lf 6376005711) (lf 141304224522429) (lf 16577429680)) (node (lf 6509830169) (lf 6376087579) (lf 3408153) (lf 639585919246123016)) (node (lf 132504104607889) (lf 7852564549) (lf 1080980468466057300) (lf 8191075022739054264334))) (node (node (node (lf 9597689991) (lf 1153018272368558112) (lf 9597689991) (lf 9597689991)) (lf 106115557105825) (lf 111830139851395718072385586) (lf 135805524836360)) (node (node (lf 12416458905) (lf 130854501072976) (lf 12416458905) (lf 12416458905)) (lf 1513271053890756680) (lf 9445881521099734106302) (lf 135805659381870)) (node (lf 1315106070263562274) (lf 12839492374438441861204) (lf 3227973) (lf 720650712538939400)) (node (lf 1387172460663054386) (lf 6913040457) (lf 8412616109902717845544) (lf 129754989707278))) (node (node (node (lf 7379454313395251101828) (lf 129753110151200) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1026932878649892996) (lf 16443547829) (lf 1071934784022142990)) (node (node (lf 761883) (lf 1062970471492583492) (lf 761883) (lf 761883)) (lf 1745093) (lf 70926889590849) (lf 1112510067393658948)) (node (lf 101166412513416) (lf 8265145767599913156766) (lf 3162463) (lf 999902480496836616)) (node (lf 9076653869361316282518) (lf 8120770601) (lf 9298239982621621616704) (lf 1071986463216615438))) (node (node (node (lf 97316511015049) (lf 122058408591454) (lf 97316511015049) (lf 97316511015049)) (lf 1646729) (lf 16980598971) (lf 96767761637408)) (node (node (lf 122608365609119) (lf 9445732885811436437596) (lf 122608365609119) (lf 122608365609119)) (lf 16711868569) (lf 3162371) (lf 140746078945331)) (node (lf 105015240155279) (lf 123710025212065) (lf 102264245608506) (lf 1153051256106778632)) (node (lf 12685107355) (lf 139104396091597) (lf 9298240000213807661152) (lf 999895884635029530)))) (node (node (node (node (lf 1335429) (lf 1062970468674011162) (lf 1335429) (lf 1335429)) (lf 12819325087) (lf 8657969263) (lf 806232303356608520)) (node (node (lf 2080579607) (lf 1153043562209738846) (lf 2080579607) (lf 2080579607)) (lf 6375989263) (lf 139104127525053) (lf 16577331280)) (node (lf 123708011454623) (lf 14832853147) (lf 3277083) (lf 5903651732698609958920)) (node (lf 1080969475564880016) (lf 134156258156770) (lf 1144037460319125600) (lf 103365905334286))) (node (node (node (lf 10134610055) (lf 999902482107449376) (lf 10134610055) (lf 10134610055)) (lf 141300197695665) (lf 2023651) (lf 806232303759261710)) (node (node (lf 1515673) (lf 1071977670210601052) (lf 1515673) (lf 1515673)) (lf 14698602707) (lf 2105473) (lf 16577429584)) (node (lf 15503532199) (lf 1008927827197329612) (lf 3195211) (lf 8781370829800298774536)) (node (lf 93696104730989123072213014) (lf 8121016393) (lf 9298167911833444024360) (lf 8117450176030667472910))) (node (node (node (lf 1171471) (lf 1062970469076664352) (lf 1171471) (lf 1171471)) (lf 126458200178888) (lf 974935) (lf 96767358427162)) (node (node (lf 52229017165851) (lf 9445732872617296904260) (lf 52229017165851) (lf 52229017165851)) (lf 1761367) (lf 70926621089857) (lf 135805525327940)) (node (lf 15704899746) (lf 53332690051153) (lf 3359079) (lf 8117450172732132589576)) (node (lf 3825541145) (lf 13282196226605524254760) (lf 9372081002112122585152) (lf 846764701210902554))) (node (node (node (lf 96766755192968) (lf 107763951337540) (lf 96766755192968) (lf 96766755192968)) (lf 1695949) (lf 16846119099) (lf 1112496870838009888)) (node (node (lf 122606218043535) (lf 1153051261878141022) (lf 122606218043535) (lf 122606218043535)) (lf 16711852185) (lf 3326211) (lf 1071977664975962163)) (node (lf 12819226767) (lf 17248821469) (lf 1116985076229275688) (lf 846761401870663694)) (node (lf 16845889723) (lf 1135037413930598604) (lf 8855473108646722584676) (lf 103364428431386)))) (node (node (node (node (lf 89070240841860) (lf 1153051257314738202) (lf 89070240841860) (lf 89070240841860)) (lf 17114325151) (lf 141303419363565) (lf 1112496869227397128)) (node (node (lf 7895918115861830975622) (lf 990899682778251332) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1695887) (lf 70927023726687) (lf 135804451422300)) (node (lf 1008894837821472912) (lf 14698569883) (lf 3440943) (lf 693629114774667272)) (node (lf 483379) (lf 1892455) (lf 1144046256412147824) (lf 999895883829723150))) (node (node (node (lf 1368199) (lf 882793493264105504) (lf 1368199) (lf 1368199)) (lf 565315) (lf 8121131061) (lf 1112496869630050318)) (node (node (lf 2080595987) (lf 1153043563015045214) (lf 2080595987) (lf 2080595987)) (lf 14832804051) (lf 70927023841345) (lf 122058408616030)) (node (lf 15503581351) (lf 1135030266232471756) (lf 3178833) (lf 990888684172312584)) (node (lf 1515671) (lf 7584129097) (lf 9150620980841263448104) (lf 990869989521752078))) (node (node (node (lf 96217938927759) (lf 8781650066171335786528) (lf 96217938927759) (lf 96217938927759)) (lf 126458200178822) (lf 2023639) (lf 84667764465690)) (node (node (lf 86441664369572614550798358) (lf 999920069864292432) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1761431) (lf 141304359002305) (lf 120958292295760)) (node (lf 1433647) (lf 53332689952801) (lf 3506547) (lf 1071931485487497224)) (node (lf 12416622745) (lf 15906726115) (lf 8855464086054305038408) (lf 8191075029336124031002))) (node (node (node (lf 1269907) (lf 1071964475265761348) (lf 1269907) (lf 1269907)) (lf 1925327) (lf 139105067180253) (lf 999887084515123232)) (node (lf 8191210140627843104918) (lf 1117015867253227720) (lf 3227913) (lf 1071978764487606323)) (node (lf 8781505959783715618958) (lf 1153045214564941984) (lf 1116998270368809024) (lf 1062934183984447502)) (node (lf 139100906021045) (lf 110621361578709332567834702) (lf 9298276037806919712880) (lf 1153024869035671578)))) (node (node (node (node (lf 1105927) (lf 990888685782925344) (lf 1105927) (lf 1105927)) (lf 141300197744801) (lf 132507124990128) (lf 990866690986631176)) (node (node (lf 10268893321) (lf 1153029269363884100) (lf 10268893321) (lf 10268893321)) (lf 12396716473473078771784) (lf 141304358756543) (lf 15839158448)) (node (lf 1368227) (lf 6510321755) (lf 3424567) (lf 9445426594857286320136)) (node (lf 1532083) (lf 16040911015) (lf 8855446045267516456984) (lf 882808890587643918))) (node (node (node (lf 1188989886728839174) (lf 8781532972581023940640) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 1459221260487139394) (lf 16980549861) (lf 990869989521514510)) (node (node (lf 119857371898002) (lf 990899676335702084) (lf 119857371898002) (lf 119857371898002)) (lf 14832804037) (lf 70927023743073) (lf 140750105870387)) (node (lf 97318121824393) (lf 105785658228184424664121374) (lf 3293521) (lf 1153018270757945352)) (node (lf 1564823) (lf 6778593321) (lf 9150593972437638709312) (lf 8781641049076476379150))) (node (node (node (lf 927837190414786694) (lf 9445804910420125663264) (lf 927837190414786694) (lf 927837190414786694)) (lf 4899512329) (lf 1153058410315284664) (lf 129754385825818)) (node (node (lf 122606352326811) (lf 129757271015504) (lf 122606352326811) (lf 122606352326811)) (lf 16711868629) (lf 9482770506747171569856) (lf 135804584968272)) (node (lf 12819243183) (lf 70925010313249) (lf 3187075) (lf 9445723832432693313544)) (node (lf 16711622825) (lf 1925347) (lf 9150666034429723279432) (lf 103365905432602))) (node (node (node (lf 12147957907) (lf 130853695766608) (lf 12147957907) (lf 12147957907)) (lf 15906480325) (lf 141304224719069) (lf 1071944679626792992)) (node (lf 1318945) (lf 1117015867118911640) (lf 3244303) (lf 5903597689503081414664)) (node (lf 132504104607919) (lf 15772475619) (lf 1026930675867746376) (lf 846764700405596174)) (node (lf 138551150198964) (lf 132507192058031) (lf 135799215906830) (lf 1062957274534281242))))) (node (node (node (node (node (lf 1161964990027153414) (lf 129752707498010) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 12953575583) (lf 9372026984762365821102) (lf 806229004821676040)) (node (node (lf 954862087250788484) (lf 1153042462698111068) (lf 954862087250788484) (lf 954862087250788484)) (lf 7449747535) (lf 139104664527069) (lf 135802840809540)) (node (lf 88521357598865) (lf 14967087323) (lf 3490073) (lf 8117206978352254140424)) (node (lf 864788446912512144) (lf 827461) (lf 1135023663994601556) (lf 1062937482519379982))) (node (node (node (lf 10134560903) (lf 882808891795603488) (lf 10134560903) (lf 10134560903)) (lf 141300197728433) (lf 2056437) (lf 1071931485487259656)) (node (node (lf 1319065) (lf 140750105870416) (lf 1319065) (lf 1319065)) (lf 5839167571) (lf 9445881521099733975230) (lf 140749300564019)) (node (lf 3154452519) (lf 139103053766869) (lf 3293509) (lf 8117288043145546956808)) (node (lf 12685090997) (lf 8121098343) (lf 8486403086197690269736) (lf 1071960074937548814))) (node (node (node (lf 7379454317793297612932) (lf 1071944679627030560) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1026937276696404100) (lf 16443416757) (lf 720660606197432346)) (node (node (lf 761889) (lf 8781641078763290329156) (lf 761889) (lf 761889)) (lf 2007253) (lf 70926889525345) (lf 129755525972019)) (node (lf 101166882300040) (lf 9371954918371161194654) (lf 3277151) (lf 129754989658120)) (node (lf 3825639449) (lf 13282160192310947151912) (lf 9372026958916594040896) (lf 1153051256509431822))) (node (node (node (lf 97317584773263) (lf 15839232176) (lf 97317584773263) (lf 97317584773263)) (lf 13490495625) (lf 17114816747) (lf 135801498501152)) (node (node (lf 105014032031887) (lf 1071986468451106908) (lf 105014032031887) (lf 105014032031887)) (lf 15101239497) (lf 3195139) (lf 140754065293392)) (node (lf 131404458762415) (lf 17248821471) (lf 756691608480841758) (lf 9445804897225986129928)) (node (lf 16845873339) (lf 1135039063399416036) (lf 9372026976508780085344) (lf 129754184499226)))) (node (node (node (node (lf 1204359) (lf 8781641055673546145818) (lf 1204359) (lf 1204359)) (lf 17114325179) (lf 7584211025) (lf 96766150467592)) (node (node (lf 10671562903) (lf 130857722839150) (lf 10671562903) (lf 10671562903)) (lf 7449731087) (lf 9445872513900345131228) (lf 120958090969139)) (node (lf 106113677861009) (lf 14967070931) (lf 3440927) (lf 792718205939564552)) (node (lf 1080969475564830864) (lf 129757741859012) (lf 1080989264559079524) (lf 882802293517877262))) (node (node (node (lf 11208351879) (lf 129754989854752) (lf 11208351879) (lf 11208351879)) (lf 141300197695649) (lf 2056419) (lf 96766553120782)) (node (node (lf 10805780617) (lf 1153042463503417436) (lf 10805780617) (lf 10805780617)) (lf 981902380739747986) (lf 70927023841401) (lf 120958896275507)) (node (lf 11745419427) (lf 1135030266232520916) (lf 3244363) (lf 103365905285128)) (node (lf 1515699) (lf 8121016361) (lf 8855464068462118993960) (lf 8191237152325639897102))) (node (node (node (lf 1216014782356905990) (lf 8781641058972081029152) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 117661570236550) (lf 2040055) (lf 98418103107610)) (node (node (lf 52229017165839) (lf 1071986466840494148) (lf 52229017165839) (lf 52229017165839)) (lf 1761491) (lf 70926620958785) (lf 1071964470836232243)) (node (lf 15704998062) (lf 70925010329693) (lf 3309929) (lf 1062957273326321672)) (node (lf 8120639513) (lf 1925227) (lf 8855446071655795523656) (lf 7231844337501482516506))) (node (node (node (lf 96767761850510) (lf 990899681972944964) (lf 96767761850510) (lf 96767761850510)) (lf 1794253) (lf 2072701) (lf 87966299349024)) (node (node (lf 122608365592719) (lf 9445804944504986124382) (lf 122608365592719) (lf 122608365592719)) (lf 15101141145) (lf 3514795) (lf 1112519964609069148)) (node (lf 16040452239) (lf 15101304993) (lf 1134999474738790440) (lf 7231817309306648477710)) (node (lf 16845856923) (lf 1135039063399366860) (lf 9150621013826612281444) (lf 990895282450038810)))) (node (node (node (node (lf 1122437) (lf 103365905481760) (lf 1122437) (lf 1122437)) (lf 1581121) (lf 132507192107185) (lf 74772159815688)) (node (node (lf 1253401) (lf 999906882033008708) (lf 1253401) (lf 1253401)) (lf 16040845519) (lf 141304358985967) (lf 122057602613299)) (node (lf 1008911880453079192) (lf 16846119067) (lf 3506479) (lf 8117261021547782684680)) (node (lf 417827) (lf 13208400242012121219110) (lf 1135043455203901560) (lf 129754184400910))) (node (node (node (lf 1122313) (lf 8117450185926272122912) (lf 1122313) (lf 1122313)) (lf 1613893) (lf 16980582645) (lf 78070694699022)) (node (node (lf 10404369013426501148690) (lf 130857722937454) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 14295916741) (lf 70927023808625) (lf 122058408124510)) (node (lf 1384489) (lf 1826911) (lf 3211601) (lf 999895883427069960)) (node (lf 1564851) (lf 7584129065) (lf 9150666016837537234984) (lf 129751902191630))) (node (node (node (lf 113810124972175) (lf 9445732852826087604256) (lf 113810124972175) (lf 113810124972175)) (lf 1646665) (lf 13872528070710259515448) (lf 135800021450778)) (node (node (lf 88521357615255) (lf 129757136781392) (lf 88521357615255) (lf 88521357615255)) (lf 14967038163) (lf 141304224751809) (lf 135804450734160)) (node (lf 1360147564766552102) (lf 70925010329633) (lf 3252619) (lf 8191345235418162102280)) (node (lf 16711622837) (lf 16846266603) (lf 9150611991234194735176) (lf 1062937483324686362))) (node (node (node (lf 1728659) (lf 1153029268558577732) (lf 1728659) (lf 1728659)) (lf 1925339) (lf 139105067180221) (lf 129753109913632)) (node (lf 8191210140627843104910) (lf 1008923978503880856) (lf 3326217) (lf 130857722298419)) (node (lf 97318524493969) (lf 15504023779) (lf 1135012668878323776) (lf 8781343811501069385742)) (node (lf 139101174472885) (lf 110621361578709332567638062) (lf 9372063014101892137072) (lf 882790194729222170)))) (node (node (node (node (lf 1006706695) (lf 999895885037682720) (lf 1006706695) (lf 1006706695)) (lf 106115557171377) (lf 140753663541424) (lf 1112510063367127048)) (node (node (lf 1253527) (lf 120958896275536) (lf 1253527) (lf 1253527)) (lf 1513262256791076936) (lf 140204578824415) (lf 15839133815)) (node (lf 1859747) (lf 6510321749) (lf 3350935) (lf 792721504474497032)) (node (lf 1466531) (lf 1108016365720846502) (lf 8264925063722461151272) (lf 103363623125006))) (node (node (node (lf 1188989886728962057) (lf 9445615759235775758368) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 125908377215173) (lf 16980549845) (lf 999877188910473230)) (node (node (lf 119859250970779) (lf 129755526070340) (lf 119859250970779) (lf 119859250970779)) (lf 16443482325) (lf 70927023743041) (lf 140750106288256)) (node (lf 101716705222793) (lf 105785658228184424395685918) (lf 3342673) (lf 882808890184990728)) (node (lf 2023615) (lf 8121098313) (lf 9298167925027583557696) (lf 9445723835731228196878))) (node (node (node (lf 927837191354318991) (lf 107764757430340) (lf 927837191354318991) (lf 927837191354318991)) (lf 5436416009) (lf 17114833147) (lf 1071941381091909658)) (node (node (lf 88521357582479) (lf 1153043558988234832) (lf 88521357582479) (lf 88521357582479)) (lf 14430150809) (lf 9482770506746634698944) (lf 15839158352)) (node (lf 11879702671) (lf 70925010214945) (lf 3219847) (lf 8781650052977196253192)) (node (lf 16711622809) (lf 2056427) (lf 9372026963314640552008) (lf 882802294323183642))) (node (node (node (lf 12147957893) (lf 140749300564048) (lf 12147957893) (lf 12147957893)) (lf 15906611405) (lf 141304224719037) (lf 1071955128343183392)) (node (lf 2214846489) (lf 1794139) (lf 3260687) (lf 792711608869699592)) (node (lf 132503030849681) (lf 15504007331) (lf 1080973871396290632) (lf 7231844330904412749838)) (node (lf 138551351550132) (lf 131407411994799) (lf 16576544819) (lf 8781532969282489057306))))) (node (node (node (node (node (lf 1106053) (lf 1071941381092147226) (lf 1106053) (lf 1106053)) (lf 17114341567) (lf 9372022478413690945710) (lf 1112473779482869768)) (node (node (lf 116560313335940) (lf 129757271687262) (lf 116560313335940) (lf 116560313335940)) (lf 5436465167) (lf 139104664527037) (lf 11811815475)) (node (lf 106113677910161) (lf 14832853203) (lf 3162395) (lf 8190993954647226564616)) (node (lf 1080969475564880040) (lf 130307497681093) (lf 1080987065535823968) (lf 8781370833098833657870))) (node (node (node (lf 11208302727) (lf 103364831084576) (lf 11208302727) (lf 11208302727)) (lf 141300197728417) (lf 2007267) (lf 693632411363393550)) (node (node (lf 12416393353) (lf 999920076172542044) (lf 12416393353) (lf 12416393353)) (lf 14430150867) (lf 9445881518900173848766) (lf 12617121843)) (node (lf 11342766243) (lf 139103053717709) (lf 3342661) (lf 8191075019440519381000)) (node (lf 16443220149) (lf 7584145481) (lf 8855337967672552390696) (lf 1153024868230365198))) (node (node (node (lf 7379454317793767399558) (lf 1153009474127659040) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1026937276964839556) (lf 991351) (lf 806232304564568090)) (node (node (lf 1302559) (lf 1062971571004227652) (lf 1302559) (lf 1302559)) (lf 14832804037) (lf 70926889525313) (lf 129755526881348)) (node (lf 12550791331) (lf 9371954918370892693662) (lf 3318163) (lf 1071960074534895624)) (node (lf 8120639541) (lf 13282196221107966115880) (lf 9298276011418640646208) (lf 9445804900524521013262))) (node (node (node (lf 97317584773257) (lf 130854501613678) (lf 97317584773257) (lf 97317584773257)) (lf 876635) (lf 17114816731) (lf 103364830847008)) (node (node (lf 122606218076303) (lf 9445804943405474496604) (lf 122606218076303) (lf 122606218076303)) (lf 16711950549) (lf 3227907) (lf 129757137494108)) (node (lf 131403519221903) (lf 15101321377) (lf 1008893187614048286) (lf 5903651735997144842254)) (node (lf 138001394393243) (lf 1080994218402152652) (lf 9298276029010826690656) (lf 1153018271965904922)))) (node (node (node (node (lf 1335431) (lf 9445723842328297963546) (lf 1335431) (lf 1335431)) (lf 12819226783) (lf 70926084202577) (lf 135801498304520)) (node (node (lf 10671546515) (lf 140753327489152) (lf 10671546515) (lf 10671546515)) (lf 1827023) (lf 9445872513900345000124) (lf 120958292983900)) (node (lf 123705863905425) (lf 16846151899) (lf 3490079) (lf 846761401468010504)) (node (lf 1466419) (lf 134155788370116) (lf 1117024658647875696) (lf 96766553358350))) (node (node (node (lf 1171591) (lf 1071960076145508384) (lf 1171591) (lf 1171591)) (lf 141300197630113) (lf 1859795) (lf 135801498353678)) (node (node (lf 12416458905) (lf 129757271785566) (lf 12416458905) (lf 12416458905)) (lf 1744981) (lf 70927023841393) (lf 120958896988252)) (node (lf 15503515811) (lf 1135030266232520908) (lf 3260747) (lf 882802293115224072)) (node (lf 1564857) (lf 6912811049) (lf 9150611973642008690728) (lf 1062957273728974862))) (node (node (node (lf 1216014783430647814) (lf 9445723845626832846880) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 126457663258758) (lf 2089207) (lf 96767358984218)) (node (node (lf 52228882915343) (lf 1153051260133310532) (lf 52228882915343) (lf 52228882915343)) (lf 1827031) (lf 70926084087873) (lf 1112519962998456388)) (node (lf 15704998050) (lf 53332690051105) (lf 3285391) (lf 990866690986868744)) (node (lf 12953526453) (lf 8255299691) (lf 9298167929425630068808) (lf 720660608143589402))) (node (node (node (lf 96767761850504) (lf 999906881227702340) (lf 96767761850504) (lf 96767761850504)) (lf 1925325) (lf 141304224768237) (lf 135800424103968)) (node (node (lf 7010483411371519295630) (lf 1153052362329292910) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 16711950489) (lf 3178761) (lf 129757271015475)) (node (lf 131403384938639) (lf 141302345474209) (lf 1144006673993547816) (lf 693632413309550606)) (node (lf 9224227824150620029082) (lf 1957999) (lf 9150666049822886068324) (lf 999902481704796186)))) (node (node (node (node (lf 13221568645) (lf 882802294725836832) (lf 13221568645) (lf 13221568645)) (lf 106115691421857) (lf 141303419363505) (lf 98415418146824)) (node (node (lf 1261038684137005078) (lf 129755526955076) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 14966972559) (lf 141304358887647) (lf 135804585640030)) (node (lf 1008911880453030032) (lf 9224371956933029675162) (lf 3391797) (lf 1062934183581794312)) (node (lf 417811) (lf 16040911075) (lf 1144050654458658936) (lf 1071953477867782158))) (node (node (node (lf 1188972293469052934) (lf 8191237162221244547104) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 1459212463588810818) (lf 16712114405) (lf 98415820800014)) (node (node (lf 120409073901723) (lf 140753327587456) (lf 120409073901723) (lf 120409073901723)) (lf 14832804051) (lf 70927023808609) (lf 135804585738334)) (node (lf 2751782921) (lf 105785658228184424664186958) (lf 3244369) (lf 129754184351752)) (node (lf 1466519) (lf 8121000009) (lf 8265042167208377647162) (lf 8191345238716696985614))) (node (node (node (lf 783713206245908614) (lf 1071986464424575008) (lf 783713206245908614) (lf 783713206245908614)) (lf 5436416069) (lf 17249018101) (lf 990876586591281178)) (node (node (lf 88521357615247) (lf 1071977664975962192) (lf 88521357615247) (lf 88521357615247)) (lf 15101255893) (lf 141304224686273) (lf 122052099571763)) (node (lf 11142328850567594819598) (lf 70925010313297) (lf 3449251) (lf 1062970467466051592)) (node (lf 12953526441) (lf 1941739) (lf 8855473093253559795784) (lf 8781370839695903424538))) (node (node (node (lf 10403111059) (lf 120958090969168) (lf 10403111059) (lf 10403111059)) (lf 128657491869900) (lf 139105067049149) (lf 129754385874976)) (node (lf 8191210140627843072142) (lf 1117015867253227672) (lf 3162383) (lf 1153052355081388083)) (node (lf 132503030849705) (lf 15772459235) (lf 1144019868133081152) (lf 9445426598155821203470)) (node (lf 105565801365684) (lf 110621361578709332299202606) (lf 9372081028500401651824) (lf 8117450182627737239578)))) (node (node (node (node (lf 1543577607) (lf 129754184548384) (lf 1543577607) (lf 1543577607)) (lf 106115557171361) (lf 140753663525040) (lf 999873890375589896)) (node (node (lf 10805780631) (lf 122058407919696) (lf 10805780631) (lf 10805780631)) (lf 1513271052884099144) (lf 140203773386943) (lf 16577822896)) (node (lf 335907) (lf 8389402717) (lf 3178821) (lf 846764700002942984)) (node (lf 1466515) (lf 7584145509) (lf 8265006128515753967656) (lf 990895281644732430))) (node (node (node (lf 6198790635083801870468) (lf 990879885126402080) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1026937276964864197) (lf 16980549813) (lf 129754385727502)) (node (node (lf 119859250946194) (lf 1071964470836330564) (lf 119859250946194) (lf 119859250946194)) (lf 1810645) (lf 70927023611969) (lf 140750105870455)) (node (lf 101166882300070) (lf 140202699612319) (lf 3490133) (lf 103363220471816)) (node (lf 1368215) (lf 8121098281) (lf 9371954901322555981888) (lf 1062971567380348942))) (node (node (node (lf 927837191354310790) (lf 12617908304) (lf 927837191354310790) (lf 927837191354310790)) (lf 1646789) (lf 16980599019) (lf 96767761080352)) (node (node (lf 105014166282383) (lf 1062971572614840412) (lf 105014166282383) (lf 105014166282383)) (lf 15101255881) (lf 9482770504547611443392) (lf 16577822800)) (node (lf 16040468655) (lf 15101321437) (lf 3416479) (lf 9445732839631948070920)) (node (lf 12819341499) (lf 139104396091627) (lf 9298194964217533874272) (lf 96767358664730))) (node (node (node (lf 98966248243332) (lf 999920075367235676) (lf 98966248243332) (lf 98966248243332)) (lf 129757137707204) (lf 141304224653533) (lf 12617908275)) (node (lf 6509830175) (lf 6376104027) (lf 3326223) (lf 846754804398145544)) (node (lf 132504104607913) (lf 1876069) (lf 1117002668415320136) (lf 720654011073822734)) (node (lf 4362592303) (lf 140203773452463) (lf 135804450734131) (lf 9445615755937240875034))))) (node (node (node (node (node (lf 1204357) (lf 8191345245313766752282) (lf 1204357) (lf 1204357)) (lf 12819325103) (lf 1974385) (lf 720650710592782344)) (node (node (lf 116560313385092) (lf 1071978768916922462) (lf 116560313385092) (lf 116560313385092)) (lf 7449862223) (lf 139104664395965) (lf 12013928528)) (node (lf 123705863954577) (lf 16846135515) (lf 3244315) (lf 1062927586511929352)) (node (lf 1080961229026295952) (lf 134706081079493) (lf 1135030261064368224) (lf 9445453619753585475598))) (node (node (node (lf 1122439) (lf 990895282852692000) (lf 1122439) (lf 1122439)) (lf 106115288670369) (lf 2007251) (lf 720654009127665678)) (node (node (lf 1253513) (lf 129757137567836) (lf 1253513) (lf 1253513)) (lf 14295916691) (lf 9408965512754617893054) (lf 12617932880)) (node (lf 11745435815) (lf 9298167940976811344076) (lf 3162443) (lf 1062937482116726792)) (node (lf 1098981675520925874) (lf 7584145449) (lf 9150485872852442087464) (lf 882783597659455502))) (node (node (node (lf 7379454317793767399556) (lf 8191345248612301635616) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 15503909065) (lf 974951) (lf 1112477079225761818)) (node (node (lf 18144022454287) (lf 8781650085962545086532) (lf 18144022454287) (lf 18144022454287)) (lf 16443482325) (lf 70926621089889) (lf 129755526389828)) (node (lf 12483674274) (lf 1843297) (lf 3514795) (lf 1153024867827712008)) (node (lf 4362543129) (lf 13282196226605658472488) (lf 9372062987713613070400) (lf 792721505682456602))) (node (node (node (lf 87970662170760) (lf 140750106263680) (lf 87970662170760) (lf 87970662170760)) (lf 1486246157188972610) (lf 17114816699) (lf 882803943993278496)) (node (node (lf 122608365592731) (lf 1071986468585324638) (lf 122608365592731) (lf 122608365592731)) (lf 16711852233) (lf 3318163) (lf 135805525524572)) (node (lf 11745419407) (lf 141302345490593) (lf 900812294115098664) (lf 792718206342217742)) (node (lf 12819325083) (lf 1135039063399416012) (lf 9372063005305799114848) (lf 882808891392950298)))) (node (node (node (node (lf 1335443) (lf 1062971568185655322) (lf 1335443) (lf 1335443)) (lf 17114325167) (lf 8657969233) (lf 103363220234248)) (node (node (lf 14429708439) (lf 107764756643908) (lf 14429708439) (lf 14429708439)) (lf 1958095) (lf 2089087) (lf 120958091190364)) (node (lf 864779649745617040) (lf 14967070875) (lf 3309861) (lf 7231817306008113594376)) (node (lf 434227) (lf 134156258156740) (lf 1135039057157390448) (lf 990888684574965774))) (node (node (node (lf 1237127) (lf 1153024869438324768) (lf 1237127) (lf 1237127)) (lf 9445602264933595545776) (lf 9224480056518695862450) (lf 103363622887438)) (node (node (lf 1269787) (lf 1071978769722228830) (lf 1269787) (lf 1269787)) (lf 1531287651155091538) (lf 70927023841377) (lf 122058407919667)) (node (lf 11745419399) (lf 1135028616763703500) (lf 3342667) (lf 96766150705160)) (node (lf 1515687) (lf 8121098341) (lf 8855473075661373751336) (lf 8781532962685419290638))) (node (node (node (lf 1216014783430770703) (lf 1062971568588308512) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 126458200129670) (lf 2023655) (lf 103364428193818)) (node (node (lf 52228882882575) (lf 9445804930211334963268) (lf 52228882882575) (lf 52228882882575)) (lf 14967038103) (lf 141304359002361) (lf 120952453726259)) (node (lf 128655344124066) (lf 70925010329681) (lf 3309935) (lf 129751499538440)) (node (lf 12416622761) (lf 16040960235) (lf 8486529204579442917448) (lf 8117288053041151606810))) (node (node (node (lf 1237139) (lf 129755526856772) (lf 1237139) (lf 1237139)) (lf 1794255) (lf 141304224768189) (lf 990879885126164512)) (node (lf 8191075032088930599054) (lf 16711753881) (lf 3211529) (lf 129757271220318)) (node (lf 131404458745999) (lf 17248821409) (lf 1080969473349779520) (lf 8191048001141289992206)) (node (lf 139101174472891) (lf 62129856929839) (lf 9150666050922397696102) (lf 129754989805594)))) (node (node (node (node (lf 1613957) (lf 96767761317920) (lf 1613957) (lf 1613957)) (lf 106115691323553) (lf 141303419347121) (lf 135798813491208)) (node (node (lf 10805780631) (lf 1071964476071067716) (lf 10805780631) (lf 10805780631)) (lf 16040714383) (lf 141304358887615) (lf 15839133747)) (node (lf 1335331) (lf 1810525) (lf 3359031) (lf 8781343808202534502408)) (node (lf 1482931) (lf 15504007335) (lf 1144052853481914492) (lf 1153018271160598542))) (node (node (node (lf 1188989885655097350) (lf 1062957274936934432) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 1459221259681833026) (lf 16712114357) (lf 135799216144398)) (node (node (lf 102265185853586) (lf 1153052359108067438) (lf 102265185853586) (lf 102265185853586)) (lf 14295916741) (lf 70927023808577) (lf 130854501072947)) (node (lf 335881) (lf 105784551419033653416149022) (lf 3260753) (lf 1071953477465128968)) (node (lf 1564839) (lf 8120999977) (lf 8855446067257749012544) (lf 1062970467868704782))) (node (node (node (lf 927828394321764486) (lf 1153051257717391392) (lf 927828394321764486) (lf 927828394321764486)) (lf 44535120437257) (lf 17249018041) (lf 999883785980239898)) (node (node (lf 105014166282395) (lf 1153042459476590672) (lf 105014166282395) (lf 105014166282395)) (lf 14430150857) (lf 9482770506747171700928) (lf 122057803939920)) (node (lf 11879702695) (lf 53332555735073) (lf 3506553) (lf 8781641045777941495816)) (node (lf 12416524441) (lf 1958123) (lf 9150620998433449492552) (lf 9445453626350655242266))) (node (node (node (lf 14161240211) (lf 15839133776) (lf 14161240211) (lf 14161240211)) (lf 14832738501) (lf 141304224719085) (lf 129753110470688)) (node (lf 8191210140077751713934) (lf 1117015867253129368) (lf 3211535) (lf 5682236760618164142088)) (node (lf 106114751783057) (lf 15369789603) (lf 1008916277358231624) (lf 792721504877150222)) (node (lf 138551351550138) (lf 140203907735783) (lf 9372081032898448162936) (lf 8191237158922709663770)))) (node (node (node (node (lf 2617319431) (lf 1071953479075741728) (lf 2617319431) (lf 2617319431)) (lf 141300197728441) (lf 958563) (lf 129754385678344)) (node (node (lf 10805780617) (lf 15839232080) (lf 10805780617) (lf 10805780617)) (lf 1513271053890756686) (lf 9445881521099734106334) (lf 130853695766579)) (node (lf 827433) (lf 8389369941) (lf 3195205) (lf 7231844327605877866504)) (node (lf 1482805) (lf 8121016421) (lf 8265042157312772997160) (lf 999902480899489806))) (node (node (node (lf 7379382255801213173892) (lf 999887084515360800) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 954875284611965060) (lf 16443547861) (lf 135805524885518)) (node (node (lf 270363) (lf 8191345268403510935620) (lf 270363) (lf 270363)) (lf 16443416773) (lf 70926889590897) (lf 140754065784960)) (node (lf 96768366002312) (lf 9371954918371161194702) (lf 3195229) (lf 990895281242079240)) (node (lf 2023575) (lf 7583899689) (lf 9150666030031676768320) (lf 8781650056275731136526))) (node (node (node (lf 88520417992841) (lf 120958896963676) (lf 88520417992841) (lf 88520417992841)) (lf 13490495625) (lf 16980599003) (lf 98418103156768)) (node (node (lf 122606352326799) (lf 8781650099156684619868) (lf 122606352326799) (lf 122606352326799)) (lf 14430052505) (lf 9482761497348356702400) (lf 130849266335795)) (node (lf 97318524477583) (lf 141302345490653) (lf 3383707) (lf 1071986462813962248)) (node (lf 105016045559963) (lf 139104127639781) (lf 9150666047623862812768) (lf 990888685380272154))) (node (node (node (lf 116558434287748) (lf 129757137469532) (lf 116558434287748) (lf 116558434287748)) (lf 1695823) (lf 141304224653501) (lf 12617932976)) (node (lf 4362346521) (lf 8255168603) (lf 3375385) (lf 7231763262812585050120)) (node (lf 132503030800529) (lf 6778806341) (lf 1008922874427998292) (lf 8117288046444081840142)) (node (lf 4228243487) (lf 9372026984762366017742) (lf 135805658841139) (lf 990876586591518746))))))
set_option maxRecDepth 524288 in
private def p17023 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa244cb49c58f36279439e89f1113e09ec35386a904b227124f8c73d113e09ec00d86a70d5213bc4e2c88f06d6266c15c8331060e0c1411e8483138927be1e78998810f021c003808093db0a2c2a8815113d70f540a449e584a6097444789e50f3627a64cf885c93cf00b414880630a4201640af8345044e02b408a49e58e7a278e00d84ef826e271c277803887bf035402e423b84f20e141c3823b12fe0cbc1ef827493c303343f449df862210ba4e8c48313a1250600b894093af090411f89d704e9245e0098916937f00544df49dd827200f223bc477085d276e1c1823693b3019400a80ab137d275e1868385057d129e22d84a693ab082c23384a693a70dcc1cd49d192fe09d24e7c05700520702122c2c1048927361e7841307c9272e1488058857f0acc15f842e93930b4404849c78706096411b48f1823e08da020c01504be009c4df8241047e01041c288f105b6093a103c20712e510ee13c838707d210ec12249c5870a10ba4e1c279138300541608986937f097c013803e937b11a40f649bb89ea012a4dcc36b065926de05c87e891f30a4c47c49b5858208fa4d9c23f087e0e224d8c2cd049126be1298922935b13bc11b49ab815601124d4c3b1076600e24d3c06302b600b402a49a5886a0dcc1c44985802a009c12f804092ef110c0d34971842e261249bc02d126d245613b801712e1156e00d804a8ab3025c05081c08aab0a3c125455380c6059414b805a8aa3006c026454782d600b41d04541852200b402e453d80e201fa09cc13902760702290c2910a41146e146851a8a5b0a5c4b44521805a015a28dc30312290f0e11883c288a70a5c4bb4447851a14821c9c447072508d61188234847308c411c4237846208da222c44508a50e761cf839c835315540d444e98a3613a227ec51b09f914662ad85188007156c001452b8a8e14f2272c55309c9138e2ac84e289c3156427045298ab21502210c5510841099e29682668a4f14ac13345198a52099a271c52704cd06a628c81a88007138c00144e989d2000a272c4e500051386270800293470054120490f889a243a483c44f120d127e226849e894f113425344a1889a1282252c44d094923c622788f08737113c1cd49a1855a0ca24cfc0630a9b00b414888f68a8715342a1499d80ca009c04f801304c200fa277c51f09dd266e1b5890a93330a3c13a497f860e25fa4cbc0cd0095265612e89229327034c0e04991818a25524c7c28d12292636031836b084a028c15e822702220d14015815f00b2262e134826f0651153e0af81c08a8b15142a743f389220fca498c29506060d844984947852e251a4c4c01504ee0ae44c3c263047d26161138022930713bc27b84f3806e012c0498025818a0442011c023004a0702023c51b09e501160228005008d26061eb815d029125fe182842e92cb0f644b2497d838200ac0b3805c8fd725f405f80c30fd525f641380c10f9123ce0cc88f292f703544aa446588ca128a4bcc169038125de24b816f080507b60cc820903d925d60b583a092e706640f6495b86c20c0c4ad496982d60f5c4b4450d8a8e14324b8c2c50489253e072894e92df0ab4197496d8422128a4b5c3db07b210ba494c303125125a60a7800d00b9259e00a8263048102ee18780ba92cb046c0a74963892a100a485c277121525860cf809300f9257e1eb814a8a7f156c29f495d87ae100a4adc2bd065125661eb827492af0084036495580e20dea4a9c02100be015a4a8c3d7029d253e038894d861e02e24a5c0eb041e01721e1c3c3046d2526031894782ca01624a2c1e1017514262a6850888f70054021446f88de11ec2174943804e097c12642f788ae0bda4a0c0a3058201fa49fc0a3127b0b04038801700fd086610c822b038124ee0ce819b002124e600b8010926f05ac02e493582d60162499c07101aa02e2498c0df0681248e00b82771245240613d8900868b036c06e81c086870d1413783428a931134105854889471134251492f802a098c121492d81822062495c1b1035a03da494c3610659249e0de81b701ed14be2978266924b147c29944f18aa613c222cc0c30fbd076622581d908b1147e2ad851e92470ae411f49218a821564298491f814e00fa48ec17f00d5246e06087088abb15740d049198896116248bc0ab007d10ce2258432922b0b341a045578156044a275c44b03b210ca0d0c18f034106e6226845b093d03ce275855681db084407640ef81de06e4079455f889610dc0e984588abb025428085158aba14522a4c4670945145e2af85488a0702540d4851709fd10ce219845889d713ac281491383321134233842e834f065c0d34911814e010a487c45b094110961b5838f814604521bdc309017104b6227812d06f60e6a1c5c38b084a0e3a486c5bd0bc613242f345f18b7e17c425885f292170b14194490981b2152e03880b88a430b3412543c38a460f0c273c4e70a9505562a98520828705540d485110aaa146209fc13f035e050a483c13106e60e6a482c15d0801240e09b803892030f5413a48ff879e09d247ec11b085d23ee291850f8a8a143a06bc1df01ae02da47cc30f04e923de0ad805891eb075c09e45178abe145a27ac55909e914162ac85048253113c09481c091e7082c23381ec87430a5c02e439d873a0e842ec48f182520e6a477c02f04a1) (q (ReplayFast.packedGroup 6 0x1d2a176c285003613ca0c0c8bb080e060403180650f5a1d2c142801b053a14c429a84f509e2012c01b80c50126044a022caa10e9601140328a9c808b05d42b38aa10e960114176857d076e0e2c2bc4aa195421eb400d88bb068e101c150853509e2240a550ca9f02ea04dc2b34a9f80c62a76548883695370034096824c82fb009c1264175952220dc0be817f02ea10944604a99828e003c05e417582ea030444a87f9152f29f40f0807104e602f2549c28500362a4a54ac2850036096c549c29d145200e2548c0c3017e22544608a8f8ff226ee0f081fd80e226ea0a1c1fd02852a361a488ba8173088408a407580ea034c05c4a8b844a07ea544c2910a7214c42a2852906720cd406282c900ba09440a8839107e92a1e02e810700b12a1606f82cd00ba09441a181510722123c1fa4a8386922a06140829e918f0a0c14088c6946309ac5184a7f852e00b41ca824c94fb07840a54a7b85060a7253cc3cf04f628e4232827494ef095c11a49e384b2278a1eec27b04e60f741974a7581aa1482539c0df0a4129c612e844694df11fc1f14a258606111613d8a24838b071422249f7805e27da21bc087086e074c0d34a6d86060a3419f4a6b824629a60e485029457006c1428a2b006d299e007800901050abe15182ae94cb00b4148824a94c7103c1504a6184ae0a6a52fc285053526b6066855a8b4f084425245a387061eb21d3c3a70b4e0e8c2d149698036117401c4951935a095c01b40f7814603da2d8c481065516b628485368403104451d40f781ee08042d5c48109a513461ca825086470aec4bf40f786060c241918273057a0cac2408479137a134407b81b5037e25fc08d814c89a306ec10684d0877b0a1402743b9850a0a721d9c3b907650e9e1de83a70bad0efe1d283bb077e16c21ffc44f089a0ffa2d0c01b00711356004814c86470c8c269c2bd065513464a88965033625fa191c11304e609bc19184d309a213541ff896905e90ee62d083b9077e0ec42d643b98b4216cc1dc85ec8b430eec1e083b50b550ece2d083b30ba20edc2ec43b387660ef42e945a18b4a169c1d785a092d3091c17c4201860e0c24137816b040226f44af4201822608044b44a5d818a0b2419d4a5b805a111a49bc0df126d146617e82810a31296616c824a86630a142ad432b865609ac1984a5789220ce20ebc1d702810d0618780d9068129561ea814c92a70a5c4a94a5386de089408a4a51813e004c10b8221044e223c011806f13b9293e05281a300f9277603289dc949b09b41358a4b83c202f4524c00f0299291e4928234948b01c41f5c1e101790f8e1f1826d07d5290e098839a9483004449d812b038126d61c6838912e7005c12e89b4840308044b949cb805a272a51fc43d08c225cc0d681a6947b0a0414c8921066928ee1e783e688b7116c251452f819a0c04297804a94730c0c1498274946f25fc2388326946b0a0c205829c9467003c004807e944b0da45124a119422152a518c27307c928be1398328945b0ac415d88a0945728a414d49bb861202f222ec9bb09d90f461f583e508ba0f4229dc9bb0a6113f627e853a9453011c29d4a27892a0a4c181833e944b11f41934a23852a0d022a9c0df0aa52886221842e91f723ec11b4a1f861e03d250ec3cf080514be27e852e80a709bc029854a943711040d34a19815201fa185c30d0616283250bc55f05e928261608a08942b009c130844688cf13a429282368417119c10584a0942703142ad4a11841202f2507c313062228361c28387085d282e15c8a0984ba08fa503c013058a245403f8085088202940d34a0586ba0c9a501c27b07c9226e010889a93ff0c0c13d835d06520aec15889fe940310e41c44979860624022a7c0570a9e01620b6c16d02de070247bc16712f1227e07480eb0381153e106854e9137018447b482580e202f23f4c29112011e6e4f489fe8a5704dc01d408186d20c9a01ac035104a030c040402b805200ac0e04081806a2094040879b11360a4405f87e90612240444f44218a5610824ffc8a104e90206040889b006a030c41249fd802e26d613c89b493f702a41bdc09b0381020601a8049113e09ec41280bf0fd20c24038837b13d202f410482bd06520d7407a81b10136069c0404911802624424fcc07113d927de01881c093eb0a24065804a93e701c44f8c01313db0af4053807e93d309ec24182c7065d23e600d803690bb0f5c47c4035806a02ac42e489d82ae052242ec89d10b9279614480cd009d227644e803500ca004c4f2803f0016110e03e844300fd07b623081ec93cb0194022803f0276002c0d3807c93c3017c4e2c021126b0a5c49a49b7857a021a4cbc36d065925de164839104a1252614b894891430f4c1e8c3d1085d22761308034911f01f44bb807e8e7b046c1c646a9882e11f41f346a78612240201ac9e9006913be13c827483d70c4c0f580bc806b217439e879b003600d444782a984b213ba01ac73d0f36271409b889b00360aa427c84f1006a0304049893d0fd10aa639e879b13ca227c4508413051e0f3c13c801b07ca09e413a86a70d520e141c382a9000a08fc4eb82bf113a0c4c4cb42a98d4e1aa4223824b113a0aa4144842f00960c4c4f048a18036227c450828b13da012c007800d025a0314223824d113a09bc06689b685d30ba408a49978fd2) (ReplayFast.packedGroup 6 0x57453e4623818603041298231032a064c31184e109da14742988235046e0c6c52f8613023e00e2311c2530036184c303860114d618742ffc9510bbb14cc28f89da8b9b004c04f853c8007000c36f452f80e22a6c008450580e215e203ac15114f9000e00186e9050a01d428e85310a0a196c29780bf0cf114be2ff818d06d614bc3658915058a248c4c5823b0de514be35b8255046a0ab419584890de5141603883090a0a19e448486f106d6242c365852f14c227c4311452f869e14ba282c505068e0d6c297c6f5057a0cac24086b68a0b0a6c12989230d9629844f9862280eb000c3748075132a1b2a087c361065101d628280030dd21a7c0ca8191032608c4270801b0c4627cc32d80bf0cf21adc032809f044202e40878361018a1bc418080b2807f01c405e854b0412004c04f807513b9000e34f81950326000c36582310a5e138400c801b0c46029c1308013007e019406186788a5f1bcc1ea86b70bfe063429880c10a5e196c52680710ac329140f083e707ca07ac188814d087223f21e8c2611221000e0018533050a1bcc35b82790a5e0f541f3847f0dea103c1aa829e80071a7c0ca81930b9a188c00d80030182196c35b8071002e17fc0c681910de609e41ea8a4503c207ac53e843b062215840bd8a0d07a1173600b85ff031a1bcc35b80c101860f5432d867914fa01c40f080d702ae293c4c98a888a5f1a7c1428407082e0a7c1dc86f506b6096c12a86790c46276436544e9934208d2246c3071419117e1818a04886f0c24197439f81b2253215ac1dd02b2051a13fc3d503ba052a058c8a3056a09fc058874704aa226405589bf00ca219a15ac27f056a095444c42b5905e02c43a38989056909fe1cf853304fe20bc05887470d7e1aec4338065086e1e941dc8407081622dc0ae8a51031110de0588747073e14cc5468aa8873f147c1cf89db11310e7e0588747073e2624455439f81621d1c13f882f013e0e7c5508898873f02c43a380130a3e030411a87f106630ab429e427f84fe0ad606188aa84ff02c43a3801301621d1c05f89f90fe1091e149830304f623fa058caa11132096405888a2819f006c4c140b1916a2a8444c80b10a66147c11b837d14ee14c427a8331105e08c4051827f048e0dac1b288ab1162030406785190fe21e941e5893304d60fa2123c2ad065622ac18d831f0b9a10dc17a85e5048e0e7c2ee427f9542226405885330a3e29dc1568331105e028c043843d056a0dac13f42b591561234060845f08c220943f8427f9542226405885330a3e29dc1568331105e14c427a86bf0d76262c4ff88b1019e1e944f3886680f301e400840b1866220bc058801b0f4a267c43340b1816213a43f8827f0f4a0a141dc829b01820d1c455852f11620c0c203837d0d7e1aec45a827b13d20ca415a83d08a5f101c1be8aa1113208c429783cb140622d2163c9a9053909fe198882f058e09fc1408283116224dc45b42c7816213a43f8829d018222ac203837d0d7e1aec45a827b12f60ad416383d092f702c427487f1053a030445588b504f6101c14d834706fa28c419444e981620cc441784e90f4a253c4bd88b1115625461408349053513a6198882f06fa0a141dc829b080e22d4518890911620d24455811d87aa280a058caa1113208dc29280470072147427a8331105e08c435f86bb023a22c4140829b069222ac433898d0f4a02c402589910fe10476198882f023a2a54455411d954222644a882370a4a011c01c80930a3a0cc4417823106c20c0c48487f101621e9406f811100c6219a058c4f5050a012c058811d09d10cc65508899006a095c55382370a3a055406180bf09ea14d445587f1153e0c242a588b1018a039419887a4955328d445b4aa795420e0c44c4a9f85022a7a552c01b13e915ee12d857a954700b45384aa192e622d2122c279002e091254ac0c10fe229ae187890893370c244cd4987802a261a505c137152926f613b8a0a8d7b052c02e86b9816a26f2067c2890036012c067804d03fe1ae435e853509e200e45358036953f0d4414d4a9d859a0bca548c28900952a360108061128d2a2603880b694d30e3413c8388936312942a4820503ed26b60e681a7887a069a0e2c431038926ae10784a484730df4156823892e312041964945881e0ee248fc41708fe0f9a364c48907cd1b1e009891e83b310d40ec43eb86120faa361c487085d15f618489448af3078405b44f389022a2a22ec2d1073207021dbc28913590bb627a853102eb096c14e4045808a21ba0b0c02d0a722a242a2826507e1011602288bb02c205d2175c28d1361060e1668a6c82eb096c3a54161808a094c0ba8a9d00ca26aa022c8bb080e1b1c36180450f5a0a1414e85310a6a13d42788a9102c21d2c54985510246006c0258037011207fc5344161952220dc45d828502ea1b14364810980ca004c04f803d003201340a889710305011654f8a9d02c20d1c02288bb02ea101c15085310a520bac062810901aa037c0c187f9118a059406083010502232c460833906da124446642eb85d60bb408741618d8a1b241db89cb02c2057c2ac43b7822a0bb61108894808b011454e418188ba00da022c045117605d420381810aee0bb43d68181076e29cc46243b7830222ec1a78a8d119a2304116842485db0a1414e85310a6a13d427882ed1356))) (q (q (ReplayFast.packedGroup 6 0x1144016825087bb09ec1f183dd07d1190e3f5894f11490b3e1a483550eb903a624483e281230f541f24029805203a4167806f0136024231dc34906aa214a31cc44f04a1042613481088c67105c14a8165079e258a317c509153d18ae1ea815b0295189e1ea815b14f9182e0cb819903f117e60ce8199017901d61a8835b11c100fe1b781128007000c03a862b0c16000c01f86848a0b008402f8916807f00fc282837d000617e413d848912521a4c1408255091209ec11b81550a6a0a7414d8407068e1afc139832c8bf3000c01f86010bf100fe305803f091209ec001865d0c4e02fc3244627857a10da103c14d040e0522312c0e512a9184e1a88a808a0b1414305c0030cf9141622d85048c0f08d42b0c9250541141628285608c0303542e6c3d50b99141600185050bf31924060868a8a0b03542824561807e116e13d8642831b09ac13983e8807f0634001803e868b094c223418d80061a2a01fc0c30cb9000e03a803f0c5e00fc03a818d0826000c2728632831b00fc03a85f9031a0f5435f863901821894526856083df0a5402e41df884610ac1c641d5868a273a0c7c451011e0702029c47f08b500fe2a6803f08260f540ad8149001a018c0c780bf0c4e182c0298612831f19ac2728678807f0f540ad8149023200fc0c78193830e06240ea8140831f063c0318665031e0f540ad8149023608cc0ef838d0872064c1f341df87ca064e13d8612831f0f540ad8149001a063c0ef8058831f00fc03181930c0e19ac12b81370706063a0c9c06302b60f5453e814b0c0206140f7819307cd180601f81330c760df4300463b87ca064e13d819280a72404029864e8c27030c35546018c0219ac05f86508c03063c12b8607017e18020c9c0c3017e19520c7c193031e184a311c3d50e7a053230cc27b091224a2309c8fb02410fce14383f283bf09a4309403f80ea077c01f827b00ea122430c841300c2000c319861d04aa188c299837d0a3e0fa411a827312dd18661cf803f807e01d40efc62f00c30a4444d403f80ea18640308383007d01860ef861900c2104c060889b04e2189e0ad8a7d0cb60e0c35d406180c201d4313837d007f0304312803f0c660c3c12a863b0c8308dc49289508c4f01d4518803e8ac301c41ea856080c30184309461980ea18e454686e909ca1b3a309c3d502b60f9c0a581ef0311077e03a826903be226c31741df80ea184a01fc0c1031a17e43128071017a16b40ef80c3004600fc313461384d609a444d863901822914312460b84de1af21dfc1b913610e9e1df83a68b5b004c52740f786da03da268c28f09a1165e1b685b088cf07c451f4267802e28220cac295129506460f989ac8007000c320410984e20f9a059c347065901d6133807507aa02cc0c8868b04f612241f4837d046206540c981090c150646059826707aa08c40ca81930c3209ec24483e907ce0df420980030c46184c084c01b04b2119a059c19104ce1224084827b07aa0fa41be80b30006188c34240b384f60f9c2038a39133208043498309051202cc3244191821201d4345417986fa188a059c19503221a143518693019a0c041a780b30b5a0a7a084c26707aa042413d848907ce0fa420b841306fa000c0bc86bb017e188c33586e100ca088449481fb0daa26c42af84910b2a15d4260859682f3078453e817903ed19be12a85fd8a120a72084c26707aa01d42fe86c90caa02fc33786cf050a09540c68193031e0e0c11b85230a3a143c27a812102660422364ca7d02ba0e0c00186230d9d1afe13d86c883170194110818a8c3301d44f186188d77188c3284509924a08da133c0750d56099c327830904f627bc0018507806a139612a85dd1469099e03a8231032a06440c986ab0d761abc14480cd060202cc283850909ca13ec133801b0796183c00989e502a2052400789ec8d7701d4355827b12b602fc33246b7851a25e2352c37d07d119c6184832c8caf122421b464387aa12241f4462384aa08dc4928a34873f09ec244812987aa0f9a03ac0c101860e7c03a8643133a192203ac39f00ea030c0aa85350252000c06b866b0c3b095451a45fb85fa0cda2e6c1e1149202da03ac075024b09544ed40d7804e0984488801300e2004409286b681a701c406b8221148a07841398a89029a07d40a580d3001a00240d18a408b6b0d2c52b457982ba0622094c623018201d41cf8129004e111c32b84e184aa17fa094c075073e188c270802704aa01c4009818d0322030c3328a4f014e2444147824b088e01fc12682d10ce20b54094834903be16d2270c39f00ea188c2e68a6b055a138400c891700ca095411a81550a6a254434944e1846206540c984e10a3a095411a439f80ea17ec0608579073e18022fdc285046206540c9801b09c2147429885fa8af301d41428231032a064c2bc84e10a3a14c406186070bf729dc18d8a608af3006c0618606873f01d41cf8a6b0af10e7e5358231032a064c270839f0a62183c357825712a115e6142801b0c3a0d2412a85278bba0a6a1cfc071050a08c40ca819309ca13e402580c50af101d60608623046206540c9865100e2030c352866b073e035c36a828905fa17ec309801b09ca13e4293804d079601d22fdc5fb031a004c5278023122e019434246b7802601c448b809f00ca010c03e81cf0279188e13086228d3f) (ReplayFast.packedGroup 6 0x6d40cc819d016e287c2fc464b84a627f2304c64b0d5a199c34686088c53066c0cc8a548c13182433a86290c96066c505840b0cf51ab60cd84e50cf7260433d46758c961ab40cd86e10ce919f6160867c8c171224305490b84f627ba484c35b14c5125624a836309b51ab632586ad017e066c37086588d5b242406186ac8f7b059414b83cf08261002356c64b03361ef4356468d804e1c1a32fc0270d8d192e32f80c3017e1a343258909861217e2481c2d900d523f612d890291b702fc3f341e580e2079405e452f8522097401680170a5d0de61bc839a91af235c1a688da80ef0b2c03b48ef82b60dea459c15b152d188605f87f4847709e42448923058a245411d826f065d0dee0a4814b001e002408c81dd010a01fc0d1837a822f046c310407780ee045a408c30f01ca288a351c2230d45168e13d85a2891b0c1424647c388fa0f8a3dec15b03c2051a3d0c3d509dd0a861ad840d05411d861ad840d053d1c4e184895c8e0f005449d46f18a6628d2354c27104d21aa2370c15b13d51b0e13283388ce3030c3734299881e0a62321c48904f6190a1eec51f046e0f7411a4643886e0b8c2d141a79436069c1f1463f811e094231ec0c30c85111615e84448c430e34220843f14cd1766233807c8b471224338447588ea1b0a03ac35700e90d661ac88d08b1725343ce44f791fa030c05f871287570e9c2ec85d507561692163c4f709f213d428f84f10a620b1c11b44f38912134a1e8c02707a10e2e37087ee8267287c05e411785620aaa05cc40f01610266415803d8186229a01dc03b007a026408b882b0dc2030c3f789f3114d026601d803d0132242c420409993b6055429a80b9050a297c14e840f0266026406080c312a21f4c48b884e813302644244133868e04cc05f89bb0b562042099c5ab10ad02e64f189090e4d00f601d80b9022e019401a84e5007a2604459411793c61d0a05cc03b022e0e2c032809f01720d1c06081330dba034c401438b80ca027c05c8221068e109446981339226276a08bc03b022e03044f18620822f00ec08b89e30ea9045e01d89e30e9e276c0aa85350a46143c1c1822109ca0ee43af8407081e26044298761022e04cc279819f024100ee378803b11de1e8201dc6f10f7a18fc31e82330076019404f8a51022a1ecc1b6838b0b461f0c207858a80771c1c3d982330b4604dc4ed84e50552148c29287c10002143c0238981024200ec007800912c11ef63de87b28de31bc43c147bd880e0af437887830f4208cc2cb85a3046e055429a829d05420a041a387bd01460b3450b8086924b293449283e487bb0df415683dc92df290409781c092db09ec290832c92bb078454c460780361474292815509ea011c29a8606924b0f5449245038392006c2a8804b0246140a167c2cf0ea60d3c3ac411d86fa0472087c303021d2536061877892970d9454e493784e60cba494c2830f7d140e04481ff0a051bc637887a0924b07841f384850c451b9e05f88088dcb212406087d28117046c0458a2082af07c40424099802602fc06188090dca1b9c0388a45152e07840f585ad04e60c440ac8157029a070408d80991441246e0ac827e922f0c3c5224913924a297a488c4f709ea147c29882350636297a2b0c561046d060614280fb03022982485c0bf0186200c4dd88d2921302fc061871513761d520c0c0fd02020602378c0bf01861dc44dd87b68c0f23e41428a5f0096024c1a386f08167122413d80e9120a22d42038273055a02cc3034905891209ec1f448fd92361c8a310c62101a61c5247dc3d5010e119c519814c91df18fc3db80d301821dc245bc40d14f50c061458301019a295a45ac48907b922c614a80e500ad22ae1eb89049147030c39f489b825a23ba44cc495111f05744ae455b82b6150207dc2850a6214d427a84f10ab603ec47c488b8332066c0a74299869e0a62433c00d1301214e0ae8184905f009c127448788ea121c4bf842f05620b2c4c582ab0016092a3f8c1f102991e961b580ab00ca02e20c0c01b030100f6004800d001e027c01e813b111d1d1e1b5832a8d27028c15e869309a5125e225844d09b9036606c81e10175117614784df09b6115c24b89f70496117412646f593ee111a379ca4705391bc6062811289d3147c27446e99332100c51c830712d91b8605f882a85b30b6443b46df86de136a210c06f0841134e1b584d28d7b028c1b5832b02261aee0c88086879b01b449a42ff879a0bfc27142d984aa0b62268c0a7057a0be216cc6df005a1af4203840b081e222c446836f0d7622141c1823702aa14d44a8887f10c608942cb848103ee0aec15884db09be244c16c84d08d7b1b8444582830d791b8614b86bd050224dc44246df903a030c43f80bf10c626ec3f146d5859a289a35dc36f0d751b3e205888a8d970a5406f805c8d93114422683428a8f037c2a346bb81be1aea35ec5dd05391aee24a86ab859a0d0a351c48109bd1a4e0d38086840b08142524685953e21f2210c07101e10abe016868485470a8c21082ae8d0b0b34128467d833a065c041467986ae21f2335c013013201bc03f4665804225d2052c0a50cbb068c043464f8522193a32dc0c906020cda32ac1e103ed19461918329090e25fa191c32d06460caa2a7c22103f51486135827307cd036e031802d0a42036c2a7464f889e)) (q (ReplayFast.packedGroup 6 0x265442d85e709a2095c169422f90b600d450a822f006d13ae05884eb0d5f216c293c973007913ae01a872b00d201b414082570bce0a4401682d310be030417e87d909d60f7c0b5886485a71a0433f82d3006e1ab4058834f0a4d1ab623e84d289d700b4148834f092222dc2068a3d12ee0582169c27b05220c0c49889e904ea0b4c45044d185060a041428865006e1e2412382d8845f00f412a822f03de204a117c36b04c2134c1e884d108fa13aa0c0c1810186217a0c0c035017e06043ec8789061208ba34fc34f016100e627a84f10a0600e2346c15d12bd118e231849e865b09ec181847d065916f61468a7104ba16f4018837905d5049e09381708be303043b340ed852e23fa017c35d06060b34223898f14da00bc07644a784da28ba216c3d502950cc609b8730840710b4215831483e70e0c41b41f1819a25a2088c30b1461027e04f81111105027e04f8889051a25e44464111813e22240618821018229ac3f240e7879e0a4c277409f8222220c06087e50162027c3cb887b06920a0417e888d07aa173452281e114fa0314137814d02a20034073804e813f0444441809f018620820e6c279130d027e0f88739002621ec0888883013e017c28289bf04a6073443941f1911a07c44b9887283e321ec088888306920a04118825705b2298406185331042147c28c80a3018229dc11b83cb0fca0ab41be893301aa02c4043826b151207c41f44111840620840888739013e0af41e8826109a60dac27582f88223080c41081110f2e02c44ca84f303e504460198203104201240348110840721ec101825312460954439420383de080a117c7e905b1080e4ca887283e70b6443941cd92a214cc28f80c1046a0cc43f241118146187c269836b084a04440f981cd040608ba15dc2bb08bd05be0b783a0841f083c2534565895a17c42b285c289fb2a7c27e89f48c7727d427e861286430ab41904607805a272c365806c821f09dc0874043802a097c0138042895b123c25645f584f61a322a5c2bd0d7914ee1ab863a81b7193c06d451180e2284203bc31100ed142e20b8a6e8a0f0f5c34f443983321b6a12cc28d150905861438160807b00f401a420788c609d20e4c259007500f6103882b039222544ca803c840f081c453843901821fba238c0d5134d10e60e4893f11290e2e12e80a30582252a103c1c9132a22520e4c207071607243a18257040e20ac431803b129e0cde0f78036840f07243a1886304ae267c01d41ef870618ba0f3c2610d8d07262fc82550076218a0d4c285003614ec53040e7850213ec27a85430a620cdc52f82c904a6092a05dc0e703ce02ea0c3c16b01ca07ba091c22d0dbd00de45681231126270c01b4123806e048c3cf806110c1048e01a82550246055e2ee83b8824700d409188af081e22b405881570cea22920abc03710c2030c4ce8828824700dc43081230a0e27644494123806a00dc41488ad018602fc45287ed04f6055c2728892806f1d0401a825b006e1e7c0c38123114a030c414806310c1048e09188ad04f600dc3cf86b50d6221841ea86e107d2046c14889d08247048c299851f006e1e7c45686b50d620df411b8893070e0e144bf87e8824722b413d8123035222bc1e781c907ce104c43041c9806e1e7c14b88ad079e09ec35a86b1087211c413a8309040e25fa0d4ca350069048e456827b006a048c4578a7b116e101c3e180b0824722b44e68860806f01240c3806701f200d43a08861115a152c00d82850d5e1acc2fa86070a6214d427a84f10aa2012c01c803703fe048c04481c90352142c06880c1114a1a640588a0b003600e41428551024600dc0e4804b011207fc0d48511081a054a34cc4170d59181e01a8741030e012403388ad0bea152c142829d080e1a6405886ad0c0e2292356c47d0a421a32303c741006a01240c3806710c217d434c80b1045a181c52f80c106361fb449f8a7711251a663a085f5128a00d22a6c29d145223e22a5c01b006a0a14135827b04f22294449825701821fb42a580c51222012a0c3c861030e15343cf41878e8200d40c388af0453102c5054187806a22b4430874108260f3c505840f02ba05240588189030e046411481408bef13c40aa88f10b4117d612d80348b8b0b5453245c18aca17c42d3c5650b8112b625685f10aca169a256c4b3097612b42e245c1898a17da2b2c4c9096e15922d3c4b3095617022b2c4c10be910de1a984910aca169c2c443fb86fa241208ac21d02290ca61848328858b0fec098837883cb0c4c0f24157802a01c41628a0702ae10da346c47d132d19f616583148323109430f819109a5179e16c806884e30f4c1388027130e19f4152824a8b7b00144eb420786ee081a087c2c5021d13361ea83d90711131e538800513790806149889883fb11fc10041ef804207ba0abc07102ae07f225cc4c7097216e425d85e6897312e426685c6898f132426384b30b790b9e1738a588cfb28344b3467b80b2083402b467584f611f410040db8522036a333c01b1521196601682910499187e05189b68c130a142a8419b89120caa0ccc62903361b140cc861f0bf206d434c45f980c20b620ccc69903361b1412b81990075066e00b81b3014619f20ccc19b0332056c0a3405b852e0e844ab805a836719d43048629036506d612a803a836702fc32c819d8366) (ReplayFast.packedGroup 6 0x110e522803c83db034c38741098c4e224202ac0630c561b840ad800d0312016402a8221021203540f643ad891a24020f4c1e907590ed62478a1c815b1a0c1da80c1019e1f6c009807107aa110a04ec0ad013a25f2221c44306bd07161e781c48d270dcc534423d857e08f208ac36b02290d361a687928d0f0d3c04f468187ca0fa61f4847f0835039e07389cc8cff08b411080b08a97256c2a5892b0d25135e186827487fb0ff426b4671852e2562337c3090ab90c9e516832689070d6c1a888ea8577120c15d466b814e24f232fc0c50cc9029633580a5038119460b581488c8f141c1d24473882611cc51d41dd81820e920b4c1dd02d2052a322c53b109918f620a82008c43262440a412b829a08340954605868e1762301c89f005517d64a8881a8bdf28a44a845ed952611de27a850288db11b423b45eb825a1b822f4c0711271083e1fe820e829f0f540a745d988fa25b2251c9b3134510de43682d90f210ece19980cb086d082e10582470a91065e0cb89070765081e2328207094511662eb80bf08b1175e49683a483ab075426f41d98e7a05220e5c22509bd040622881d881e7072c08080f28897112c22684d68b4f03e431e455d87aa292a0e8c02703a1119e25d846687ef0a3c1fb451b86ba146a24ac28f09290dee445837a8a270a3c374445d892e117212cc02d04b109c613682708a1b09ec34c4467880e169a21dc2830ec10bfe14382fe886303341d242f18a1a144a15bc40f117505c60b881488557084448742998612242a125c281053108ae207809e800f001400382cb055609bc12541d988960bc20c0c0e704f2090205ec181017905e60ec83e280bb27dc128402b80560172059c4310ab9028613c823e805f296c017407980f21c4204bc489014101e603c84f7012e1c32050c6bf145a08aa04bc0970e1e1c5412a870b091209ec2e480b302f21c5a04bc6050c0608ec38a40798e1a1c5403c809701421c2a122c0df02250286301854f0346036a04bc6050c06059c385862b012e07742ac40978dc218ac00780090bb101e638a870d0e1601e438783830dee0a1438687150bae1c2c2f4807987aa08843028603002e10ec1228385012e153c0fb81e303ba10bc15b807300fe01e408c8558812f005c1ea843b08e610bc15b807311f6021404b80a108ce052c0ac896e8bd319bc38745e186fa142a2ebc7150e1a175c20787188baf11fc205870b0e2e089420a88531516068c4c08119028117562ef85e1098216da2e9c2b90e8d13661b6897087ef09841ca817c83ab0fdc26c411583aa156408a44758646194415884748ba311442278248891b12340c645cf87ba14ca2e4c413147517060d881ad01e916ce244822a81cf0c2c07341678232059c4f5452b84b614aa288c30912aa144407a44038672054424784028b5f1aa4480458782d6181a2c1c9070cb10d7e0f0814d02360e72196c35f065904ae0958170874b0e943e3457f8cf603c224ac031073209321d2c3a50e121f3413087d313fa1f2c27287d50afe1252163c257058d0e963e6825b0b061f5451a85330a3e0e943e982290eca0a44323864507aa156c31589010d72271c1838305120a28343e545838f9a0e942bfc7d30f920f9e1e784130d7d0e963e783a5092a1f2c3f5827907aa0f9c3e3857f0eca282c4e084f687cf101c20783e708fe1f5a2bfc4950f961fac3238645058215fc1ea88ee8aff0e943e744958f9e09543e389db02aa14d44a887d1074e1fac30e87d5082615b43eb822308fe12522b6c35514c50716149841112c503ce04a80f303891536186833e88c7118c0dc83e689d7096c51a44e9895a17042e444d18c5210e2266c25d0cb10f062038a0a8777095c54943b583321a1a1d8c25707450ebe05f880c8267206c0998818875b13340a543ab895615b2115c22b0d7d0ea6268838c874f19c437243a581861b921d1c2850a990d3616c886e825f0d3408c812f028d0e7641281e513bd0d3608c801085a71884419422f908e02fc4034181801e053a099c34d0692205a08fc133030101ee08f807a845709b449b41d1905e092c147812c832f065c1d583a707520f042d7419787560e9c2f783ad0b6504ce1ce81330bae0ebc2ea41818302065c2f483bb0bd5065e1d483a50bd906062e985cf07461742099c3b1076a17ba05bc133016d01e60e8819713ee01e208fc31f063a15fa03dc5830636161a03cc07b00f1033e357822f019e00dc08f885f006a0d24395825705020604409822b14c214d406087d90bee29d43c4411f845e1cac06780370302204c01a828104ae047c3c482d305b1047e01e822f0e5600d412b80cf006e0604409827b09d21f6418489ef0bea2194058840d069e2a4c08f856089d308bc3958035019e00dc0c08813019a06a4356869e819f00d40c0881314d61f6406780c110bd033e1158181102608bc275885b14e61e24142872b04ae0d8418180cf09d209ec43144eb83020e2c40944d194d208fa0c0c0c310be06044ca885a83030604395822f84c208ba0c0c181006908be115865e830309540c0422b845e217c268806b0456030406b87d889a308ac117885f00be030c409422b80d201b4117885f0d0219fc06087d901aa29ac03880a3006e13ac1b78113045600b42a089c911ed07c609b81f0845f13444c4822e89a31cac01a806d00d2)))) (q (q (q (ReplayFast.packedGroup 6 0x554000850f0a6a030c06081210ada067c04481530a9e11fc242835f0ee9022620981ab04021e1a02fc22d0ba5013612e809080970a1400d8a2b14be14c429a84f509e20304025804d0b4202240ff813501a10146019818100be01441e780cf02d629f406ac0c10e15014617e8349050200b44a480510a86138429b80c312a2192c38f405f83020d24140803307da096c09b804300be0a6c00e801f027e14d427880c10a5605ac02489cb0a8201b4083810501aa166c2ce86490c9a071c0a142b385960b4423641818066060415985870e650ace016894905e200b40b2854112920aca178c0c30e490606019818102d6272c2a0860700da035414bc0c10fc1060614783cf0826059450e85410422060413c84ef067a119448f8036830305942a0802d12921ef41c88181052e0ace0728738852f030c41a4181826e096c4e383830552148c2928001003a143c2738047018604841e281810a5508f613c86e5062608f2028c02d082605944a380510a81087e1648334814b09742cf80a506de08aa02cc411005a0a3c1e789cb0a822a1c02c80c5020a0f8419c859d096216a2052c02d051e19642d2859f07f22a1a048c0a5012106060e180b2812309e41e7841307fe223c34680910dca23ca0beca7104ba00140c04139850a13d429484030779029613c828f079e104c1ff8473139a28341c283870566001c1d4405986660a5c02c83a1150e031406e81050672081c2ce8405096e0f1a02fc2fd06920a040b284130086096c00c8951128e0e841da853080b7006c021c8fd04b617ba019c0330086017c07c802100c2016a02fc04300c20f3c0b58a7d019d016e50a8138806700cc021806113c2205a019c04300c2029402d80330706095407c862f08b202fc12387e08067010c052805b00c203e401980c308b202fc4c486a880b7285402d40578afe015a02dc05f0086193c05281990042018414b83cf04c205f42aa849505a2278440d825513b6055429a824b019e027c208847f08a60704078821f08ae0ff402d41878706095411583c280bf017c021806113c2188440c405f814a010c4e2805f0e7104e613083d10aaa125409e82d1035a03c433240a58086061c09c80a5008611ac09281550a6a095403080c30d0904e6052804300c20a5c1e7813908d6030c43540a5808611ac14b83cf0272061c1788061102a095409281550a6a17d440c40438086091c05282d50086062e14786750ba5010e0c5804307f60cdc21fc0bf0ffd0fee02183cf066e1b4c36880350026021219bc0c3031504e601382790e0e04e4277418b814a010c41e87390086029440b80430e5504e64b3825f0ba2283a021c0a502720a64021818b066e0f9c05f8766866f0a640c580bf0ed1062e3bb83e70ef102e635f840707f617f2021c043027209ec1e780b907ce1afc24484110aad02e633a80b8808704e40c5804305320cdc1f380bf0fb50cde14c88da85ab01ac0f3418b814a04e44c4881507ce208a09cca15031604e405281ab018607a43da41e7804e079a0d5c77f09c21e020c5c139014a010c3bd80c30f5104e650a818b027206ac16a80a504aa0e0c317822f0a0e21f216aca150272062c12a833683d30e0c12a862e82c7004c374413983160664052813902c6066401380c30d8209841fb855505960b4c00980a700e20794510413983562244021c02704c21554168828f0ba20fdc0cc80a504f2261c4b382bf087e0b6c4df804300d605cc0f481388357030c0c5ca15014a0a140cc818b05aa06ac12a8383024a20642fe81550826103c29a884d0536088c23f834704c2117216ac1990316058c05281ab1065058e0528162835702940c58199051e0f3c13085d10182004c04283a482c70a3c13085d1004e155413c898702c60b6c03589be831702940c5882709c200da0c5c0a51386208a0c4c27903f9058e13c86bd031211cc50640a5804e09842aa82d1051e174424a82d502c606ac052416389a2104c032816303150b5616a8034835706ac2bcc13d07a1058e0b181388a130e0c12a85090495155e142825504561a942fe40a5942a029216ac74303320a3c0138579142a09842aa84950ba202961e880d7027a06b410e892b014a0b542ab4743933a033a05cc255050a0e0c05c85fc88db0a3c2e8849508220dbc10c846d08b9174e209868d0a92223a1e3c391078d15e60328221082615e210bc25f137e261424a88f48313005413182b30141058e0b18217031114b624485d288d709ec18480ec864311ac19088fa84170a5c1e7816b080a1004208820b14f208442964431819610c23a0c4f306530dac194473d81aa2a221dac52900a30a5c0628051076a0ce239cc0c101860e92395c50700691c6628387f2884f141c3b64085948a0d7c0f2830f0586109c0d2831500e20212384c20304e91ba603880108dcb283c13a46df826e1cba36dc40f11d91b2e03c80c10e7d1b1e06080788caf27cc3f341538f3a03040a9454d84f6195a158c2b11449126e15f849b0a99135e1e984d68d8b0f5453e46bd84f2259a178c0d512a5054e01b8a6b0ed103460a982f101a11ad653587908d671d1403087a28a97216c357886a865309ec15e83290a951ac6283803c8d5f21bc33787da8d531f6c39689f310d51a7e3cc86310f52030434cc0d30ed502b6437886b015602b2341c0630321) (ReplayFast.packedGroup 6 0x9c2028c05101da03cc1ac883e818f03243d58835018e1fda064c4310ef603243b540b9817203f426284c90b2503f62b884bf0ae5014602888d7108903ce1a9834b107903b61ad853b069e211a073c13306a219e2071c58d0b2212ac2c7407580ea038c26484bb0b29038e2c684b70b2102e62c7858d098215ba02fc05f006902ce2ea80b30bca13242dd40b3898a130c25f85b8814b15ac1d58568812b094416e824c81270b0c043409181c605ba044c4510c7101d62b78571096615d2026c02d009a196202fc25b04aa1cea02cc4b9121a177c25b85b680a712b4274856508ce12fc2e3405180ea1912026c2d704a1012e1c182550ac100ce016865905ba094200cc0e1093a0d0a000c0330002012c1f384890032242c344862909190066019804b07ce0062025c001006900ce4b98032808f00b44e583df00d900ce01980198002006443440338002006414783cf08260ffc26880350096011c019404b806609e40fe85d2806722e40608718803b00b44a4401980660064000801d00961cba00cc001003a012c14c8233079e278c154878d00321f7405f80cf08b625d449a88170ca2040c08b404b87ce00d200ec001006600743978033000200743a680330002185c06180c1006a1c840698710803b000400e804b13c61e32025c01d000200d443a80c102d62a5c3ee401d800200744f187b10182109c01a401d805a25243958739087e20f2000c01d000200cc026804b04aa26bc396404d803a0004019804b009a0a3c0cc80cf091218341d6872c8097012c00e404d848e014c3994001803a012c0268051051e09ec0cc83cf0002033c13a8675091208ac505878b0c5a1232000c3ed0001014600e804b009a0a3c13d8199079e016413a8247060e0c1434a805080b3091c4f18790809b00740258033027e013412d828104f603b417d81990c9e0c5c1e78053026e033c33a84890d7e08ac04f848d02ea0d3c2a585390a6202fc0b584e70a52016440a405385020f3c05c80ce809b007413d80ed060a0c1c12381990c9e012c1e78137009a0146067886d141a2412026c27b019e082c0fe8391030d012e123818a803f28ac2f68530803b00cc025801d003e09544b98748803f00cc025801d003e1d4c02687490e6209e414783cf01121cfa026c28f070604940aa853504961cc43ac8413009a1c0c54f8a5f0e460d1c39f822108fe22ac429854f09be0e640e98140809b00b44a4862f0e45007e00f87490e62066430d804784f2039a00fc7310826049439881550a6a1cfc10085070eb213dc207855307721c0a00ec04b051e0f3c1f6805106660a0412d8137000200740248a0b0b4225a420384ed09e2031427a85350c12297c0a8834708020e6400f886b04560624067401f8066064c033805f012100761f68051000204dc12d804b006600743c7813f10d6066412e8a7f14ca159c16882cb00da11b434380a4803b0fb40288001009600743d4828f0332013200ec02d129225cc41980bf0fea141c4484001826e096c14089c707060aa4291852502aa17f43178001003a007c28784e7008e14d420781210a5629840e180f3012a0f1427f85010a2e14541c9841f03410146025828f00660f3c02882850036096c09b89e3141623f44b48407081e13b427880c509ea14d43048a5f02a20d1c07e84010732014c0e2822b109a02c4110809080a721f445f88e1006e09e448f40518096014443e878f0066161a028c051051e0f3c20983ff0332014c049817d0f51024e209828f079e00b40b289490a822874072833d09de0b4a029c28f079e104c3da88bf005a05944a482790a8228744238211040e247c2d34051826e096c4e383830552148c29281550002006400e850f09ce011c29a81210a56067c0e18051081e242405983c880a3104c147805100a608043dd405382ca25243198541109a03941d7405188260f3c3da803711c2223c0b4822300a607ea025c03300a2012c0498069020a13844b9872c820b1bec08281990c1a1ccc0be872c820b0a141c18255019e030c2fe871b045603460518a528127012c147819900660f3c20983ff0126041419984e10186034409a827907ca1b94363413584a6104c14781990e3e22ac2e98981072a0034159855481a30bf41a483cf07fe06644a88531027203040628079026a09e406841358b9a1cea082c0c3018201e4082830f14d6291438e41058a0e00da049c04b00a200cc04986ff051e09e41e7841307fe066406086f701a31b941f240938066024c2708704812700cc06186f9018229ac03c4089923e174a01fc22d007d012e028803307da096c09b808900d204fc049801b1416030c021822b0096033c18e847f0ad5024e04984e112e61e2a049c0930d6a17c2049c0c30eed022612d8051051e06641e7841307fe02241a482fd008613844a880c3003614cc29a853f09e20304295809301a21a7c13c85c9139a1b9419040d18c8e162a044c413026e096c028828f00660f3c1f68089050a282c4b485a10186103c06284ed009613d41a3860902a210041cc819300ce19fc048c11303ae0612044c051011202440688279051e0f3c20983ff033203044e686e502fa1dba068c7ab051e0d94166834101821daa048c28f079e104c1ff819901861dec0be878081130a3c1e7841307fe04dc12d80510332271c1c182a90a46)) (q (ReplayFast.packedGroup 6 0x8a43d64139821a04e400087af050a000412d813712d2031406085cd0ff504e6465850701821fe2086c0c302720304313810c8273267c41b411388ee14c2086c99f074902f624281f880a3035c1b8805081570a0c3ca40338066035c06780bd006602ac20c40bd817a033a074c28101d1042e52481ea817b134405e40d7883a000420d40ab800200cc20d847f142a0f4454581cf015502f601382610aaa1144168849504320dbc165828f049a0fdc23781d508ae15e2019c033138602f2019c0bd01ae285401940bd81c621dc43780d7142a1424442404f861215f406281e1009e054405e40ff843a08540e040d7942a035a049c1a5012503a6142892881af00944e1809f004a0dbc00080cf044a11fc26f84db08aa275431183e2815708941b7826101560f4428280d7027a249c0894025910a027c012881d01d2042c39a80ff06d20ae42d8886281ff21dc1a8834d01fe21ba085c877103a0d444c4886f12060da413082550aed03a6012881d018621fa012c09f004a042c07488628217009c09080ce804b221404f802510ee21fc1a484d101c61cd409c802d0522042c1ef81348217097453282d10cb20dbc34e81310432042c367810c82731cd443b825d06de01a412d8576804b21dc43f8349069a21bc051836f02721cd42f38025035104e643f80d7026b03043f1413386a21e3c07f8730823f240c0f340ff819606a2074c59701d2047c17380ff005a01a2093c25d04ce005c05182c1128209a412182f90016269412641218b2e03a4173811f84d209bc26c411d889e093a085c16d08ae042a08bc01b0c75043612d825d06de172a071c2c101c5042e26f820f09b9004601382a7054a074400840ff86da089407482e90b2d03a61b684810395038e4978263002a08fc134894306e602ac4da8441010d0146028858481bb0afc17c40b98b062452059c25d0af501ae0358216815b0da42d5404184f2010202ac9730097012c01b839f00aa02b402580c310f902b601980550096206a02ac04b006e0e7c02a405984f6122435f8521064d015602580b901ba012c01b804b006612a4028837100aa02e400080ad081a02cc247858500b205dc54b40598b6e016407f8599014e0b841778a6500cd02e602a803309520dc4028804b0002214441f8835081a161407180b9006d038e13082550b9502e6313806680ab00cc02580b900a9037606188d08173030c11740ad8186237a02ac1dd108d012e02580ad00a902961648391049d01560258055014a030c43a40a5806612a41b8805506a6012c00080dd0166124405240b3895202e42f18213037226ac05981790309037602a804b08120004052c0c311a90156019804b015a12a41b880510002210c24880550bc612944d5827f0069015600084091085012e0198001009603742078055014a042c07440a580920d3c00080610216029203ac291005a1244140834f00e9029614080a501c61acc08e8104814b1ca412b80a480ab103c06e804b00020154085c49105020d3c0168291053e01d6298807502c214a40a883910a82297412840dd809600cc20780dd0216124413d84a90002118c2c8806704c209542ed40e3853e14cc28f80e28217012c20780dd05020d3c019839f10460a7c29884f50a521e6455283010cae1cea06ec00101ba0152074c6a1012e033a06ec28101b9038e07482390b65037612a80a5823a17f202ac6cd012e225a025c34f006612a400083710096124420685e3040a06e409080b2809700cc00085091072030c4614033806600dc1cf8033006e012c300804b0066015414b887c806700cc05280ad873e00d2052c033006a00cc05680a510e901d6148802d081a0d3c14384910a7214c40b085450a520e441f9825104ca087a019c4a9009601d4248834f081a000401984a5135603742a040338bc60a1c14f8161072200ca03ac04b000201d402a887880eb012c0008074815b015402540758a120154438404b809602b4025807510ea00d4052c0a501821f7205cc5e3040a16da03ac04b00ea02b61cf80ce80eb012c0008075015a139444340ad8a1201d6025886d0002012c2548871081a12440568074814b0f544924075800201a42c884a5135609fc067404b80960ca413d84890a4226e2025c99d0095014e27a84e307de1542025c4a900a600d42548001081e029402584a9014a231c14f853509e201d402f873b0b421e6203ac1370e75014e00080530372088405c805900ea041c086848500020f542e688fb05c604d40a481d9025a047a05cc0530abe10cc0ed80b900a6088421981db0abe07d408981e1125502e61728086814b0b3c0a0834f06aa278c3da405380a609e409440538286000402981390172081409980e280a702940a1800102720f8c0ef849f00a6042c10a811713d6049c1e84133845604ca09cc14302a502960a1800100d204fc0a980b9040a029436f83310456163c09c831f0b01054e00083e3086a0e3448c837706ea06bc0d681708287000411083e303be127c029855f03f5016625c80590286132c25e85f28287016425c85c3096a16fa0a0c355069e22fa09cc58f0b2212ac257858d05ca161209ac173032d04ce20488788243129424f81ad08462462082c2570c5d025e305809680670a44019410384f60aea07ec449054503ce0be85bc81db0d9412c40c984be) (ReplayFast.packedGroup 6 0x164022800111821eb441b801b04b6020407d84fd081e297c46288cd068e1b52022c00111821eb40468001008a0a3c0ae83d7111e26040a5800d0a92048401e408d800218f446682b714150166002804309a2265402c806700021edc12e849502ba0f040c94059932a00043db801900020a1446e825b026e25a401e80cd0a0e2022002c04309a2001404681090c9e0a4402c899f1072232c13d80bf023a1fea02cc64f01b602e4081812700b204bc05f81430c86168c2e2854c82871fdc02d87fc827b0a44016855b0dc2189c48d812d0c7e03c2097c283106a20ec205807502e9016620b836900b1049e13d82910c9e208c46d811d861201dc3cd41118522156c31586b91201040e13d82910606040c28d80f309ae09d445080eb0562128205cc111007a0474462805b0171047601e840b050620d40ba8075015a20ea088c40b05060a44016864f068a0abc079829d0722123c29c854507e20fd41e58151007a0af41bd40db80c6036c11384248213267c1698109118103d623e8417025102360028043011a03d43d4877b017e1e644dd876a81eb03d4088808988160222088c14301eb230c41c80bf112e26ec3fd40f386ba060a05cc0ad119902360218005011a02e43a088ca8173010c002808d0e8204f205ac11b090d02363d48229118500160028043132a0232059c25d01710236551899f011a028642480bf101222cc04c408d84f20a44016855b133e05bc05a8170800b001402184d1011a131c07987b6811b010c00284c7051a134411488e30dd61e841e081108113096c040c0fb0771002e00583ea800b010c268800480a315f41f581590119001e15c89bd04ba24541b5800701650016044840700a2028413b839f057226f412e8915000a020407a411788a2047207ac40b0db502062408369010203d435140a1822e101c050840b081e2392050c25d04f2142c48f822308fe0e141e9844b057e283400380a0822f102c47140d593aa0efc23f81f6812b11fc04a40b3870a0e1c15c8279020228dc506408980a202244b980b3132a035207ac9a504de0932059c0e9132a1edc46e8809076e13d42988187053d022604480b301aa15f41f58713041a023604680f481ab1edc46e8117109102ce4cd8a9702a203a43db82ed0aa102260f083d5029a0034097855d04de0222028c9950f3a08a4454404380860144396873501aa1834268812f019d016e21d840d00e90146028804300b602cc0618814816702cc06087da81671cf40f080ce80b70144021805b000221ba02dc04300a221c4114878a80a3010c02d8051005a0f340008291005a02cc54381268167028c160825d14ca0b4432784d102da1974067405784ba2994036805680a32a8c059831700da25cc3678419004a12a402840b3816604d45518144829f09e41ea87a102220c2c1f4414585220c5c12e865914ca2a6c16587a104060c545218469029d048e16289070d0102ce148802d07be1cf40a285e880b7010c02d80b3021b030c000881c80b702cc02d800109a20064442405b8002016c3c940b380d225cc3678419016502ae14280aa812b105c0914043821a010c0c08189012905be148816f0ab506264cf8973030b1c5405f8726830304340218095030222cc04a41818522156c0b7803c812b02540c081850a0e1b1a0c3c347024d06164b9875e83030604070c0c30e39006600c80e083030c5c49f86ca812b134404a412f84ba060204ac527012a245c3634095812a04bc18b84f6825f025429383ed03c2005c0388a97148a2a24097815904de09cc2e080f5031e226c0a6410b8442078432a81f5087a042a04ac527002e09744a089fd04ce0b040518127001609a412180930d260252089c0d302262912085c48b07b6042a0c0c3d503c215740a6826f023608f20bec0c30e4d044e13785d080870434021817d0225037649080dc82e305c448d80f082fb267c12e8a6505a2196455183ed002e0b0412183730ab614bc07881b7073505c60de808f04a20e6c1bc870882df18ac35c87a0816b18ac05a87a0822705bc08980c312e61e0a089c2830816030c4b986770ce6096c0ba81131525038612e828d14e20b341b282eb0ba2001401889d307360904215826b131e0cfc07084a10dea156417b416f92e605ba079c27904ba03ca0b7c2290301010e086804302de267c061817082df010c0b2899f00020c5c39c8a970131037614083490bf5010e086817d02de03744b9804281e70a342e880f28087006c021838b11cd015602a80b081bb05f4268800101f200640c3836f04ba1054116845d051e174424a815d111e22ac0c28493099e0e540eb80dc830f006c02186ef0dda23a400fc25b050a0d54207801f0ad90066149801904ba17420b7c10d02fa05bc0008181802e028c16080c10a7a1dc200cc25d092a0a3c1b282cd05d600641ca85590936252a0bec177018605c4000801b0086213c0bcc86714e105de06181528227044c1d1417192e621520b7c9730f8105a63b980010ee1054e3c180010f09015e148802d05a20b3402b41418bd60aba086c10d0e7604340a0815304521e620a9c10d133e054a0a0c10d028200f20b0c365131d054e06188228283000444b410d821a050430880c103d90506061871e827300043a5410d821a04e40618141028708a43bd4141818208a43188698827b))) (q (q (ReplayFast.packedGroup 6 0x101c302402f89120954000872907ba1bc2003c0050006001c00e800d001600e412a8001006e019c02180c30ea61d5c017870309520dc41d940438002139439440378002010c061803680871c8c3138738806f1d4c3ab805b005f1d4c3ac85e10c5d002e006801d000e000c00280370d6e0d74021803b04a600bc005844680870b344088184806f003400e8003006d00e60be8754806f245c27b400d803a001c0018005001a00dc12a8001007100de01b8253022500de01b803988e200ea01bc25508e2088453580e901aa02542ee8038801b001412a84d1000a000c003801d001a010c00080370075010e12a80370076122430c850d04aa03a42e780398c3a0a6c3ad834f0ec500de0318291005a272c33d815f0105003600e8007000a08cc4cf803700022604147868d04fa00344ac81e30076094c1a2867d0aa900de002800309ca1d5c0608716803b011401c8043003a001c0018005008e1c74184803d006e0d443a282830c1e0c5c1198231022216bc37e80550162032c20384910876017c29885610de614a417f838106fe03f419d4047808600e4268828d00e202ec0f580f306ba01dc16682bd089a12841958479099e10bc17a80a913f60e5c02e404380060074021871c808b000401e4043817e1c3201cc01d000600e445187228073007400180e0803b0014003801d036a267c003401d8006001400084e50e89001e00187350006000400387368007001400e80390006011c115823300f6095c14e85350bee0d32001c005003a00e4023809f0006095c119834d103a0a1407d835b14c1000e0028039003a000c181836104660d34142801b008900e600e8039000a010c023c003003a02b406740398d6e000a00fc30304f603cc28d8445057a011a001c01d003e000c0028039103221f409982d90002023201cc10d01ce08c4268807f01862984331881b0a66146439c83cb019e00ae04281e109a9000e00e801f00da001411980030056000413e885d08b100ae40c8881005602243c7402b805a22c405f87de8007000c061881c8007095c000800300560d1c1b1809f007202ac0618a61103e19843bb8531081a28ac27a80748073030c01688b10bad00ae12b804d005602ac0618a610cc21ddc2988535003600e4515404d84ae08c41ab881f050600ac3bb8319063629dc37980530a3900ae16688110e71007e00e804d0056001400f887f0087010c04f401f803a013404f80f9000a016400f407b850a0a0421b401f84660d3434d8697003d0166002801d009a027c01580438466000420d804a80570074026809f000a00ac02180591101010e347868b01f2095c14188b7081a14e4298854509ea03b4021878e80eb140c1dd402b803a013404f802b14d604d2015c355000a095c1b2801d000200ac03480ab14c214cc28f8235055a01ec05186bb071d00ae00e836501be033c364829509a2028c014824501fe085410e802b02620aba026c005003a01d4000808d000a007403a804d04ae139400085ff110d01fe1418281110d01360268075003a037c1b3807f052a0004303898f055e09ac091408d89ca220203fc01d019d013600e8069009901d600e80050bce013606880ce803b013400e807f00e9020628f8235046e0ab41be88b5016101fe000808080eb001400e804d00ea01fc046800509ca239c05f80370a0e203a046c383020901fe341884f0a1201fa041c2910c9e045203fc857015a00f203ac04d0ab603ac327801d0c4a134403a807f02b6193c14a82af025a052413683d906ba11d203fc15b052a0c0c4c08959001e002408c86030346086c50c832503f501d6026801d00ea056c14a82af025a03cc479814680eb1a3447980f2809b00740028257009a00ec000807513c601fc2728785153e14cc1ee84890f4501fe00082570f7e187429983dd091200da03ac2570e8200ea02bc27b01e9013600e800504ae1adc01d40478556117a022c2c71426263a00ec00504ae0114000803b003a267c02380c304ae0004119884f03e61902023c005008e011200ec257000200ec00e80a0808f000412b803b003a05942a080e5074d0116022800500ae267c0238291005a156c31586e104121084004812d1536013412882df00fd015e02b84e5133e030c42a4057933e13944258383020a02fc46f894f1015011e1488140808b0014003804513c613843df80c1018605a45358152808b278c3dc40438776140c1d8400789ca001600280070e6a0014003872d0c1a010c39884d1008d001e0038005008621ac437885b09121abc05f84d31029001e002804500ea001c13b802d07ae05ac49a867112ea01b407b80d70a25001e03a8045000a001a023c23b019d001e327829104ee134448a80b304ba011c4e585410cb2015c0838373000e28041914075800a010c02c80050086220443f804505221a44268840b09d6033c0b387a1029e21f403a809f08fe06344e984cc808b26540028043008a0166000887e808b0014021888104521e3a002c045000a010c3a4813900b21d2c040c99f02221adc09e40598e961d0438f80bf0e1e26ec39d4045800a010c4ca89730ea900160028059008a000400e8837017e1ac43fc4059800a011402184d1133e0004016864f04ba29fc24a80590122005c16089fb00e2090c04184410711016600089950dce2122022c0050086) (ReplayFast.packedGroup 6 0xfe01f80ab0142016e01a802b948a09cc015403f807e01c41f58034807f00fc02d893f00da278c012405b807e00d40248009010100fe01a803f00b601241f680b7010900fe02d83ed00920184062803f00e612441a580670b9a042a033c06706e2079424f8588807f012400480a3007d0186012805b0516199c27d854300c201cc043836f00f1021e024800880f3016c012828b0cce13ec2a1806100e6088c1c780d3152e05ec24b40738186015405280d280c30bf42da4025806a01840178049004a0024063406f806a003e16080a31282024c007807300de021c4b582b50346023a030c0b9016602441ea8035005613cc03c80c1006d016e02d80bb0032278c030405b8032026c0608019002e26f402d409b8092011405482c1002e24fc04d805a815324fc06180a88177006402f408f817a0702019c03300c1017632782910c561b842ad820901e206c4047812d00b900660648033000210e400c80cf0002011c0648033011a0a240718091018201fc49182530175033e064893f006503260648001010903260648179006503260008089000200cc06480cb817e011a064c2c1002e012404d80c300fd00ce0678001010a00cc00080ca8067000406480d100660242068c99d01210326064806b018602fc03680351376013a065c0490391032606580010191033e00080748197000404480c3017e01fc4f98046813714f404d85108193278c048400381de04fc00185628047029c049802281170f4448e81e6804701c42d6819d03c2022c5448429023625941068022818f02fc03c40b787aa0784362812b0b99008e0118162811701c40f0819d073a06fc0dd80b6801307845228273033a0534004808a80a30144389408b80e2291454b81e503c209cc1888159016e2a240a681bf011502f608c889c805726ec01540bb811a07c4023400380061b7a05cc0030c2902ce00186168163000c32940ad80061b7201ac003006902ae00186d68153000c42140a580061b8a050c0030db10266001866c812b000c31b409180061d3a046c00311b102260018840810b000c43b4083800621a2040c00310e901fe00188d280f7000c4684077800620fa03ac003117501b600188b880d7000c418406380061e9a030c0031179017e001875080b7000c46a40598006205a02ac0031089014e001883c809f000c3f9404d80061db2023c0031005011600188048087000c400404180061ffa01ec0030fb900de001874c805f000c390402580061cba010c0030ef9007600187b0802b000c31a400d80061c02003c0030f6500163c68003801a00140018061000e285400a8255004a00040f78886802b000c019802e800f000c0028061001a010a002c00d000a009400080070f7200f40bb4007800a003401b8153000e001401280010f5e09541c181250c5e05543df8535065a24243e2400d89ca000c0068061006600842058283004a00040038815142a0984148886d14ca2a6c1a88613059214c4294865b02c61f6a006c4e5001a001400387a90f160054061801c801b1394002800700061e2c006801d017e27cc3b5400d804a000c3d28328800b00940028047001a0104022800103d2221a023c00d0082010e0128001000e21c2006c0450186010402280250002010c002800d03d2237a006c043050a01140038025001a101c002804b0082013412a8046809b101c0128001068e17642414047804a0a6c29983dd08fa0202021c041001a101c0128001000e230c13d80470096010a020c40b001b003402280f900920b54001400d808200940228001000e003406188c3017e225c33787fa801b00940228199000e030c00686c107aa02fc3fa802b11210036012827b01f20a140248007000603d4026829f017e011c0138261009e19bc3fe87f7018e1244006404f800e000c4f988da809b001c001835106b6285446440478d6e0092006c5390a62151429486c30019011601e8045008e102c0174047807a011420380250002011c2078859105a11fc111839f0caa1ce44254047881601160208025007a001c1ea8669033220540228833104603041d2835f03c2069405e4045804a001c142800110720f5413d80f50d6e20ec41a834f053e14c427a85291046013c18083a4808703d4467404184aa055a01ec0030073267401940378006002c019402f804a000440f4025805e03e40018025023e000c01285f9036900be00180250bf206d40018033103900960038025106e00bc06188c0805f00f40038025106e02fc5474025800e000c4ce886e803b001c001881500c21dea00ac99d000500361f880a50675002e0328190800f000c0068021001600140038001110a097c2aa8989059221fc00a80050016001c0008407081e009200ac65f01ba2a0a008c03305a900360038003001600cc035400b8016001c0008003002a097c147898912860e54251826b0019002e4ec8002800f000c4c4801d000e21fc4b980c300162074003c003001606cc0038003001619ac1d3400784be09e44d18387070a01040e68027022e032400a8011000e10bc41782db08f605cc0bf842d08c204a200ec9c30005003604c8a45074d002e0718002800f04b444e89d2800b2854001c00d003a000c002800b000e00bc39380bf00f20c24221402f891200bc12a800107ba14cc54f875b05060a8453d829b0eba)) (q (ReplayFast.packedGroup 5 0x1c006800b0d5a0044001801300960002003c9950022000c00386a7017e0022000c001013d000e001800105b1004e00080d680230004041400f80020202006c00100b10026000803c800f0a4400140018006267c0038001001201da000c00709a20224199800300020032003c0bf000e003c0228001008d003e00380cb07da13440048003001b001c02e400980060a5400382af0012000c2f58007000200260658088800f00d44598002800b193c001c00300220032001c00500060af40044005800e0014001800906d6066c1944005800600240028035001e0144009400f815e003c05f801280230004003400d800e000c00f8008800700d4006800300560052005c011001600d406c80158182004a005c0110032005c01c800b000a072400a40198d6e005e0088008802b043c00a40118022005c2a380df005a0654250830d02c1004606f8010802f1344166854701be0d9c2a0802d052a09445218397002e1b2401482190489005e06f83670686126414a86c90139000e0018094802b000c031401380060132007c0030041003600180148017000c00640078006001a002c0030009002600e80038026003c1f6800b0006002400b801f006d005e004800b0006004c00783ed003e25cc030401186ca1aaa004c00b00121b1c004800b000629ac061802e8013004406180088023005c060800b000629ac0588011009d002606083a5002e01240048034802f005c060803c802f002c0018a6b01860162009c0130016000c0248085002e131c03a4017887200ec129835d057a040418182cd088e263c07982f3006208444fd401380fe004c06180888027002c0018a6b0182011a008c4d100dd003e00780330032002c4f1805e801f006416080170016000c53882cd051a0974018824913a6090a005c3d1001e079c0bf80650276029c009800b0092006c02980bf00fe010403880230021006e1e8800f03ce05fc032813b014e004c02480c301820e940388023011200460d3807c801727cc008800f0092002c0458261004e045c06580970069004600780490016022c50a89890112015c0258054801f012400840038092019c0078069032201b40218049001e01a4066803f0005003e021802500da0edc27c806709a202fc01a801b057209dc00784890a5a0cbc04c848c801f1344056800f0111006e268801b00d602b40448075057a0dac30f84d30bee129c3f88253016901ae15484f300d501b601f806d0049019e01f802500ce01b6036804f93c6013a036c973008d019e060807f12e60094060806180360aa40364043806a00fc021806100f6023427980bf00ed018601f80c10085) (ReplayFast.packedGroup 0 0x800f09a20014060805b001100064ca80110006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17023 : (runProg 6 (evenMask 217) (s17023,get4 s17023 0) p17023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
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
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h38 h52 h74 h82 h85 h99 h104 h108 h116 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := negOk (f:=f) (i:=134) (fun eq => h134 ((endpointIff z 5 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u14 := (R (R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38) u134 134)
  have u22 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38) u134 134)
  have u78 := (R u14 Z671 14)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u22 (R u18 (R u6 Z1107 6) 18) 22)
  have u30 := (R u22 (R u18 (R u6 Z1112 6) 18) 22)
  have u54 := (R u22 (R u18 (R u6 Z1114 6) 18) 22)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s17023 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z7372 u104 104),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z1580 91),Z2855,Z5965⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R Z7676 u24 24),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,(R u37 Z1960 37),Z3200,(R (R Z6452 u24 24) u30 30)⟩,⟨(R u14 Z790 14),(R u37 Z2291 37),Z3433,(R Z6740 u104 104)⟩,⟨Z1247,(R u52 Z2555 52),(R Z4872 u8 8),Z7077⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7433 u24 24),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1646,(R u57 Z2929 57),(R Z6020 u54 54)⟩,⟨⟨(R u74 Z603 74),(R (R Z7710 u30 30) u104 104),(R u74 Z603 74),(R u74 Z603 74)⟩,(R (R Z2037 u8 8) u38 38),Z3259,(R Z6488 u24 24)⟩,⟨(R u18 (R Z907 u2 2) 18),(R Z2350 u38 38),Z3635,(R Z6785 u104 104)⟩,⟨(R (R Z1330 u10 10) u30 30),(R u52 Z2650 52),Z5376,(R (R Z7125 u30 30) u54 54)⟩⟩,⟨⟨⟨Z190,(R (R Z7465 u54 54) u104 104),Z190,Z190⟩,(R Z1761 u97 97),(R u121 Z2981 121),Z6161⟩,⟨⟨(R u14 (R u6 Z680 6) 14),(R Z7756 u54 54),(R u14 (R u6 Z680 6) 14),(R u14 (R u6 Z680 6) 14)⟩,(R u108 (R u74 Z2158 74) 108),Z3277,Z6548⟩,⟨(R (R Z1039 u82 82) u116 116),Z2430,Z3750,(R Z6834 u30 30)⟩,⟨(R u91 Z1393 91),(R u52 Z2667 52),Z5748,(R Z7170 u54 54)⟩⟩,⟨⟨⟨Z385,(R (R Z7638 u24 24) u30 30),Z385,Z385⟩,(R u108 (R u99 Z1853 99) 108),(R u121 Z3138 121),(R Z6303 u24 24)⟩,⟨⟨Z760,Z7836,Z760,Z760⟩,(R u108 Z2259 108),Z3317,(R Z6625 u104 104)⟩,⟨Z1182,Z2465,(R Z4003 u8 8),(R Z6882 u54 54)⟩,⟨(R u85 Z1481 85),Z2793,Z5848,(R Z7338 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7385 u54 54),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1591 91),(R u52 Z2864 52),Z5970⟩,⟨⟨(R u27 Z518 27),(R Z7681 u24 24),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u37 Z1973 37),Z3204,(R (R Z6464 u24 24) u104 104)⟩,⟨Z813,(R u101 Z2311 101),Z3446,Z6764⟩,⟨(R Z1251 u86 86),(R (R Z2589 u82 82) u116 116),(R Z4888 u8 8),(R (R Z7107 u24 24) u30 30)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7439 u30 30),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1650,(R u121 Z2936 121),Z6110⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z7721 u30 30),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,(R u121 Z2102 121),Z3264,(R (R Z6504 u30 30) u104 104)⟩,⟨(R u91 Z971 91),(R Z2377 u78 78),Z3663,Z6791⟩,⟨(R u27 Z1377 27),(R u52 Z2655 52),Z5401,Z7131⟩⟩,⟨⟨⟨Z300,(R Z7476 u54 54),Z300,Z300⟩,(R u99 (R Z1812 u97 97) 99),(R u57 (R u27 Z3015 27) 57),(R Z6245 u24 24)⟩,⟨⟨Z728,Z7762,Z728,Z728⟩,Z2170,Z3282,(R Z6560 u54 54)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z2437,Z3784,Z6842⟩,⟨(R u27 Z1402 27),(R u52 Z2673 52),Z5752,(R Z7296 u30 30)⟩⟩,⟨⟨⟨(R (R Z402 u70 70) u104 104),(R (R Z7644 u24 24) u104 104),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,(R u101 Z1889 101),(R u121 Z3150 121),Z6312⟩,⟨⟨Z768,(R Z7847 u54 54),Z768,Z768⟩,(R u108 Z2265 108),Z3327,Z6665⟩,⟨(R u85 Z1188 85),(R u108 Z2473 108),(R Z4796 u8 8),(R Z7057 u30 30)⟩,⟨(R u85 Z1488 85),(R Z2804 u86 86),Z5853,(R (R Z7345 u30 30) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z7396 u54 54),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u91 Z1598 91),Z2887,Z5992⟩,⟨⟨Z560,(R Z7691 u30 30),Z560,Z560⟩,(R u101 (R u99 Z1997 99) 101),Z3219,(R Z6472 u24 24)⟩,⟨(R Z825 u78 78),(R u101 Z2320 101),Z3539,(R Z6771 u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2594,(R Z4900 u8 8),(R Z7113 u24 24)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z7445 u104 104),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2950 57),Z6132⟩,⟨⟨(R u14 Z619 14),(R Z7726 u30 30),(R u14 Z619 14),(R u14 Z619 14)⟩,(R u108 Z2144 108),Z3268,(R Z6514 u30 30)⟩,⟨(R u91 Z980 91),(R Z2381 u78 78),Z3689,(R Z6823 u24 24)⟩,⟨(R u91 Z1381 91),(R u52 Z2659 52),Z5409,(R Z7146 u104 104)⟩⟩,⟨⟨⟨Z334,Z7481,Z334,Z334⟩,(R u99 (R Z1817 u97 97) 99),(R u121 (R u91 Z3041 91) 121),(R Z6261 u104 104)⟩,⟨⟨Z747,(R Z7803 u104 104),Z747,Z747⟩,(R u108 (R u99 Z2205 99) 108),Z3294,(R Z6606 u104 104)⟩,⟨Z1148,Z2444,Z3840,(R Z6861 u104 104)⟩,⟨(R u91 Z1423 91),(R u101 Z2732 101),Z5775,Z7302⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R Z7650 u24 24),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u101 Z1896 101),Z3192,Z6329⟩,⟨Z773,(R u108 Z2270 108),Z3353,Z6681⟩,⟨Z1199,(R Z2485 u104 104),(R Z4856 u8 8),(R Z7065 u54 54)⟩,⟨Z1533,Z2827,Z5869,(R Z7352 u30 30)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z7428 u24 24),Z88,Z88⟩,Z1642,(R (R Z2908 u104 104) u116 116),Z6005⟩,⟨⟨(R u74 Z593 74),(R Z7696 u30 30),(R u74 Z593 74),(R u74 Z593 74)⟩,(R Z2032 u38 38),Z3247,(R (R Z6482 u24 24) u54 54)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u14 Z2333 14),Z3575,Z6778⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u99 Z2639 99),Z5038,(R Z7118 u30 30)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z7451,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,(R (R Z1737 u2 2) u38 38),(R u121 Z2977 121),Z6145⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R Z7742 u104 104),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,(R u108 Z2154 108),Z3272,(R Z6529 u30 30)⟩,⟨Z1021,Z2406,Z3694,(R Z6828 u24 24)⟩,⟨(R u91 Z1388 91),(R u52 Z2663 52),Z5735,Z7161⟩⟩,⟨⟨⟨(R Z349 u69 69),Z7488,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u52 Z1834 52),(R Z3100 u116 116),(R Z6282 u54 54)⟩,⟨⟨Z754,(R (R Z7809 u54 54) u104 104),Z754,Z754⟩,(R u108 Z2252 108),Z3313,(R Z6612 u104 104)⟩,⟨(R u85 Z1176 85),Z2451,Z3866,Z6873⟩,⟨(R u91 Z1429 91),(R u101 (R u85 Z2745 85) 101),Z5783,(R (R Z7332 u24 24) u30 30)⟩⟩,⟨⟨⟨(R u74 Z488 74),(R (R Z7665 u24 24) u104 104),(R u74 Z488 74),(R u74 Z488 74)⟩,(R u101 Z1937 101),Z3196,Z6341⟩,⟨Z777,(R u108 Z2275 108),Z3385,Z6733⟩,⟨Z1236,(R u121 Z2525 121),(R Z4862 u8 8),(R Z7071 u30 30)⟩,⟨(R (R Z1551 u78 78) u86 86),Z2839,Z5882,(R Z7359 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z7374 u54 54) u104 104),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u91 Z1585 91),Z2856,Z5966⟩,⟨⟨(R u74 Z509 74),(R Z7677 u24 24),(R u74 Z509 74),(R u74 Z509 74)⟩,(R u37 Z1961 37),Z3201,(R Z6456 u24 24)⟩,⟨Z808,(R u101 Z2304 101),Z3437,Z6742⟩,⟨(R Z1248 u86 86),(R u52 (R u18 Z2557 18) 52),(R Z4874 u8 8),(R Z7079 u54 54)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7434 u30 30),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1647,(R u121 Z2931 121),Z6021⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R (R Z7711 u30 30) u104 104),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,(R u57 Z2067 57),Z3260,(R Z6489 u24 24)⟩,⟨(R u27 Z941 27),Z2361,Z3639,Z6787⟩,⟨(R u74 Z1345 74),(R u52 Z2652 52),Z5377,(R Z7126 u30 30)⟩⟩,⟨⟨⟨Z191,(R Z7466 u104 104),Z191,Z191⟩,(R Z1762 u97 97),(R u121 Z2982 121),Z6233⟩,⟨⟨(R u14 (R u6 Z686 6) 14),Z7757,(R u14 (R u6 Z686 6) 14),(R u14 (R u6 Z686 6) 14)⟩,(R u108 (R u74 Z2159 74) 108),Z3278,(R Z6557 u54 54)⟩,⟨(R (R Z1041 u82 82) u116 116),Z2431,Z3754,(R (R Z6836 u30 30) u54 54)⟩,⟨(R u27 Z1397 27),(R u52 Z2670 52),Z5749,(R Z7171 u54 54)⟩⟩,⟨⟨⟨Z387,(R (R (R Z7640 u24 24) u30 30) u54 54),Z387,Z387⟩,(R u108 Z1859 108),(R u121 Z3142 121),(R Z6304 u24 24)⟩,⟨⟨Z764,(R Z7840 u54 54),Z764,Z764⟩,(R u108 Z2260 108),Z3319,(R Z6628 u104 104)⟩,⟨Z1183,(R u108 Z2467 108),(R Z4768 u8 8),Z6883⟩,⟨(R u85 Z1482 85),(R Z2801 u86 86),Z5849,(R (R Z7340 u24 24) u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7386,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1592 91),(R u52 Z2865 52),(R Z5981 u24 24)⟩,⟨⟨(R u91 Z544 91),(R (R Z7685 u24 24) u54 54),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u37 Z1974 37),Z3205,(R Z6469 u24 24)⟩,⟨Z820,(R u101 Z2313 101),Z3463,(R Z6767 u24 24)⟩,⟨(R Z1253 u86 86),(R (R Z2590 u82 82) u116 116),(R Z4890 u8 8),(R Z7108 u24 24)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7441 u30 30) u54 54),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1651,(R u121 Z2939 121),(R Z6121 u24 24)⟩,⟨⟨(R u108 Z609 108),(R Z7722 u30 30),(R u108 Z609 108),(R u108 Z609 108)⟩,(R Z2112 u97 97),Z3265,(R Z6509 u30 30)⟩,⟨(R u91 Z973 91),(R Z2378 u78 78),Z3665,(R (R Z6818 u24 24) u30 30)⟩,⟨(R u91 Z1378 91),(R u52 Z2656 52),Z5404,Z7132⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z7477,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u99 (R Z1813 u97 97) 99),(R u121 (R u91 Z3029 91) 121),(R Z6246 u24 24)⟩,⟨⟨Z733,(R Z7766 u54 54),Z733,Z733⟩,(R u108 (R u99 Z2198 99) 108),Z3283,Z6561⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z2438,Z3799,(R Z6845 u54 54)⟩,⟨(R u27 Z1404 27),Z2700,Z5770,Z7297⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u104 104),(R Z7646 u24 24),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,(R u101 Z1891 101),Z3158,(R Z6317 u104 104)⟩,⟨⟨Z770,Z7848,Z770,Z770⟩,(R u108 Z2267 108),Z3337,Z6668⟩,⟨(R u85 Z1190 85),(R u108 Z2474 108),(R Z4797 u8 8),Z7058⟩,⟨(R u85 Z1493 85),(R Z2805 u86 86),Z5854,(R Z7347 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z7423 u24 24) u30 30),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1606,Z2889,(R Z5997 u104 104)⟩,⟨⟨Z565,(R Z7692 u30 30),Z565,Z565⟩,(R u101 Z1998 101),Z3239,(R Z6473 u24 24)⟩,⟨(R Z826 u78 78),(R u101 Z2322 101),Z3542,Z6773⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z2620 u35 35),(R Z4901 u8 8),(R (R Z7115 u24 24) u54 54)⟩⟩,⟨⟨⟨Z141,Z7447,Z141,Z141⟩,Z1712,(R u121 Z2973 121),(R Z6137 u104 104)⟩,⟨⟨(R Z644 u5 5),(R (R Z7730 u30 30) u54 54),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u108 Z2145 108),Z3269,(R Z6515 u30 30)⟩,⟨Z989,Z2382,Z3690,(R Z6824 u24 24)⟩,⟨(R u91 Z1383 91),(R u52 Z2660 52),Z5412,(R (R Z7149 u54 54) u104 104)⟩⟩,⟨⟨⟨Z335,Z7482,Z335,Z335⟩,Z1818,(R Z3075 u44 44),(R Z6264 u104 104)⟩,⟨⟨Z751,(R (R Z7805 u54 54) u104 104),Z751,Z751⟩,(R u99 Z2207 99),Z3303,(R Z6608 u104 104)⟩,⟨(R (R Z1170 u21 21) u24 24),Z2445,Z3854,Z6869⟩,⟨(R u91 Z1424 91),(R u101 Z2734 101),Z5776,(R Z7304 u54 54)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z7651 u24 24),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u101 Z1901 101),Z3193,(R Z6337 u54 54)⟩,⟨Z774,(R u108 Z2271 108),Z3359,(R Z6701 u54 54)⟩,⟨Z1233,(R u121 Z2516 121),(R Z4857 u8 8),Z7066⟩,⟨Z1539,Z2830,Z5870,(R Z7354 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z7429 u24 24),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1643,(R (R Z2910 u104 104) u116 116),Z6008⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R (R Z7706 u30 30) u104 104),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,(R (R Z2033 u8 8) u38 38),Z3251,(R (R Z6483 u24 24) u54 54)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u14 Z2342 14),Z3613,(R Z6781 u24 24)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z2642 u116 116),Z5333,(R (R Z7120 u30 30) u104 104)⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z7452,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,Z1752,(R u121 Z2978 121),Z6149⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R (R Z7745 u54 54) u104 104),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,(R u108 Z2155 108),Z3273,(R Z6530 u30 30)⟩,⟨Z1032,Z2407,Z3696,(R Z6829 u30 30)⟩,⟨(R u91 Z1389 91),(R u52 Z2664 52),Z5736,Z7162⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R Z7633 u24 24) u30 30),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u52 Z1837 52),(R u121 Z3132 121),Z6285⟩,⟨⟨Z755,(R Z7811 u104 104),Z755,Z755⟩,(R u108 Z2253 108),Z3314,(R (R Z6618 u54 54) u104 104)⟩,⟨(R u85 Z1177 85),Z2455,Z3868,Z6876⟩,⟨(R u91 Z1430 91),(R u101 (R u85 Z2746 85) 101),Z5785,(R Z7333 u24 24)⟩⟩,⟨⟨⟨(R u74 Z499 74),(R (R Z7666 u24 24) u104 104),(R u74 Z499 74),(R u74 Z499 74)⟩,(R u101 Z1939 101),Z3197,Z6342⟩,⟨(R u14 Z778 14),Z2276,Z3386,(R Z6736 u24 24)⟩,⟨Z1237,(R u121 Z2529 121),(R Z4864 u8 8),Z7072⟩,⟨(R (R Z1552 u78 78) u86 86),Z2845,(R Z5922 u104 104),Z7360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7375 u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1586 91),Z2858,Z5968⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R (R Z7679 u24 24) u54 54),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,(R u37 Z1962 37),Z3202,(R (R Z6461 u24 24) u104 104)⟩,⟨Z811,(R u101 Z2307 101),Z3441,Z6743⟩,⟨(R Z1249 u86 86),Z2573,(R Z4885 u8 8),Z7080⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7436 u30 30) u104 104),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1648,(R u121 Z2932 121),Z6105⟩,⟨⟨(R u74 Z605 74),(R Z7718 u30 30),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u121 Z2093 121),Z3262,(R (R Z6501 u30 30) u104 104)⟩,⟨(R u91 Z964 91),Z2372,Z3641,Z6788⟩,⟨(R u74 Z1352 74),(R u52 Z2653 52),Z5378,(R Z7127 u30 30)⟩⟩,⟨⟨⟨Z192,(R Z7467 u104 104),Z192,Z192⟩,(R Z1763 u97 97),(R u57 (R u27 Z3003 27) 57),Z6234⟩,⟨⟨Z724,(R Z7760 u54 54),Z724,Z724⟩,(R u74 Z2161 74),Z3279,(R Z6558 u54 54)⟩,⟨(R u85 Z1079 85),Z2433,Z3756,(R Z6837 u30 30)⟩,⟨(R u27 Z1398 27),(R u52 Z2671 52),Z5750,Z7172⟩⟩,⟨⟨⟨Z396,(R (R Z7641 u24 24) u30 30),Z396,Z396⟩,(R u37 Z1885 37),(R u121 Z3143 121),(R Z6305 u30 30)⟩,⟨⟨Z765,Z7842,Z765,Z765⟩,(R u108 Z2261 108),Z3321,(R Z6662 u54 54)⟩,⟨Z1184,(R u108 Z2468 108),(R Z4777 u8 8),Z7053⟩,⟨Z1483,(R Z2802 u86 86),Z5850,(R Z7342 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7387,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1596 91),Z2867,(R Z5984 u24 24)⟩,⟨⟨(R u91 Z550 91),(R (R Z7686 u24 24) u54 54),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u101 (R u99 Z1995 99) 101),Z3207,(R Z6470 u24 24)⟩,⟨Z821,(R u101 Z2316 101),Z3465,(R Z6768 u30 30)⟩,⟨Z1254,(R (R Z2591 u82 82) u116 116),(R Z4898 u8 8),(R (R Z7110 u24 24) u104 104)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z7442 u30 30),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,Z1652,(R u121 Z2942 121),(R Z6124 u24 24)⟩,⟨⟨(R u108 Z610 108),(R (R Z7724 u30 30) u54 54),(R u108 Z610 108),(R u108 Z610 108)⟩,Z2117,Z3266,(R Z6510 u30 30)⟩,⟨(R u91 Z977 91),(R Z2379 u78 78),Z3666,(R Z6819 u24 24)⟩,⟨(R u91 Z1379 91),(R u52 Z2657 52),Z5405,(R Z7134 u54 54)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z7478,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u99 (R Z1814 u97 97) 99),(R u121 (R u91 Z3038 91) 121),(R Z6247 u24 24)⟩,⟨⟨Z739,(R Z7767 u54 54),Z739,Z739⟩,(R u108 (R u99 Z2201 99) 108),Z3284,Z6564⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z2439,Z3823,(R Z6857 u104 104)⟩,⟨(R u91 Z1421 91),(R u37 Z2714 37),Z5772,(R Z7299 u104 104)⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),(R Z7647 u24 24),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,(R u101 Z1892 101),Z3186,(R Z6320 u104 104)⟩,⟨⟨Z771,(R Z7852 u54 54),Z771,Z771⟩,(R u108 Z2268 108),Z3351,(R Z6677 u54 54)⟩,⟨Z1193,Z2477,(R Z4798 u8 8),(R Z7060 u104 104)⟩,⟨Z1496,Z2806,Z5857,(R Z7348 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7424 u24 24),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1635,Z2894,(R Z5998 u104 104)⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z7694 u30 30) u54 54),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,(R u101 Z1999 101),Z3245,(R Z6476 u24 24)⟩,⟨(R Z829 u78 78),Z2325,Z3564,(R Z6776 u54 54)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u99 Z2632 99),(R Z4902 u8 8),(R Z7116 u24 24)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z7448,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,(R (R Z1734 u2 2) u38 38),(R u121 Z2974 121),(R Z6138 u104 104)⟩,⟨⟨Z660,(R (R Z7731 u30 30) u54 54),Z660,Z660⟩,(R u74 Z2150 74),Z3270,(R Z6516 u30 30)⟩,⟨(R u18 Z992 18),Z2403,Z3691,(R (R Z6826 u24 24) u54 54)⟩,⟨(R u91 Z1385 91),(R u52 Z2661 52),Z5665,Z7158⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z7486 u54 54),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u52 Z1830 52),(R u108 Z3090 108),Z6269⟩,⟨⟨Z752,(R Z7806 u104 104),Z752,Z752⟩,(R u108 Z2250 108),Z3305,(R Z6609 u104 104)⟩,⟨(R Z1173 u24 24),Z2449,Z3861,(R Z6871 u54 54)⟩,⟨(R u91 Z1425 91),(R u101 (R u85 Z2736 85) 101),Z5779,Z7305⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z7661 u24 24) u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3194,(R Z6338 u54 54)⟩,⟨Z775,(R u108 Z2272 108),Z3382,Z6709⟩,⟨Z1234,(R u121 Z2519 121),(R Z4858 u8 8),Z7067⟩,⟨(R (R Z1547 u78 78) u86 86),Z2831,Z5871,Z7356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z7431 u24 24) u54 54),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1644,(R (R Z2911 u104 104) u116 116),Z6009⟩,⟨⟨(R u108 Z598 108),(R (R Z7707 u30 30) u104 104),(R u108 Z598 108),(R u108 Z598 108)⟩,(R (R Z2034 u8 8) u38 38),Z3257,(R (R Z6484 u24 24) u54 54)⟩,⟨(R u22 (R u18 Z884 18) 22),(R u14 Z2345 14),Z3632,(R Z6782 u30 30)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u52 Z2648 52),Z5366,(R Z7122 u30 30)⟩⟩,⟨⟨⟨Z188,(R Z7462 u104 104),Z188,Z188⟩,(R Z1759 u97 97),(R u121 Z2979 121),(R Z6158 u54 54)⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z7746 u104 104),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R u108 (R u74 Z2156 74) 108),Z3274,(R Z6531 u30 30)⟩,⟨(R (R Z1037 u82 82) u116 116),Z2424,Z3713,(R (R Z6831 u30 30) u104 104)⟩,⟨(R u91 Z1390 91),(R u52 Z2665 52),Z5737,(R Z7164 u54 54)⟩⟩,⟨⟨⟨(R Z352 u69 69),(R (R (R Z7635 u24 24) u30 30) u104 104),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u108 (R u99 Z1846 99) 108),(R u121 Z3136 121),(R Z6301 u24 24)⟩,⟨⟨Z758,(R Z7834 u54 54),Z758,Z758⟩,(R u108 Z2254 108),Z3315,(R (R Z6620 u54 54) u104 104)⟩,⟨(R u85 Z1178 85),(R u108 Z2462 108),Z3875,Z6877⟩,⟨(R u85 Z1475 85),Z2781,Z5845,(R (R Z7335 u24 24) u104 104)⟩⟩,⟨⟨⟨(R (R u74 Z506 74) u78 78),(R Z7673 u24 24),(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,(R (R Z1957 u70 70) u104 104),Z3198,(R (R Z6449 u24 24) u30 30)⟩,⟨(R u14 Z781 14),(R u37 Z2278 37),Z3390,(R Z6737 u30 30)⟩,⟨Z1245,Z2541,(R Z4865 u8 8),(R Z7074 u104 104)⟩,⟨(R u27 Z1558 27),Z2850,Z5930,Z7361⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7383,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1590 91),Z2859,Z5969⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R Z7680 u24 24),(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,(R u37 Z1972 37),Z3203,(R (R Z6462 u24 24) u104 104)⟩,⟨Z812,(R u101 Z2310 101),Z3445,(R Z6745 u54 54)⟩,⟨(R Z1250 u86 86),Z2584,(R Z4887 u8 8),Z7081⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z7438 u30 30),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,Z1649,(R u121 Z2933 121),Z6109⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R (R Z7720 u30 30) u54 54),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,(R u121 Z2100 121),Z3263,(R (R Z6502 u30 30) u104 104)⟩,⟨(R u91 Z967 91),Z2376,Z3661,(R Z6790 u54 54)⟩,⟨(R Z1355 u82 82),(R u52 Z2654 52),Z5379,(R Z7129 u104 104)⟩⟩,⟨⟨⟨Z193,Z7474,Z193,Z193⟩,(R u99 Z1799 99),(R u57 (R u27 Z3014 27) 57),Z6236⟩,⟨⟨Z726,Z7761,Z726,Z726⟩,(R u74 Z2162 74),Z3281,(R Z6559 u54 54)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z2435,Z3763,(R Z6838 u30 30)⟩,⟨(R u27 Z1400 27),(R u52 Z2672 52),Z5751,(R Z7295 u24 24)⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z7642 u24 24) u30 30),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z3144 121),Z6310⟩,⟨⟨Z766,(R Z7846 u54 54),Z766,Z766⟩,(R u108 Z2263 108),Z3326,(R Z6664 u54 54)⟩,⟨(R u85 Z1186 85),Z2471,(R Z4789 u8 8),(R Z7056 u24 24)⟩,⟨(R u85 Z1487 85),(R Z2803 u86 86),Z5851,(R Z7343 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7389 u54 54),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1597 91),(R u52 Z2876 52),(R Z5985 u30 30)⟩,⟨⟨(R u91 Z557 91),(R (R Z7689 u30 30) u104 104),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u101 (R u99 Z1996 99) 101),Z3211,(R Z6471 u24 24)⟩,⟨(R Z824 u78 78),(R u101 Z2317 101),Z3495,Z6769⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z2593 u82 82) u116 116),(R Z4899 u8 8),(R Z7112 u24 24)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z7443 u30 30),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,Z1654,(R u121 Z2945 121),(R Z6125 u30 30)⟩,⟨⟨Z618,(R Z7725 u30 30),Z618,Z618⟩,(R (R Z2140 u10 10) u44 44),Z3267,(R Z6513 u30 30)⟩,⟨(R u91 Z979 91),(R Z2380 u78 78),Z3670,(R (R Z6821 u24 24) u104 104)⟩,⟨(R u91 Z1380 91),(R u52 Z2658 52),Z5408,Z7135⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z7480 u54 54),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u99 (R Z1815 u97 97) 99),(R u121 (R u91 Z3040 91) 121),(R Z6249 u30 30)⟩,⟨⟨Z742,Z7768,Z742,Z742⟩,(R u108 Z2203 108),Z3291,(R Z6605 u104 104)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z2443,Z3824,(R (R Z6860 u54 54) u104 104)⟩,⟨(R u91 Z1422 91),(R u101 Z2729 101),Z5774,Z7301⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z7649 u24 24) u54 54),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u101 Z1895 101),Z3188,Z6325⟩,⟨Z772,(R u108 Z2269 108),Z3352,(R Z6679 u54 54)⟩,⟨Z1194,(R u108 Z2480 108),(R Z4855 u8 8),Z7063⟩,⟨Z1530,Z2810,Z5863,(R (R Z7350 u30 30) u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z7426 u24 24) u104 104),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1640,Z2900,(R Z6000 u104 104)⟩,⟨⟨(R u74 Z592 74),(R Z7695 u30 30),(R u74 Z592 74),(R u74 Z592 74)⟩,(R u101 Z2000 101),Z3246,(R (R Z6481 u24 24) u54 54)⟩,⟨Z830,Z2329,Z3572,Z6777⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u99 Z2636 99),(R Z4903 u8 8),(R Z7117 u24 24)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),(R Z7450 u54 54),(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,(R (R Z1735 u2 2) u38 38),(R u121 Z2976 121),(R Z6140 u104 104)⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R Z7732 u30 30),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,(R u74 Z2152 74),Z3271,(R Z6525 u30 30)⟩,⟨(R u52 (R u18 Z1005 18) 52),Z2404,Z3692,(R Z6827 u24 24)⟩,⟨(R u91 Z1387 91),(R u52 Z2662 52),Z5734,(R Z7160 u54 54)⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z7487 u54 54),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1831,(R u108 Z3097 108),Z6273⟩,⟨⟨Z753,(R Z7807 u104 104),Z753,Z753⟩,(R u108 Z2251 108),Z3312,(R Z6610 u104 104)⟩,⟨(R u85 Z1175 85),Z2450,Z3863,Z6872⟩,⟨(R u91 Z1428 91),(R u101 (R u85 Z2742 85) 101),Z5780,Z7306⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R (R Z7664 u24 24) u54 54) u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u101 Z1936 101),Z3195,(R Z6339 u54 54)⟩,⟨Z776,(R u108 Z2274 108),Z3384,Z6732⟩,⟨Z1235,(R u121 Z2523 121),(R Z4861 u8 8),(R Z7070 u24 24)⟩,⟨(R (R Z1550 u78 78) u86 86),Z2837,Z5872,Z7357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z7432 u24 24),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1645,(R u57 Z2916 57),(R Z6018 u54 54)⟩,⟨⟨(R u74 Z602 74),(R (R (R Z7709 u30 30) u54 54) u104 104),(R u74 Z602 74),(R u74 Z602 74)⟩,(R (R Z2035 u8 8) u38 38),Z3258,(R Z6485 u24 24)⟩,⟨(R u22 (R u18 Z896 18) 22),(R u14 Z2348 14),Z3633,Z6783⟩,⟨Z1307,(R u52 Z2649 52),Z5375,(R Z7123 u30 30)⟩⟩,⟨⟨⟨Z189,(R Z7463 u104 104),Z189,Z189⟩,(R Z1760 u97 97),(R u121 Z2980 121),(R Z6160 u54 54)⟩,⟨⟨(R u14 (R u6 Z673 6) 14),Z7754,(R u14 (R u6 Z673 6) 14),(R u14 (R u6 Z673 6) 14)⟩,(R u108 Z2157 108),Z3275,(R Z6532 u30 30)⟩,⟨(R (R Z1038 u82 82) u116 116),Z2429,Z3743,(R Z6833 u30 30)⟩,⟨(R u91 Z1392 91),(R u52 Z2666 52),Z5747,Z7165⟩⟩,⟨⟨⟨Z384,(R (R Z7637 u24 24) u30 30),Z384,Z384⟩,(R u99 Z1848 99),(R u121 Z3137 121),(R Z6302 u24 24)⟩,⟨⟨Z759,Z7835,Z759,Z759⟩,(R u108 Z2258 108),Z3316,(R Z6621 u104 104)⟩,⟨Z1180,Z2464,Z3881,(R Z6881 u54 54)⟩,⟨Z1476,Z2784,Z5847,(R Z7337 u24 24)⟩⟩,⟨⟨⟨(R (R u74 Z507 74) u78 78),(R (R Z7675 u24 24) u54 54),(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,Z1958,Z3199,(R (R Z6450 u24 24) u30 30)⟩,⟨(R u14 Z789 14),(R u37 Z2290 37),Z3432,Z6738⟩,⟨Z1246,(R u52 Z2544 52),(R Z4869 u8 8),Z7076⟩,⟨(R u27 Z1570 27),Z2853,Z5946,(R Z7371 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17023 ok17023)
