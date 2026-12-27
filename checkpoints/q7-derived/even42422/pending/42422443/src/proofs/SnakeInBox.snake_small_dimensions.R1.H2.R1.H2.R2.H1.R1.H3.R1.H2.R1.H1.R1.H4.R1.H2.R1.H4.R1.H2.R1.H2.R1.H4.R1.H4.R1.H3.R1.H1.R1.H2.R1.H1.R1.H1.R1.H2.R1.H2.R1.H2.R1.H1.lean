import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s39503 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14167680481138641207360) (lf 87970057289736) (lf 57349)) (node (lf 15235063971) (lf 1008913529384468508) (lf 8560280130087163756576) (lf 15235063971)) (node (lf 1630279) (lf 139648446742556) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 9150611973642008690728) (lf 15772442787) (lf 15772442787))) (node (node (lf 756688309476966532) (lf 3244321) (lf 1062937480237678604) (lf 756688309476966532)) (node (lf 1342097980676988962) (lf 878304193461829676) (lf 129757942218856) (lf 1342097980676988962)) (node (lf 14698569875) (lf 109964048269376) (lf 14698569875) (lf 14698569875)) (node (lf 16712016041) (lf 7822284277342989189172) (lf 16712016041) (lf 16712016041))) (node (node (lf 10671546515) (lf 3375457) (lf 972855590743392270) (lf 10671546515)) (node (lf 167130062749736) (lf 954865384912748602) (lf 167130062749736) (lf 167130062749736)) (node (lf 119311441764553) (lf 8265105198911463276568) (lf 119311441764553) (lf 119311441764553)) (node (lf 2007267) (lf 9150612004428334268512) (lf 2007267) (lf 2007267))) (node (node (lf 121506840682645) (lf 13423370312) (lf 8560289130689348747284) (lf 121506840682645)) (node (lf 104466155454634) (lf 1117010368419266646) (lf 104466155454634) (lf 104466155454634)) (node (lf 140202833862815) (lf 8412670146501176623132) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523849851) (lf 13289021510) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1335435) (lf 17249018081) (lf 129751499767816) (lf 1335435)) (node (lf 125905692598437) (lf 837756401438113822) (lf 8560280132286187012132) (lf 125905692598437)) (node (lf 57729796874311) (lf 102265856147496) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099008067021611234) (lf 7896044227642150830124) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 95668115988618) (lf 3326251) (lf 1044928579017981964) (lf 95668115988618)) (node (lf 7315234859) (lf 1135001673426501676) (lf 8191345275000580702288) (lf 7315234859)) (node (lf 9003002018649834406036) (lf 139651399532616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 15906726117) (lf 8265006138411358617658) (lf 15906726117) (lf 15906726117))) (node (node (lf 84628054252200188107194376) (lf 3195245) (lf 122055320911886) (lf 84628054252200188107194376)) (node (lf 1098979476296319124) (lf 954870336271843392) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709622395033) (lf 7379454319987958022172) (lf 123709622395033) (lf 123709622395033)) (node (lf 8121131093) (lf 1044933528968298504) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521357582479) (lf 17047249022) (lf 15570108442) (lf 88521357582479)) (node (lf 4362510365) (lf 1035953271707844708) (lf 4362510365) (lf 4362510365)) (node (lf 70925010329689) (lf 9371981903129110954012) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926889492573) (lf 17181335680) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 90169886703749) (lf 3326217) (lf 990869989521211404) (lf 90169886703749)) (node (lf 11342766243) (lf 1144021518340046878) (lf 9445705836725881471018) (lf 11342766243)) (node (lf 119311039013001) (lf 117659287601196) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266394310) (lf 9371909854331165917228) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 83418980840616371656237074) (lf 3178813) (lf 999907975236206604) (lf 83418980840616371656237074)) (node (lf 129753983303844) (lf 1008901983371526190) (lf 129753983303844) (lf 129753983303844)) (node (lf 122609976631495) (lf 139653010145376) (lf 122609976631495) (lf 122609976631495)) (node (lf 16040943847) (lf 8486466149786613104704) (lf 16040943847) (lf 16040943847))) (node (node (lf 7969714099905612644488) (lf 3506553) (lf 720657306387431444) (lf 7969714099905612644488)) (node (lf 1564839) (lf 954873085252239432) (lf 1564839) (lf 1564839)) (node (lf 53332555767837) (lf 6862972507520915324956) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547829) (lf 127555362160652) (lf 16443547829) (lf 16443547829))) (node (node (lf 35736342749209) (lf 954870333587488792) (lf 1062977062656868378) (lf 35736342749209)) (node (lf 4228341791) (lf 1144052856904466556) (lf 4228341791) (lf 4228341791)) (node (lf 106390194929471083827036192) (lf 8264925063722461151272) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1139548161054703836) (lf 1153051258992459884) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355901063) (lf 3277077) (lf 114354578210828) (lf 13355901063)) (node (lf 7046766601) (lf 1008898684836642856) (lf 140751448047696) (lf 7046766601)) (node (lf 893009) (lf 139649654702126) (lf 893009) (lf 893009)) (node (lf 13282128667113555558440) (lf 8265006131814288850990) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136348821) (lf 3342673) (lf 1062970465587003404) (lf 117110136348821)) (node (lf 131404458745999) (lf 963869285632622644) (lf 131404458745999) (lf 131404458745999)) (node (lf 53332287348761) (lf 9150359763266782461976) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248919785) (lf 9150593976835685220424) (lf 17248919785) (lf 17248919785))) (node (node (lf 15944730714125) (lf 13087506460) (lf 8560027921910960783380) (lf 15944730714125)) (node (lf 8120639513) (lf 963886881576763476) (lf 8120639513) (lf 8120639513)) (node (lf 1135028616763703452) (lf 8412553052910864777244) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 113643491687329514818043960) (lf 129754385448986) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 123705863954585) (lf 774704907143184412) (lf 122056528871456) (lf 123705863954585)) (node (lf 4362592289) (lf 139648178307096) (lf 4362592289) (lf 4362592289)) (node (lf 123709890896033) (lf 8265042157312772997160) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445881521099733975230) (lf 5460875831733246869512) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 286727) (lf 141304359002305) (lf 8560027915313891016712) (lf 286727)) (node (lf 29140078370853) (lf 1116978478823964700) (lf 7674611236765148987428) (lf 29140078370853)) (node (lf 1468229558448218118) (lf 105563719991326) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 64328477483045) (lf 9372062974519473537064) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 900812294652502150) (lf 3178789) (lf 891802890870751244) (lf 900812294652502150)) (node (lf 129204361732267) (lf 900827139401121836) (lf 140753327095916) (lf 129204361732267)) (node (lf 12544308438262711230546) (lf 125357211287616) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16040960235) (lf 9298023803242437673012) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429642887) (lf 3514795) (lf 6272613639069771235342) (lf 14429642887)) (node (lf 1482931) (lf 1008913531397734458) (lf 1482931) (lf 1482931)) (node (lf 136904298930391) (lf 9150593950447406153752) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023635) (lf 9298276029010826690656) (lf 2023635) (lf 2023635))) (node (node (lf 14765236372) (lf 14362894422) (lf 972865486348091418) (lf 14765236372)) (node (lf 1126004372998078634) (lf 1144031966183538774) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140202699579551) (lf 9371900838335818137628) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599019) (lf 13959618640) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597603) (lf 3219847) (lf 7969930263337716285448) (lf 1597603)) (node (lf 99517413499013) (lf 900806796221415454) (lf 120957688315946) (lf 99517413499013)) (node (lf 57729259986953) (lf 117659019165736) (lf 57729259986953) (lf 57729259986953)) (node (lf 1099008067021611172) (lf 8265006130714777223212) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1812111379) (lf 3260721) (lf 13288128524) (lf 1812111379)) (node (lf 368677) (lf 810743599766863918) (lf 8191345279398627213400) (lf 368677)) (node (lf 1761367) (lf 136353669906516) (lf 1761367) (lf 1761367)) (node (lf 139104127639725) (lf 9298059835337991585850) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 119307817394327) (lf 3260783) (lf 140747018862606) (lf 119307817394327)) (node (lf 466967) (lf 1008913531800387648) (lf 466967) (lf 466967)) (node (lf 9150593986187843240088) (lf 8486258964412544385052) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 8389566517) (lf 1153019920025387016) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365609119) (lf 878294296514854936) (lf 990900775847247898) (lf 122608365609119)) (node (lf 3557138461) (lf 1144039659006836836) (lf 3557138461) (lf 3557138461)) (node (lf 70925010329633) (lf 9371702681051725103134) (lf 70925010329633) (lf 70925010329633)) (node (lf 114852675792889672658419804) (lf 1112516664597741638) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1543626759) (lf 3260685) (lf 81365605449740) (lf 1543626759)) (node (lf 11745419427) (lf 878297596123529256) (lf 120959567364166) (lf 11745419427)) (node (lf 972891882211819656) (lf 136350985551916) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9076870067985174806694) (lf 9371954890327439704108) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516071190675) (lf 3547567) (lf 990906273405468684) (lf 99516071190675)) (node (lf 7449468971) (lf 1116988374428614702) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571270) (lf 136354877866086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16040911023) (lf 9150593972437638709312) (lf 16040911023) (lf 16040911023))) (node (node (lf 7969822190145161560200) (lf 3391869) (lf 990873288056193044) (lf 7969822190145161560200)) (node (lf 2023591) (lf 1008916280780783688) (lf 2023591) (lf 2023591)) (node (lf 139103322218715) (lf 8412499009715336232988) (lf 139103322218715) (lf 139103322218715)) (node (lf 1040503) (lf 806237801317482510) (lf 1040503) (lf 1040503))) (node (node (lf 53328528777241) (lf 1008913529116033048) (lf 8117306070738196004896) (lf 53328528777241)) (node (lf 12953575611) (lf 94568200896536) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490653) (lf 9371729708147047514152) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634747998) (lf 74768535617544) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 40134926082057) (lf 3490073) (lf 127550328356876) (lf 40134926082057)) (node (lf 128104447402121) (lf 1035920282600914984) (lf 129756868477016) (lf 128104447402121)) (node (lf 892941) (lf 123157382692916) (lf 892941) (lf 892941)) (node (lf 128108608659625) (lf 9150485876150976970798) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7822230218758660702340) (lf 3359063) (lf 1062971565098647564) (lf 7822230218758660702340)) (node (lf 1071961176664260750) (lf 1026919680415924276) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332287332425) (lf 7896044216647034552344) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753462198504) (lf 9150611991234194735176) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 51129237069837) (lf 13087604776) (lf 108861583835156) (lf 51129237069837)) (node (lf 16711622837) (lf 1026937276360065108) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001951) (lf 7379562406379015110684) (lf 53332690001951) (lf 53332690001951)) (node (lf 136905641238745) (lf 1112507865954451488) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 123708011454621) (lf 878300893853155356) (lf 140748226822176) (lf 123708011454621)) (node (lf 8657575969) (lf 95667980976156) (lf 8657575969) (lf 8657575969)) (node (lf 141302345441441) (lf 7896161319033439420456) (lf 141302345441441) (lf 141302345441441)) (node (lf 70927023841401) (lf 5903624711100845686792) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1204357) (lf 17249067201) (lf 7969759126551875895304) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1144000076588236828) (lf 118758262374436) (lf 88255274378863047984037892)) (node (lf 127008023044231) (lf 123155906297886) (lf 127008023044231) (lf 127008023044231)) (node (lf 13134604257418382426148) (lf 7379481350381815316524) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1206988891270258692) (lf 3375401) (lf 1044925280483049484) (lf 1206988891270258692)) (node (lf 8633859947400709554314) (lf 1008900883859898412) (lf 9445669823322025230406) (lf 8633859947400709554314)) (node (lf 119311307530389) (lf 139650862661696) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846282987) (lf 8486511179185817124916) (lf 16846282987) (lf 16846282987))) (node (node (lf 18143619751945) (lf 3457381) (lf 90169483231246) (lf 18143619751945)) (node (lf 1482805) (lf 1116994971498381370) (lf 1482805) (lf 1482805)) (node (lf 136903762043033) (lf 7895918118056491204636) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056371) (lf 9372063008604333998182) (lf 2056371) (lf 2056371))) (node (node (lf 52229017165851) (lf 15302418532) (lf 11006148634) (lf 52229017165851)) (node (lf 8389140539) (lf 1035951072684589152) (lf 8389140539) (lf 8389140539)) (node (lf 1144037465621446814) (lf 8486511165991677591580) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17114816731) (lf 16577691740) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 8707908112678497615880) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 1008893187278503966) (lf 130853293113386) (lf 8412526040113757855906)) (node (lf 57730333745161) (lf 136350717116456) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214782563847118798886) (lf 8265042159511796252716) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 945853788350218387) (lf 3391797) (lf 14898937868) (lf 945853788350218387)) (node (lf 892973) (lf 864786795295408174) (lf 8781650099156684619868) (lf 892973)) (node (lf 103367511432038939215151126) (lf 126458199326806) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104127590573) (lf 8265042170506912530496) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 119307817394325) (lf 3482023) (lf 8191327224318187470862) (lf 119307817394325)) (node (lf 1515699) (lf 1035935129564659776) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 6641602571436743295004) (lf 14967087323) (lf 14967087323)) (node (lf 16980582645) (lf 417804) (lf 16980582645) (lf 16980582645))) (node (node (lf 999887088878010510) (lf 878300893584719896) (lf 990906273405468698) (lf 999887088878010510)) (node (lf 11658630516849915559964) (lf 1135033563021803622) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 70925010313297) (lf 9371720695450234617886) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224719085) (lf 1153040263876182104) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4765048839) (lf 3211535) (lf 972858889278226444) (lf 4765048839)) (node (lf 15503515783) (lf 864783496760524840) (lf 130855172161606) (lf 15503515783)) (node (lf 1044953874766045320) (lf 105564793733166) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 57731273498665) (lf 9298276000423524368428) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117110136283283) (lf 3260743) (lf 990910671452045324) (lf 117110136283283)) (node (lf 61026049810447) (lf 1144021519413788718) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076798001593970114710) (lf 139654620758136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140203773452463) (lf 9372081002112122585152) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1270046982769180699) (lf 3441023) (lf 7674566191972782178324) (lf 1270046982769180699)) (node (lf 4362543157) (lf 1035937878545055816) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766813) (lf 6862999529118679597084) (lf 139103053766813) (lf 139103053766813)) (node (lf 2089207) (lf 1153019920428040206) (lf 2089207) (lf 2089207))) (node (node (lf 10625756950164884652056) (lf 1035935126880305176) (lf 7969759139746015428640) (lf 10625756950164884652056)) (node (lf 12819325103) (lf 105563317338136) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179297) (lf 9297969753449839362088) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304358985951) (lf 891787497707765768) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 9740205152083657170950) (lf 3244315) (lf 738678302235164684) (lf 9740205152083657170950)) (node (lf 828755251310133384) (lf 1135014319756378152) (lf 127558113624156) (lf 828755251310133384)) (node (lf 15034097864) (lf 105565599039546) (lf 15034097864) (lf 15034097864)) (node (lf 136904835915977) (lf 8486529190285791756334) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2080579607) (lf 3490135) (lf 5903624714399380570126) (lf 2080579607)) (node (lf 4362461229) (lf 1116991672963498036) (lf 4362461229) (lf 4362461229)) (node (lf 66526426865689) (lf 9298023787849274884120) (lf 66526426865689) (lf 66526426865689)) (node (lf 140753327947984) (lf 8412679184486756958292) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 51129505521685) (lf 13087653934) (lf 122055723565076) (lf 51129505521685)) (node (lf 12416524441) (lf 1135023663659057236) (lf 12416524441) (lf 12416524441)) (node (lf 1576312652513853470) (lf 9298023790048298139676) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141303956185273) (lf 16577232932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8265006124671624773784) (lf 878307490923020316) (lf 9445669802431304302624) (lf 8265006124671624773784)) (node (lf 140750441922744) (lf 109961632350236) (lf 140750441922744) (lf 140750441922744)) (node (lf 9445746397715736690848) (lf 8265105207707556298792) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 70927023808577) (lf 8117233999950018412552) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1204359) (lf 141304224751809) (lf 118756383326216) (lf 1204359)) (node (lf 99517413499043) (lf 783713205909569566) (lf 129753378816036) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 139648580960286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134706081112293) (lf 7084360466799689891884) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 148437157003279) (lf 3162411) (lf 891806189405683724) (lf 148437157003279)) (node (lf 1417261) (lf 1035922481624170540) (lf 8117540284307098763344) (lf 1417261)) (node (lf 134704738771093) (lf 125357748158536) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224444023324234498218) (lf 9298194940028278063156) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 84628054144109948558278664) (lf 3424615) (lf 108861181181966) (lf 84628054144109948558278664)) (node (lf 134702591025317) (lf 1144016569262653498) (lf 134702591025317) (lf 134702591025317)) (node (lf 136903762026697) (lf 9371657643955939688476) (lf 136903762026697) (lf 136903762026697)) (node (lf 9224480056518695862450) (lf 135798813048840) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52228882915351) (lf 16644595832) (lf 13959299098) (lf 52228882915351)) (node (lf 3959791645) (lf 1135030264486920288) (lf 3959791645) (lf 3959791645)) (node (lf 53332690051153) (lf 8486529180390187106332) (lf 53332690051153) (lf 53332690051153)) (node (lf 9372081034554964132026) (lf 15839158380) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 738668406630367244) (lf 2483200005)) (node (lf 8412526040113757855876) (lf 1035935127282958366) (lf 7969930282029413957674) (lf 8412526040113757855876)) (node (lf 128107668906183) (lf 98967589650476) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407277777063) (lf 8265096202707324796972) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 46732801155093) (lf 3424567) (lf 17180917772) (lf 46732801155093)) (node (lf 11611226276) (lf 954858787842981934) (lf 9445777922907221852254) (lf 11611226276)) (node (lf 119311441748167) (lf 125359358771296) (lf 119311441748167) (lf 119311441748167)) (node (lf 201219084509286) (lf 8486457142587358347328) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 119307817394313) (lf 3408249) (lf 9445732842930482954254) (lf 119307817394313)) (node (lf 2023609) (lf 1135014321366990912) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 8264916049926136627228) (lf 16846151899) (lf 16846151899)) (node (lf 16980549861) (lf 135802974158860) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581552427150) (lf 878307490654584856) (lf 999920069864292378) (lf 999903581552427150)) (node (lf 4362592315) (lf 1135043458626453624) (lf 4362592315) (lf 4362592315)) (node (lf 70925010280481) (lf 7379472340983537303592) (lf 70925010280481) (lf 70925010280481)) (node (lf 9445872513900345131228) (lf 1062977067421630568) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355786375) (lf 3326223) (lf 1153002877057400844) (lf 13355786375)) (node (lf 3825541157) (lf 954855489308098600) (lf 122059750096976) (lf 3825541157)) (node (lf 1794187) (lf 123156980039726) (lf 1794187) (lf 1794187)) (node (lf 66527500738633) (lf 7084360467899201519662) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516071190661) (lf 3211601) (lf 1071975465952673804) (lf 99516071190661)) (node (lf 105015105904783) (lf 900818890849321012) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526426882133) (lf 9371702677753190219800) (lf 66526426882133) (lf 66526426882133)) (node (lf 16040960209) (lf 8486466154184659615816) (lf 16040960209) (lf 16040960209))) (node (node (lf 18143888236565) (lf 3309953) (lf 8560009907512451268628) (lf 18143888236565)) (node (lf 4362543129) (lf 1135017070347386952) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 7084387479601361141788) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926621024345) (lf 135804182265882) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 88521357631641) (lf 1144021517937393688) (lf 108862389141536) (lf 88521357631641)) (node (lf 17114325167) (lf 123155503644696) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 8265006128515753967656) (lf 123709890961617) (lf 123709890961617)) (node (lf 140204578824383) (lf 1044909887320064008) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 92919001325701) (lf 3359007) (lf 972865486348091404) (lf 92919001325701)) (node (lf 1044936279962452104) (lf 878297596391964716) (lf 127558247841886) (lf 1044936279962452104)) (node (lf 14698586323) (lf 126456320278586) (lf 14698586323) (lf 14698586323)) (node (lf 15638241449) (lf 7379535397975390371892) (lf 15638241449) (lf 15638241449))) (node (node (lf 10268893331) (lf 3277151) (lf 9445399576558056931342) (lf 10268893331)) (node (lf 1369129474180087848) (lf 1144021519816441908) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 66526426767385) (lf 7896161310237346398232) (lf 66526426767385) (lf 66526426767385)) (node (lf 811091) (lf 8412724221582542372950) (lf 811091) (lf 811091))) (node (node (lf 1946329101) (lf 13087752250) (lf 140747421515796) (lf 1946329101)) (node (lf 1531963) (lf 1026938372113596502) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 8486403079600620503068) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445854497302812229816) (lf 1044933531249999914) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1335331) (lf 954870333855924252) (lf 8707836068278599090208) (lf 1335331)) (node (lf 140750441873568) (lf 125354795368476) (lf 140750441873568) (lf 140750441873568)) (node (lf 15504023779) (lf 9150593959243499175976) (lf 15504023779) (lf 15504023779)) (node (lf 70926889394241) (lf 972852292208508936) (lf 70926889394241) (lf 70926889394241)))))) (node (node (node (node (node (lf 155653) (lf 141304359002361) (lf 8117288043145546956808) (lf 155653)) (node (lf 11476983971) (lf 1026927927893983260) (lf 8707854082677108604960) (lf 11476983971)) (node (lf 56630687899719) (lf 92369580261406) (lf 56630687899719) (lf 56630687899719)) (node (lf 8634112179769926238370) (lf 9150620980841263448104) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 900803497552822404) (lf 3277089) (lf 1153009474127265804) (lf 900803497552822404)) (node (lf 1342104577880981547) (lf 864785695783780396) (lf 130857453863016) (lf 1342104577880981547)) (node (lf 8043744303020015894674) (lf 116561118134336) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 15638012073) (lf 7896071253637961613364) (lf 15638012073) (lf 15638012073))) (node (node (lf 14429642899) (lf 3408225) (lf 990869989521309710) (lf 14429642899)) (node (lf 1466419) (lf 963872584167505978) (lf 1466419) (lf 1466419)) (node (lf 136903762043093) (lf 8412679151501408124952) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007251) (lf 9150621011627589025888) (lf 2007251) (lf 2007251))) (node (node (lf 10738704532) (lf 14228217940) (lf 765699900402040858) (lf 10738704532)) (node (lf 1126004372998078634) (lf 1135024763170685014) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140202699612375) (lf 8486457122796149047324) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389615675) (lf 16577511494) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597579) (lf 17249018049) (lf 130851011411976) (lf 1597579)) (node (lf 99517145063557) (lf 878304192522305566) (lf 108863060230186) (lf 99517145063557)) (node (lf 44535120453641) (lf 105564391079976) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062977070778040484) (lf 8264979109117012951084) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 783713206178758790) (lf 3178801) (lf 1062942977795899404) (lf 783713206178758790)) (node (lf 3020251173) (lf 1135014320024813612) (lf 8560280156475442823248) (lf 3020251173)) (node (lf 1098997070630109332) (lf 117661971955796) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980484331) (lf 9150449853951027707962) (lf 16980484331) (lf 16980484331))) (node (node (lf 88520954929301) (lf 3162479) (lf 127552879132686) (lf 88520954929301)) (node (lf 9002839869819446395028) (lf 963875882702389312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930329) (lf 7822176177757792567324) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131061) (lf 1112516660436992008) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606352326807) (lf 711652313336627224) (lf 15838576666) (lf 122606352326807)) (node (lf 8389140533) (lf 1117018065000661092) (lf 8389140533) (lf 8389140533)) (node (lf 53332690018337) (lf 9298275991627431346204) (lf 53332690018337) (lf 53332690018337)) (node (lf 8658067565) (lf 17181892736) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 1105927) (lf 3178765) (lf 999877188910170124) (lf 1105927)) (node (lf 11745435815) (lf 774711504212951080) (lf 9445777894319919530026) (lf 11745435815)) (node (lf 128107132035209) (lf 123156845821996) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266394278) (lf 8412724198492798189612) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83418980840616371454885892) (lf 3244349) (lf 1044943972181000204) (lf 83418980840616371454885892)) (node (lf 15839109284) (lf 1008913530592428078) (lf 15839109284) (lf 15839109284)) (node (lf 122609976631447) (lf 126459138850916) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114718443) (lf 9298122889031309770816) (lf 17114718443) (lf 17114718443))) (node (node (lf 7969822190145161576596) (lf 3539321) (lf 738671705165348884) (lf 7969822190145161576596)) (node (lf 1564823) (lf 963880280748900424) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 7822203199355556839452) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443416757) (lf 129754385448972) (lf 16443416757) (lf 16443416757))) (node (node (lf 53328528793625) (lf 963853892469833752) (lf 1153049056546455578) (lf 53328528793625)) (node (lf 8523341883) (lf 85772107743256) (lf 8523341883) (lf 8523341883)) (node (lf 106390194929469984315408416) (lf 8486285992607378423848) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 1153060609204256988) (lf 1153052358504087662) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 13356032135) (lf 3227927) (lf 118753161592844) (lf 13356032135)) (node (lf 89464347826474012186542088) (lf 1008913530189774888) (lf 120960775323736) (lf 89464347826474012186542088)) (node (lf 663565) (lf 102266661453876) (lf 663565) (lf 663565)) (node (lf 13282196222757367775272) (lf 9298023799943902789678) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 6641530511650192507012) (lf 3391829) (lf 1071977664975962124) (lf 6641530511650192507012)) (node (lf 855780147877691534) (lf 963877534721294388) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526426882121) (lf 7084360455804573614104) (lf 66526426882121) (lf 66526426882121)) (node (lf 15906709713) (lf 9298167929425630068808) (lf 15906709713) (lf 15906709713))) (node (node (lf 1946378261) (lf 10604339230) (lf 93468420816916) (lf 1946378261)) (node (lf 12953526453) (lf 1008922874092453972) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232471708) (lf 9150422815860589019164) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 113643749955258445145505848) (lf 16577200160) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 123708011454623) (lf 878296495806578716) (lf 127554087092256) (lf 123708011454623)) (node (lf 532513) (lf 86871887822876) (lf 532513) (lf 532513)) (node (lf 141302345474209) (lf 8412616109902717845544) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881518900173848766) (lf 78074452492296) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 286739) (lf 17249067257) (lf 8707601867903835865096) (lf 286739)) (node (lf 55528357437477) (lf 1116999920441557020) (lf 8707628904894762926116) (lf 55528357437477)) (node (lf 127008023060679) (lf 109961766567966) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134604257418583777378) (lf 9372080988917983051816) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 900812294652502148) (lf 3195173) (lf 972867685371379724) (lf 900812294652502148)) (node (lf 129204361715875) (lf 954857688331354156) (lf 140753461313646) (lf 129204361715875)) (node (lf 102762974726248130400632852) (lf 126456722931776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906726115) (lf 9371810779537410097204) (lf 15906726115) (lf 15906726115))) (node (node (lf 7895918115861830975622) (lf 3539297) (lf 87970459942926) (lf 7895918115861830975622)) (node (lf 1532083) (lf 1026927929907249210) (lf 1532083) (lf 1532083)) (node (lf 123709622509721) (lf 6346391615862070296604) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023603) (lf 9372063005305799114848) (lf 2023603) (lf 2023603))) (node (node (lf 120957017759892) (lf 15033524320) (lf 990879885126008858) (lf 120957017759892)) (node (lf 4362559541) (lf 1026943869671735392) (lf 4362559541) (lf 4362559541)) (node (lf 1144037465621479638) (lf 8265105201110486532124) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16980599003) (lf 16577593424) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 8191345235418162102280) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 954849991749959710) (lf 122057199960106) (lf 125906229502117)) (node (lf 57730333810761) (lf 123156577386536) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 9150449846254446313516) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3309873) (lf 13959299084) (lf 10134659219)) (node (lf 3020201997) (lf 878300895061114926) (lf 9445723876413158424664) (lf 3020201997)) (node (lf 52232775721031) (lf 138552693194836) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980484325) (lf 9371900854828492554298) (lf 16980484325) (lf 16980484325))) (node (node (lf 119307280507017) (lf 3285391) (lf 8191291195521168441358) (lf 119307280507017)) (node (lf 516135) (lf 1026926277485690944) (lf 516135) (lf 516135)) (node (lf 9150562459341049888920) (lf 9150341751067296202780) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 7852564565) (lf 98415820259340) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606218043535) (lf 783709907374686232) (lf 1044943972181000218) (lf 122606218043535)) (node (lf 8389042221) (lf 1144039662764933220) (lf 8389042221) (lf 8389042221)) (node (lf 53332555800657) (lf 7084324430306089467934) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224768237) (lf 1153030368271532102) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 2617368583) (lf 3293453) (lf 720657306387382284) (lf 2617368583)) (node (lf 15503515811) (lf 810740301231980584) (lf 122059079008326) (lf 15503515811)) (node (lf 1044949476249747592) (lf 138550008840236) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 9150611975841031946284) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235091) (lf 3162439) (lf 999913472794427404) (lf 117108257235091)) (node (lf 7449468967) (lf 1116999921649516590) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061571222) (lf 138553901154406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114718383) (lf 9298167925027583557696) (lf 17114718383) (lf 17114718383))) (node (node (lf 32437673631771) (lf 3416479) (lf 999880487445151764) (lf 32437673631771)) (node (lf 2023575) (lf 1026930675532202056) (lf 2023575) (lf 2023575)) (node (lf 123709890977949) (lf 9150368772665060474908) (lf 123709890977949) (lf 123709890977949)) (node (lf 974951) (lf 12013649934) (lf 974951) (lf 974951))) (node (node (lf 53330676293661) (lf 1026904287253135384) (lf 8707601881097975398432) (lf 53330676293661)) (node (lf 12953575599) (lf 95667712540696) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212065) (lf 6862999535715749363752) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711704186634747966) (lf 738665108095467528) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9740061028098481635332) (lf 3522841) (lf 129749620047884) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 1035935127954047016) (lf 130856380121176) (lf 101716168319113)) (node (lf 1712209) (lf 126455917625396) (lf 1712209) (lf 1712209)) (node (lf 16712016103) (lf 8265096203806836424750) (lf 16712016103) (lf 16712016103))) (node (node (lf 7822230220957683957892) (lf 3408215) (lf 1071978764487606284) (lf 7822230220957683957892)) (node (lf 1071961176664227982) (lf 1026927929504596020) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526963769429) (lf 8264979098121896673304) (lf 66526963769429) (lf 66526963769429)) (node (lf 130857723298000) (lf 9371972920119112007752) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 6241361947) (lf 11543863340) (lf 114359142055956) (lf 6241361947)) (node (lf 12953526441) (lf 1035944471856726100) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701855) (lf 7822284264148849655836) (lf 69825498701855) (lf 69825498701855)) (node (lf 136905641238713) (lf 1044933530578911264) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 123708011454617) (lf 837755301926486044) (lf 7969885240535582031904) (lf 123708011454617)) (node (lf 141300197744801) (lf 98966515908636) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345375905) (lf 8265096200508301541416) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023841377) (lf 6051198663690790535176) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1335429) (lf 141304358772929) (lf 8560054936911655288840) (lf 1335429)) (node (lf 95119098552483) (lf 1144021518205829148) (lf 120957285662756) (lf 95119098552483)) (node (lf 1035945575462789314) (lf 126454441230366) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13134604257418583777316) (lf 8486285994806401679404) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 1171471) (lf 3408169) (lf 1062939679260966924) (lf 1171471)) (node (lf 8633913991695816810634) (lf 1008913530458210348) (lf 8191345269503022563398) (lf 8633913991695816810634)) (node (lf 121510330785941) (lf 116561655005256) (lf 121510330785941) (lf 121510330785941)) (node (lf 16040943787) (lf 9298167918430513791028) (lf 16040943787) (lf 16040943787))) (node (node (lf 48930482233365) (lf 3539301) (lf 93468018163726) (lf 48930482233365)) (node (lf 3557072917) (lf 1116999922454822970) (lf 3557072917) (lf 3557072917)) (node (lf 123709622493385) (lf 8264852999531353325596) (lf 123709622493385) (lf 123709622493385)) (node (lf 1859795) (lf 9372081023002843512934) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165847) (lf 15436177510) (lf 936842186350477338) (lf 52229017165847)) (node (lf 3959857197) (lf 1117015862219309152) (lf 3959857197) (lf 3959857197)) (node (lf 1144036915530088606) (lf 9150593952646429409308) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17114816699) (lf 16577708126) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 666610811518697484) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 1008913529518686238) (lf 140748897910826) (lf 8412490009117514285188)) (node (lf 119311039013063) (lf 138549740404776) (lf 119311039013063) (lf 119311039013063)) (node (lf 108203214755541699262988326) (lf 8412616112101741101100) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1220629) (lf 3506485) (lf 15570108428) (lf 1220629)) (node (lf 7315234829) (lf 878307492130979886) (lf 9445732885811436437596) (lf 7315234829)) (node (lf 103367511405016791359471638) (lf 136353804124246) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1135037413930598572) (lf 8412616123096857378880) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 101715094446217) (lf 3506547) (lf 9445705821332718682126) (lf 101715094446217)) (node (lf 1564857) (lf 1116998270033264704) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 6862963500321660567580) (lf 14832853203) (lf 14832853203)) (node (lf 16712114405) (lf 1466380) (lf 16712114405) (lf 16712114405))) (node (node (lf 999903581619609750) (lf 837753102903230488) (lf 990910671452045338) (lf 999903581619609750)) (node (lf 11658900736126495326236) (lf 1144040758518464614) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 70925010313249) (lf 8265006123018195828766) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224719069) (lf 1112511168515915868) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9597689991) (lf 3244303) (lf 990873288056143884) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 878307491728326696) (lf 140750776959046) (lf 8486285992611741450374)) (node (lf 1794243) (lf 109962840309806) (lf 1794243) (lf 1794243)) (node (lf 66527500755017) (lf 9372062976718496792620) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 86321931657349) (lf 3293511) (lf 999917870841004044) (lf 86321931657349)) (node (lf 61026049777679) (lf 837768496066019380) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777753) (lf 139654889193596) (lf 1777753) (lf 1777753)) (node (lf 1144045712696983726) (lf 8265096218100487585864) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1270046982634954770) (lf 3506559) (lf 7969714097152671875092) (lf 1270046982634954770)) (node (lf 3825639465) (lf 1117002668079775816) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218709) (lf 7084360458003596869660) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023655) (lf 1112503467102568468) (lf 2023655) (lf 2023655))) (node (node (lf 10625756967207516225564) (lf 1116999920173121560) (lf 8191120068630932701216) (lf 10625756967207516225564)) (node (lf 12819325087) (lf 109961363914776) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490641) (lf 9371756729744811786280) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887647) (lf 972852292208394248) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9740205152083657170948) (lf 3277083) (lf 10737680396) (lf 9740205152083657170948)) (node (lf 1044936279962468516) (lf 1144006673658003496) (lf 129757136912476) (lf 1044936279962468516)) (node (lf 1728595) (lf 109963645616186) (lf 1728595) (lf 1728595)) (node (lf 128108608430249) (lf 9150611976940543574062) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5838675991) (lf 3227993) (lf 81373390077966) (lf 5838675991)) (node (lf 4362461225) (lf 1116999922052169780) (lf 4362461225) (lf 4362461225)) (node (lf 66526963769417) (lf 7896107267041817853976) (lf 66526963769417) (lf 66526963769417)) (node (lf 958563) (lf 9150548947436481200212) (lf 958563) (lf 958563))) (node (node (lf 2214830093) (lf 12080734260) (lf 127553281785876) (lf 2214830093)) (node (lf 16711622825) (lf 1144030862913814612) (lf 16711622825) (lf 16711622825)) (node (lf 1576329145255452702) (lf 9371810766343270563868) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141303956054201) (lf 1062947929356861476) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1008911880453079196) (lf 900805696709787676) (lf 8117540257918819696672) (lf 1008911880453079196)) (node (lf 1153027620231119008) (lf 116558702215196) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746396616225063072) (lf 9150548923247225389096) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 70927023611969) (lf 8191020976244990836744) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1335431) (lf 17249050849) (lf 120955406614536) (lf 1335431)) (node (lf 125906229436579) (lf 878297595452440606) (lf 130852890460196) (lf 125906229436579)) (node (lf 1035945575395639430) (lf 94569274638376) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307766132901) (lf 8486313016404165951532) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1215997190170861574) (lf 3195179) (lf 972870983906312204) (lf 1215997190170861574)) (node (lf 3020251173) (lf 1035935128222482476) (lf 8191327260602071187536) (lf 3020251173)) (node (lf 134705007206549) (lf 126457259802696) (lf 134705007206549) (lf 134705007206549)) (node (lf 1941613) (lf 9371981916323250487348) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252200188107210772) (lf 3457383) (lf 114358739402766) (lf 84628054252200188107210772)) (node (lf 134702322458773) (lf 900825487919087680) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307448473) (lf 6346436651858344083484) (lf 119311307448473) (lf 119311307448473)) (node (lf 2007157) (lf 806234502379896840) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915343) (lf 16912572540) (lf 14496235546) (lf 52228882915343)) (node (lf 8389091373) (lf 1144037459983581280) (lf 8389091373) (lf 8389091373)) (node (lf 70925010329693) (lf 9150611967044938924060) (lf 70925010329693) (lf 70925010329693)) (node (lf 2072701) (lf 16577822828) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3227913) (lf 765690004797243404) (lf 10000343173)) (node (lf 3154452519) (lf 1134993976845107230) (lf 8191291210914331230250) (lf 3154452519)) (node (lf 119310502125705) (lf 102266124582956) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108608413863) (lf 9150539918246993887276) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801187861) (lf 3506487) (lf 936857579513495564) (lf 46732801187861)) (node (lf 129753983303844) (lf 954870335063883822) (lf 129753983303844) (lf 129753983303844)) (node (lf 122610110881991) (lf 126458870415456) (lf 122610110881991) (lf 122610110881991)) (node (lf 201218077802542) (lf 9150539929242110165056) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 119309428072601) (lf 3424633) (lf 9445777878926756741134) (lf 119309428072601)) (node (lf 1564851) (lf 1144019867797536832) (lf 1564851) (lf 1564851)) (node (lf 1126021967399051474) (lf 9150359765465805717532) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16980549845) (lf 114361222430732) (lf 16980549845) (lf 16980549845))) (node (node (lf 1318945) (lf 900803497686532120) (lf 1062970465587003418) (lf 1318945)) (node (lf 4362592287) (lf 1144050654123114616) (lf 4362592287) (lf 4362592287)) (node (lf 70925010214945) (lf 8264916056523206393896) (lf 70925010214945) (lf 70925010214945)) (node (lf 1153060609606975724) (lf 1153049059969204328) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 10134610055) (lf 3178773) (lf 87963077918732) (lf 10134610055)) (node (lf 2751766537) (lf 954870334661230632) (lf 127557308317776) (lf 2751766537)) (node (lf 1925259) (lf 125356003328046) (lf 1925259) (lf 1925259)) (node (lf 66527500738601) (lf 9297969756748374245422) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117108257235077) (lf 3244369) (lf 1153040260453302284) (lf 117108257235077)) (node (lf 131404458746027) (lf 900827139937992756) (lf 131404458746027) (lf 131404458746027)) (node (lf 48934106603545) (lf 6862963498122637312024) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248936169) (lf 9150548940839411433544) (lf 17248936169) (lf 17248936169))) (node (node (lf 18143888236557) (lf 10201686040) (lf 90169885884436) (lf 18143888236557)) (node (lf 8120705081) (lf 1144024265844047944) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520916) (lf 7379535384781250838556) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 113643749955258445950943320) (lf 135804450734106) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 106113677910173) (lf 711654512359882780) (lf 114359947362336) (lf 106113677910173)) (node (lf 17114325151) (lf 125354526933016) (lf 17114325151) (lf 17114325151)) (node (lf 141302345474265) (lf 9150449844055423057960) (lf 141302345474265) (lf 141302345474265)) (node (lf 140203773386943) (lf 1062924286097981448) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 110511187370117) (lf 3440927) (lf 990879885126008844) (lf 110511187370117)) (node (lf 1400875) (lf 810742500255236140) (lf 129757271130206) (lf 1400875)) (node (lf 14295916691) (lf 136351925076026) (lf 14295916691) (lf 14295916691)) (node (lf 136904835899593) (lf 8264979113515059462196) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671562903) (lf 3293535) (lf 720654007852548110) (lf 10671562903)) (node (lf 167128854790184) (lf 864793392365174842) (lf 167128854790184) (lf 167128854790184)) (node (lf 103971162662587912732344344) (lf 8265096191712208519192) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 111830139851395718072385586) (lf 9150593984532266614870) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129237020685) (lf 12886040640) (lf 7969930269934786052116) (lf 51129237020685)) (node (lf 3959775259) (lf 1026938375871692886) (lf 3959775259) (lf 3959775259)) (node (lf 123710025195679) (lf 9150485866255372320796) (lf 123710025195679) (lf 123710025195679)) (node (lf 9187586568371679461560) (lf 1062947929759514666) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2885984291) (lf 963856091493089308) (lf 8781623044573571514400) (lf 2885984291)) (node (lf 1630403) (lf 126454307012636) (lf 1630403) (lf 1630403)) (node (lf 15772459235) (lf 9298167911833444024360) (lf 15772459235) (lf 15772459235)) (node (lf 70926620958785) (lf 990866690986426376) (lf 70926620958785) (lf 70926620958785)))))) (node (node (node (node (node (lf 286725) (lf 17249067261) (lf 90169080578056) (lf 286725)) (node (lf 15235113123) (lf 1035913685531148316) (lf 9445777888822361391136) (lf 15235113123)) (node (lf 1468229559387750471) (lf 94568603549726) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1876069) (lf 9371981909726180720680) (lf 1876069) (lf 1876069))) (node (node (lf 900812293645844612) (lf 3293473) (lf 765702099425329164) (lf 900812293645844612)) (node (lf 1342104577746755618) (lf 878307491996762156) (lf 140753058660456) (lf 1342104577746755618)) (node (lf 1744981) (lf 117660629778496) (lf 1744981) (lf 1744981)) (node (lf 136904835670185) (lf 8265006135112823734324) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671546503) (lf 3440993) (lf 1071934784021938190) (lf 10671546503)) (node (lf 434227) (lf 963877535123947578) (lf 434227) (lf 434227)) (node (lf 119311441764505) (lf 9150548914451132366872) (lf 119311441764505) (lf 119311441764505)) (node (lf 2007219) (lf 9298194964217533874272) (lf 2007219) (lf 2007219))) (node (node (lf 120957017759892) (lf 14228676692) (lf 10737680410) (lf 120957017759892)) (node (lf 137451705688242) (lf 1135024766928781398) (lf 137451705688242) (lf 137451705688242)) (node (lf 122610245099679) (lf 9150539909450900865052) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523833403) (lf 13959299123) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1335443) (lf 17248821441) (lf 140746616209416) (lf 1335443)) (node (lf 125906229469349) (lf 864777999202385950) (lf 114360618450986) (lf 125906229469349)) (node (lf 57730333745223) (lf 109962437656616) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099005867797004452) (lf 8412553061706957799468) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1204243) (lf 3211569) (lf 1071950177184858124) (lf 1204243)) (node (lf 24741897609229) (lf 1144008872681259052) (lf 9445723872015111913552) (lf 24741897609229)) (node (lf 1098999269653364884) (lf 123159530176596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 15906726061) (lf 9298023806540972556346) (lf 15906726061) (lf 15906726061))) (node (node (lf 84122774184073) (lf 3211631) (lf 129751902421006) (lf 84122774184073)) (node (lf 1098977826827436180) (lf 963877535526600768) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903761928345) (lf 8264898035527627112476) (lf 136903761928345) (lf 136903761928345)) (node (lf 8389566565) (lf 1062947927477813256) (lf 8389566565) (lf 8389566565))) (node (node (lf 105014166282383) (lf 878288798956634136) (lf 15972810778) (lf 105014166282383)) (node (lf 8389140525) (lf 1135032459752079460) (lf 8389140525) (lf 8389140525)) (node (lf 70925010329681) (lf 9372062967922403770396) (lf 70925010329681) (lf 70925010329681)) (node (lf 8658067549) (lf 936857586157355078) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 1006706695) (lf 3195149) (lf 1044913185854963724) (lf 1006706695)) (node (lf 11342766215) (lf 878296496611885096) (lf 114362497499206) (lf 11342766215)) (node (lf 128107668906121) (lf 125355869110316) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076843046387410583718) (lf 8486511174787770613804) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 83418980840616371656237060) (lf 3309885) (lf 1153030364848504844) (lf 83418980840616371656237060)) (node (lf 1433647) (lf 1026927929101942830) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 136354743648356) (lf 118211661586583) (lf 118211661586583)) (node (lf 16040943791) (lf 9371909865326282195008) (lf 16040943791) (lf 16040943791))) (node (node (lf 7969822186296669536392) (lf 3187075) (lf 9932324884) (lf 7969822186296669536392)) (node (lf 2023615) (lf 963880284506996808) (lf 2023615) (lf 2023615)) (node (lf 68725718556701) (lf 7895990175650529263644) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298276040562678857908) (lf 135805524606988) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 53330676293663) (lf 963877532842246168) (lf 6272631663363885400096) (lf 53330676293663)) (node (lf 8523341871) (lf 86871619387416) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212121) (lf 9150368779262130241576) (lf 123710025212121) (lf 123710025212121)) (node (lf 2089087) (lf 639585914816921608) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7305658333200028598407) (lf 3375385) (lf 120952453283852) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 1026913083346157608) (lf 122060286967896) (lf 92919941079177)) (node (lf 893021) (lf 105565196386356) (lf 893021) (lf 893021)) (node (lf 15638257893) (lf 8412616113201252728878) (lf 15638257893) (lf 15638257893))) (node (node (lf 7822122132367603810436) (lf 3424597) (lf 1153042459476590604) (lf 7822122132367603810436)) (node (lf 1071961176664260774) (lf 1008905281906409524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106505241) (lf 8486313005409049673752) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248919761) (lf 9371954905720602493000) (lf 17248919761) (lf 17248919761))) (node (node (lf 51129237069845) (lf 13087522846) (lf 7674611227969055965204) (lf 51129237069845)) (node (lf 12416622761) (lf 1008922877850550356) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 9297996768450533867548) (lf 1826911) (lf 1826911)) (node (lf 141303956283609) (lf 1112497970349654048) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 106113677893785) (lf 783712106397941788) (lf 129753110380576) (lf 106113677893785)) (node (lf 1056833) (lf 92369446043676) (lf 1056833) (lf 1056833)) (node (lf 141302345441489) (lf 8486403086197690269736) (lf 141302345441489) (lf 141302345441489)) (node (lf 9408965512754617893054) (lf 8559928836122088685576) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1106053) (lf 141304358969537) (lf 9445471630853560107016) (lf 1106053)) (node (lf 55528894308389) (lf 1134992877333479452) (lf 108862657576996) (lf 55528894308389)) (node (lf 118210990497927) (lf 116558836432926) (lf 118210990497927) (lf 118210990497927)) (node (lf 107598678076773038304280612) (lf 6862972516317008347180) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1171595) (lf 3260709) (lf 990882084149297164) (lf 1171595)) (node (lf 129205167055019) (lf 963864887586111532) (lf 8117504250012521594950) (lf 129205167055019)) (node (lf 12544308436063486623764) (lf 136352327729216) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16846266603) (lf 8486403092794760036404) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 3375461) (lf 7969714093854136991758) (lf 1253401)) (node (lf 1466531) (lf 1035930178205564986) (lf 1466531) (lf 1466531)) (node (lf 136903762043081) (lf 6420178592157042720796) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056419) (lf 9372081019704308629600) (lf 2056419) (lf 2056419))) (node (node (lf 1302559) (lf 15033983072) (lf 999887084514967578) (lf 1302559)) (node (lf 4362559533) (lf 1026943873429831776) (lf 4362559533) (lf 4362559533)) (node (lf 1008928926708973726) (lf 9371909845535072895004) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16980598971) (lf 14496981080) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1089541) (lf 3416479) (lf 8560280116893024223240) (lf 1089541)) (node (lf 125906229436549) (lf 963857191004717086) (lf 127554758180906) (lf 125906229436549)) (node (lf 48933703852041) (lf 125355600674856) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616135) (lf 9298023798844391161900) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161191059) (lf 3326257) (lf 14496235532) (lf 14161191059)) (node (lf 7315234853) (lf 837765197531136046) (lf 8707863120662688940120) (lf 7315234853)) (node (lf 52232641372183) (lf 123159664394326) (lf 52232641372183) (lf 52232641372183)) (node (lf 15906676909) (lf 9298167921729048674362) (lf 15906676909) (lf 15906676909))) (node (node (lf 88520954912905) (lf 3309935) (lf 8781587005880947834894) (lf 88520954912905)) (node (lf 516119) (lf 1026927930309902400) (lf 516119) (lf 516119)) (node (lf 9150593986187843141784) (lf 9297915703657241051164) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7852564533) (lf 12012699660) (lf 7852564533) (lf 7852564533))) (node (node (lf 122608365592719) (lf 878297595049787416) (lf 1062958370958917658) (lf 122608365592719)) (node (lf 8389042205) (lf 1117019164512288870) (lf 8389042205) (lf 8389042205)) (node (lf 70925010313305) (lf 7895981169550786134046) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304224768221) (lf 1112519963803762768) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 4764852231) (lf 3326221) (lf 738671705165299724) (lf 4764852231)) (node (lf 11745419399) (lf 878300894658461736) (lf 127556637229126) (lf 11745419399)) (node (lf 1044953874296258696) (lf 139649520484396) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66527500755045) (lf 9298185928430976794668) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516339626131) (lf 3211591) (lf 1071971067906097164) (lf 99516339626131)) (node (lf 7449468943) (lf 1135002772938129454) (lf 7449468943) (lf 7449468943)) (node (lf 9076770979996205891734) (lf 139653412798566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 131407411994799) (lf 9371954901322555981888) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10404224882845128286226) (lf 3359103) (lf 1153002877057450004) (lf 10404224882845128286226)) (node (lf 9076653869361316282518) (lf 1026930679290298440) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053766869) (lf 9297942725255005323292) (lf 139103053766869) (lf 139103053766869)) (node (lf 974935) (lf 1062947927880466446) (lf 974935) (lf 974935))) (node (node (lf 53330676293657) (lf 1026927927625547800) (lf 93469226123296) (lf 53330676293657)) (node (lf 12953575583) (lf 98966247473176) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179345) (lf 7084360464600666636328) (lf 123710025179345) (lf 123710025179345)) (node (lf 115457138711704186634616894) (lf 765686706262343688) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 9740205143286557491204) (lf 3162395) (lf 130849265893388) (lf 9740205143286557491204)) (node (lf 128104447385737) (lf 1116999921246863400) (lf 140751984918616) (lf 128104447385737)) (node (lf 184724396580936) (lf 138550545711156) (lf 184724396580936) (lf 184724396580936)) (node (lf 15638257865) (lf 9371900848231422787630) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230220957885309060) (lf 3424599) (lf 1153043558988234764) (lf 7822230220957885309060)) (node (lf 8781505959233624260750) (lf 1035926879670681652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287332377) (lf 9150422813661565763608) (lf 53332287332377) (lf 53332287332377)) (node (lf 140753462198480) (lf 9150620998433449492552) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 18143888187405) (lf 13087637548) (lf 118757188632596) (lf 18143888187405)) (node (lf 12953526425) (lf 1035944475614822484) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418591) (lf 8265006121918684200988) (lf 69825364418591) (lf 69825364418591)) (node (lf 136905641107641) (lf 1062947929088426016) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 864779649745649816) (lf 878304192388087836) (lf 8560181050895361425440) (lf 864779649745649816)) (node (lf 141300197695649) (lf 102265050841116) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397716005191888) (lf 9150539916047970631720) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 70927023841345) (lf 81372987424776) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1597573) (lf 17249050873) (lf 108860778528776) (lf 1597573)) (node (lf 99517145063587) (lf 756691608145297438) (lf 122056797306916) (lf 99517145063587)) (node (lf 963880284776317062) (lf 136350046027806) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307766132963) (lf 9150368781461153497132) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 148436083138566) (lf 3457321) (lf 1153011673150554124) (lf 148436083138566)) (node (lf 8633913990596238000266) (lf 1026915282369413164) (lf 8560280150977884684358) (lf 8633913990596238000266)) (node (lf 134705007239381) (lf 117661166649416) (lf 134705007239381) (lf 134705007239381)) (node (lf 15772442795) (lf 8486529193584326639668) (lf 15772442795) (lf 15772442795))) (node (node (lf 48929945329673) (lf 3359079) (lf 7674611224670521081870) (lf 48929945329673)) (node (lf 93091568007182266614972436) (lf 1135009370007896122) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 136904298930389) (lf 8412426952121298173980) (lf 136904298930389) (lf 136904298930389)) (node (lf 1859763) (lf 98415417589768) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165839) (lf 15436636262) (lf 972870983906312218) (lf 52229017165839)) (node (lf 3959857181) (lf 1117015865977405536) (lf 3959857181) (lf 3959857181)) (node (lf 1843297) (lf 9298167905236374257692) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 15570722920) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 78067070517260) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 1026907585788018718) (lf 8117459198623085019178) (lf 8412526037914533249156)) (node (lf 128107132035271) (lf 139649252048936) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608643271) (lf 9150485875051465343020) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 29139004497941) (lf 3522869) (lf 15838576652) (lf 29139004497941)) (node (lf 3020201997) (lf 900815592314437678) (lf 9445777921807710224476) (lf 3020201997)) (node (lf 103367511432038939215052822) (lf 138552827412566) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1957999) (lf 9150485886046581620800) (lf 1957999) (lf 1957999))) (node (node (lf 119307280490633) (lf 3252619) (lf 8560280120191559106574) (lf 119307280490633)) (node (lf 1515687) (lf 1116999922857476160) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 7084324429206577840156) (lf 16846135515) (lf 16846135515)) (node (lf 16712114389) (lf 974860) (lf 16712114389) (lf 16712114389))) (node (node (lf 999903581619609742) (lf 878304192119652376) (lf 999917870841004058) (lf 999903581619609742)) (node (lf 11658900736126092673052) (lf 1144040762276560998) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 70925010280529) (lf 9371954882630858309662) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304224653533) (lf 1112518865097424988) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10134560903) (lf 3260687) (lf 1044916484389896204) (lf 10134560903)) (node (lf 1384489) (lf 900812293779554344) (lf 118761215164496) (lf 1384489)) (node (lf 1925315) (lf 116559910174766) (lf 1925315) (lf 1925315)) (node (lf 66527500754985) (lf 9372080991117006307372) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 99516339658901) (lf 3342663) (lf 1044953867785797644) (lf 99516339658901)) (node (lf 96218744414351) (lf 864790093830291508) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348821) (lf 6862891440528599253016) (lf 53332287348821) (lf 53332287348821)) (node (lf 16040960233) (lf 9371900862525073948744) (lf 16040960233) (lf 16040960233))) (node (node (lf 1270046982769172498) (lf 3178881) (lf 8117288049742616723476) (lf 1270046982769172498)) (node (lf 3825639449) (lf 1117002671837872200) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928797) (lf 7379508363183486566428) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023639) (lf 135801094881306) (lf 2023639) (lf 2023639))) (node (node (lf 10625756967207516225560) (lf 1134990678310223896) (lf 8560054950105794822176) (lf 10625756967207516225560)) (node (lf 17114325179) (lf 116558433779736) (lf 17114325179) (lf 17114325179)) (node (lf 123710025113761) (lf 7084387486198430908456) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358756543) (lf 990866690986311688) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 92919001325703) (lf 3293467) (lf 891800691847462924) (lf 92919001325703)) (node (lf 1044928033423917192) (lf 1144021519011135528) (lf 130856648556636) (lf 1044928033423917192)) (node (lf 5839167571) (lf 116560715481146) (lf 5839167571) (lf 5839167571)) (node (lf 16712016101) (lf 9150620984139798331438) (lf 16712016101) (lf 16712016101))) (node (node (lf 5838725143) (lf 3162463) (lf 7674512145478718750734) (lf 5838725143)) (node (lf 4362444841) (lf 1135006071473012788) (lf 4362444841) (lf 4362444841)) (node (lf 53332287234073) (lf 8265042148516679974936) (lf 53332287234073) (lf 53332287234073)) (node (lf 958547) (lf 8412724220483030745172) (lf 958547) (lf 958547))) (node (node (lf 51129505521677) (lf 13087703092) (lf 129752305074196) (lf 51129505521677)) (node (lf 16711622809) (lf 1008923973604081750) (lf 16711622809) (lf 16711622809)) (node (lf 12913288357932668993566) (lf 8265042150715703230492) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 9445854497302812360920) (lf 1112503468578963498) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1008911880453079192) (lf 900827138327379996) (lf 8191327234213792120864) (lf 1008911880453079192)) (node (lf 140750441922720) (lf 117658213859356) (lf 140750441922720) (lf 140750441922720)) (node (lf 1859683) (lf 8412724196293774934056) (lf 1859683) (lf 1859683)) (node (lf 70926889590881) (lf 8559955857719852957704) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1597575) (lf 17249050817) (lf 122054918258696) (lf 1597575)) (node (lf 99517413531813) (lf 810734803673841694) (lf 140748495257636) (lf 99517413531813)) (node (lf 1646665) (lf 95668786282536) (lf 1646665) (lf 1646665)) (node (lf 134705812644005) (lf 9297969755648862617644) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 86871016292486) (lf 3260715) (lf 990885382684229644) (lf 86871016292486)) (node (lf 368683) (lf 1116987274916986924) (lf 8560262142076933308496) (lf 368683)) (node (lf 1098999269854716114) (lf 136352864600136) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68726792429613) (lf 7822284280641524072506) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 84628054252196339615170568) (lf 3309929) (lf 118756785979406) (lf 84628054252196339615170568)) (node (lf 828761849185206420) (lf 900827140743299136) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136903762026649) (lf 6420223628153316507676) (lf 136903762026649) (lf 136903762026649)) (node (lf 8389599349) (lf 12013600776) (lf 8389599349) (lf 8389599349))) (node (node (lf 86441664369572614550798358) (lf 16913031292) (lf 14764703770) (lf 86441664369572614550798358)) (node (lf 8389091357) (lf 1144037463741677664) (lf 8389091357) (lf 8389091357)) (node (lf 53332690051105) (lf 9371972895929856196636) (lf 53332690051105) (lf 53332690051105)) (node (lf 8658067579) (lf 15973376110) (lf 8658067579) (lf 8658067579)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 9529573388) (lf 11074084997)) (node (lf 6912548903) (lf 1135014319085289502) (lf 8560262121186212380714) (lf 6912548903)) (node (lf 128106595147913) (lf 105564659515436) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407143526599) (lf 8265105209906579554348) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83417800140907063963435012) (lf 3522871) (lf 972886377069330444) (lf 83417800140907063963435012)) (node (lf 129753983303844) (lf 963865987097739310) (lf 129753983303844) (lf 129753983303844)) (node (lf 122610110881943) (lf 136354475212896) (lf 122610110881943) (lf 122610110881943)) (node (lf 201219084509230) (lf 9298113881832055013440) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 119309428007049) (lf 3449251) (lf 9445795893325266255886) (lf 119309428007049)) (node (lf 1466535) (lf 1144021520621748288) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 9297933718055750565916) (lf 1810525) (lf 1810525)) (node (lf 16980549813) (lf 135804450734092) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022470681) (lf 900827138058944536) (lf 1153042459476590618) (lf 18144022470681)) (node (lf 8523358271) (lf 1144050657881211000) (lf 8523358271) (lf 8523358271)) (node (lf 106390194929471084095537184) (lf 8412490009113151242280) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609606975708) (lf 1071986465699643500) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11208351879) (lf 3195157) (lf 213004) (lf 11208351879)) (node (lf 7046766629) (lf 963862688562855976) (lf 129756331606096) (lf 7046766629)) (node (lf 128657491771530) (lf 136351119769646) (lf 128657491771530) (lf 128657491771530)) (node (lf 57731139051561) (lf 7084387489496965791790) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117110136316053) (lf 3260753) (lf 999920069864292364) (lf 117110136316053)) (node (lf 131403384971407) (lf 954862086377865268) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287348809) (lf 7822194189957278826520) (lf 53332287348809) (lf 53332287348809)) (node (lf 16040927441) (lf 9371909869724328706120) (lf 16040927441) (lf 16040927441))) (node (node (lf 2214830107) (lf 13087473688) (lf 8117306064141126238228) (lf 2214830107)) (node (lf 3825541145) (lf 1144024269602144328) (lf 3825541145) (lf 3825541145)) (node (lf 1008927827197329564) (lf 7822257242551085383708) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 113643749955258445950943288) (lf 135804584968218) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 123705863954589) (lf 878288799225069596) (lf 118757993938976) (lf 123705863954589)) (node (lf 9371810785588751483038) (lf 136349643374616) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123709890961569) (lf 9298023796645367906344) (lf 123709890961569) (lf 123709890961569)) (node (lf 9445881521099734106334) (lf 1071931485486940168) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110512261111941) (lf 3178785) (lf 999887084514967564) (lf 110512261111941)) (node (lf 32438747504683) (lf 878300894926897196) (lf 130856782774366) (lf 32438747504683)) (node (lf 14698602707) (lf 138550948364346) (lf 14698602707) (lf 14698602707)) (node (lf 136904835899561) (lf 9297996781644673400884) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893319) (lf 3318163) (lf 9529671694) (lf 10268893319)) (node (lf 167130062766124) (lf 878307492936286266) (lf 167130062766124) (lf 167130062766124)) (node (lf 103972048137830297584074776) (lf 8412670144302153367576) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023669) (lf 9371954913417183887446) (lf 2023669) (lf 2023669))) (node (node (lf 6241361941) (lf 13087801408) (lf 8560280123490093989908) (lf 6241361941)) (node (lf 34638576050203) (lf 1035945571368353878) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862871) (lf 9298059818845317169180) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445854497302006923448) (lf 1071955129014272042) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11208532131) (lf 963877533110681628) (lf 9445705831228323332128) (lf 11208532131)) (node (lf 1728707) (lf 136349911810076) (lf 1728707) (lf 1728707)) (node (lf 15772475619) (lf 9371954888128416448552) (lf 15772475619) (lf 15772475619)) (node (lf 14167680482238421270592) (lf 999873890375385096) (lf 14167680482238421270592) (lf 14167680482238421270592)))))) (node (node (node (node (node (lf 155655) (lf 141304359002337) (lf 7674584199774221926408) (lf 155655)) (node (lf 1351717) (lf 1035935127148740636) (lf 93469494558756) (lf 1351717)) (node (lf 1468220762355195910) (lf 102265185058846) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 59930430971941) (lf 9298275998224501112872) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7379454317793297612932) (lf 3326241) (lf 11006148620) (lf 7379454317793297612932)) (node (lf 102816082665643) (lf 900814492802809900) (lf 130857722298476) (lf 102816082665643)) (node (lf 51133264076821) (lf 123158187999296) (lf 51133264076821) (lf 51133264076821)) (node (lf 9150634525732254580904) (lf 9150449850652492824628) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14429708439) (lf 3490145) (lf 1152999578522566670) (lf 14429708439)) (node (lf 483379) (lf 1008908580441292858) (lf 483379) (lf 483379)) (node (lf 123709622509769) (lf 8412724187497681911832) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056439) (lf 9371981940512506298464) (lf 2056439) (lf 2056439))) (node (node (lf 14765260957) (lf 14362435670) (lf 936836688792256538) (lf 14765260957)) (node (lf 137451504287914) (lf 1144031962425442390) (lf 137451504287914) (lf 137451504287914)) (node (lf 140202699612319) (lf 9298113862040845713436) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114833147) (lf 13960110160) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597587) (lf 9482770506747171569856) (lf 8560181037701221892104) (lf 1597587)) (node (lf 125905424130181) (lf 878307491057238046) (lf 118758665027626) (lf 125905424130181)) (node (lf 48933166964745) (lf 116559507521576) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008066820260004) (lf 9297996777246626889772) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1543675923) (lf 3244337) (lf 1153014971685486604) (lf 1543675923)) (node (lf 3020251149) (lf 1144021519279570988) (lf 9445732879214366670928) (lf 3020251149)) (node (lf 1098999269854716052) (lf 125358553464916) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 139104127639781) (lf 9371810782835944980538) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 88520954929289) (lf 3244399) (lf 130851414065166) (lf 88520954929289)) (node (lf 466983) (lf 1008911878976176192) (lf 466983) (lf 466983)) (node (lf 8265118743802991411352) (lf 8412471988117571960860) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 8389566549) (lf 1071955126732570632) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606352326799) (lf 756688309610414104) (lf 17180917786) (lf 122606352326799)) (node (lf 8389140509) (lf 1135032463510175844) (lf 8389140509) (lf 8389140509)) (node (lf 53332689952801) (lf 9372080982320913285148) (lf 53332689952801) (lf 53332689952801)) (node (lf 8389501021) (lf 1112503470458011718) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 4764803079) (lf 3244301) (lf 1152999578522468364) (lf 4764803079)) (node (lf 15503532199) (lf 783718703467708456) (lf 118760544075846) (lf 15503532199)) (node (lf 1044953874766045382) (lf 126455380754476) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9076870068535266164902) (lf 9150593961442522431532) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657363) (lf 3350935) (lf 972891874627551244) (lf 86321931657363)) (node (lf 3154468879) (lf 1035923581135798318) (lf 3154468879) (lf 3154468879)) (node (lf 122609976533143) (lf 138553766936676) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114718439) (lf 8486511185782886891584) (lf 17114718439) (lf 17114718439))) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 972858889278275604) (lf 7969822190145161576584)) (node (lf 1368215) (lf 1008916277022687304) (lf 1368215) (lf 1368215)) (node (lf 123709890978005) (lf 8264925057125391384604) (lf 123709890978005) (lf 123709890978005)) (node (lf 991351) (lf 130853897093132) (lf 991351) (lf 991351))) (node (node (lf 35736342732825) (lf 1008889888743620632) (lf 90170691190816) (lf 35736342732825)) (node (lf 8523341855) (lf 92369177608216) (lf 8523341855) (lf 8523341855)) (node (lf 123710025212113) (lf 9297942731852075089960) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023726687) (lf 666607512983797768) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1122313) (lf 3408153) (lf 122052099129356) (lf 1122313)) (node (lf 128104447402149) (lf 1026927928699289640) (lf 127557845188696) (lf 128104447402149)) (node (lf 761869) (lf 109963242962996) (lf 761869) (lf 761869)) (node (lf 136904835916005) (lf 8486403089496225153070) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7822230220957885309074) (lf 3490133) (lf 1044957166320730124) (lf 7822230220957885309074)) (node (lf 1071952929991475342) (lf 1008913530995081268) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 66526426882073) (lf 7084387477402337886232) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248886993) (lf 8486529204579442917448) (lf 17248886993) (lf 17248886993))) (node (node (lf 1946378253) (lf 11275427880) (lf 8117333085738890510356) (lf 1946378253)) (node (lf 12416622745) (lf 1026937272601968724) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701911) (lf 9371783744745506291740) (lf 69825498701911) (lf 69825498701911)) (node (lf 141303956283577) (lf 1112503467907874848) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 123705863938201) (lf 810733704162213916) (lf 130852622024736) (lf 123705863938201)) (node (lf 8657575969) (lf 94568469331996) (lf 8657575969) (lf 8657575969)) (node (lf 123709622460577) (lf 9150485872852442087464) (lf 123709622460577) (lf 123709622460577)) (node (lf 2105473) (lf 666607513386516488) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138821) (lf 17249067233) (lf 93467615510536) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 1135014318951071772) (lf 114360215797796) (lf 88253503491431971867082756)) (node (lf 127007083520135) (lf 117658348077086) (lf 127007083520135) (lf 127007083520135)) (node (lf 13134568226422340206628) (lf 7084333445201925619756) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 1400971) (lf 3309861) (lf 999889283538255884) (lf 1400971)) (node (lf 6862972516324592599178) (lf 963877534184423468) (lf 8560226107782356140102) (lf 6862972516324592599178)) (node (lf 121510599237843) (lf 138551351017536) (lf 121510599237843) (lf 121510599237843)) (node (lf 15906726059) (lf 9298059832039456702516) (lf 15906726059) (lf 15906726059))) (node (node (lf 18143619768341) (lf 3391845) (lf 8117288046444081840142) (lf 18143619768341)) (node (lf 1466515) (lf 1035935129162006586) (lf 1466515) (lf 1466515)) (node (lf 119311441666201) (lf 7822131141761518780444) (lf 119311441666201) (lf 119311441666201)) (node (lf 2056403) (lf 9150621013826612281444) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454287) (lf 15301959780) (lf 1044923081459761178) (lf 18144022454287)) (node (lf 4362559517) (lf 1035951068926492768) (lf 4362559517) (lf 4362559517)) (node (lf 1144037465621479582) (lf 8412724189696705167388) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 17114816747) (lf 16577658968) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 872488965) (lf 3449251) (lf 8560289124092278980616) (lf 872488965)) (node (lf 6641602578041397330052) (lf 963877533244899358) (lf 129753781469226) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 126455112319016) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029808365639) (lf 9371810775139363586092) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14161207443) (lf 3375413) (lf 14764703756) (lf 14161207443)) (node (lf 368653) (lf 878304193596047406) (lf 9445732883612413182040) (lf 368653)) (node (lf 103367511432038939215151174) (lf 125358687682646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980484269) (lf 7822320312737077985344) (lf 16980484269) (lf 16980484269))) (node (node (lf 101715631349909) (lf 3342703) (lf 8117540248023215046670) (lf 101715631349909)) (node (lf 93696104730989123072213014) (lf 1035933476740448320) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9150593986187708924056) (lf 9371702679952213475356) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 7852433461) (lf 16576102412) (lf 7852433461) (lf 7852433461))) (node (node (lf 855771900802154638) (lf 810731505138958360) (lf 972891874627551258) (lf 855771900802154638)) (node (lf 8388976669) (lf 1135033559263707238) (lf 8388976669) (lf 8388976669)) (node (lf 53332555800609) (lf 8264916051025648255006) (lf 53332555800609) (lf 53332555800609)) (node (lf 139105067180253) (lf 1112511168247480408) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4764917767) (lf 3162383) (lf 9932275724) (lf 4764917767)) (node (lf 15503581351) (lf 837761898996252712) (lf 129755660517446) (lf 15503581351)) (node (lf 8560262142083443769480) (lf 102266258800686) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 57731273498697) (lf 9371972904725949218860) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117108525670547) (lf 3227975) (lf 1153035862406725644) (lf 117108525670547)) (node (lf 25841409253391) (lf 1135014320159031342) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061472918) (lf 138555109113976) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140203773485231) (lf 9371981922920320254016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1270031589472165906) (lf 3383707) (lf 87970862596116) (lf 1270031589472165906)) (node (lf 1515577) (lf 1035937874786959432) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 9371729701549977747484) (lf 121510733455517) (lf 121510733455517)) (node (lf 2040055) (lf 1071955127135223822) (lf 2040055) (lf 2040055))) (node (node (lf 10625612834976808796184) (lf 1035911486507892760) (lf 7674611234566125731872) (lf 10625612834976808796184)) (node (lf 17114341567) (lf 102264782405656) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490649) (lf 8486313014205142695976) (lf 141302345490649) (lf 141302345490649)) (node (lf 115457138711701987074490430) (lf 9126903816) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 9740205152082650513412) (lf 3195163) (lf 140746078502924) (lf 9740205152082650513412)) (node (lf 128105521160329) (lf 1134999474403246120) (lf 122060555403356) (lf 128105521160329)) (node (lf 15101206729) (lf 139650057355316) (lf 15101206729) (lf 15101206729)) (node (lf 15638257833) (lf 9150593962542034059310) (lf 15638257833) (lf 15638257833))) (node (node (lf 1237015) (lf 3473751) (lf 1153049056546455564) (lf 1237015)) (node (lf 3154485289) (lf 1035935128759353396) (lf 3154485289) (lf 3154485289)) (node (lf 66526426865737) (lf 7822284261949826400280) (lf 66526426865737) (lf 66526426865737)) (node (lf 140753462165712) (lf 8265105231896812109908) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 2214830101) (lf 11678081070) (lf 120956211920916) (lf 2214830101)) (node (lf 16711688377) (lf 1117009268907638868) (lf 16711688377) (lf 16711688377)) (node (lf 1576329145255452758) (lf 9150449837458353291292) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141303956185305) (lf 1112518861070893088) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1008894837821505688) (lf 864776899690758172) (lf 8781587015776552484896) (lf 1008894837821505688)) (node (lf 106115624272032) (lf 105563585773596) (lf 106115624272032) (lf 106115624272032)) (node (lf 9445746397716005126304) (lf 9371900844932887904296) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70927023808609) (lf 7674512142180183867400) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1138823) (lf 141304224751841) (lf 114358336749576) (lf 1138823)) (node (lf 125905424130211) (lf 878294296917508126) (lf 127554355527716) (lf 125905424130211)) (node (lf 1035937878814244998) (lf 138549069316126) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307497681061) (lf 6862999537914772619308) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 148437156880390) (lf 3522857) (lf 11408850956) (lf 148437156880390)) (node (lf 8633913991695749628042) (lf 1026927928967725100) (lf 8560289158177139441734) (lf 8633913991695749628042)) (node (lf 121510599237781) (lf 123158724870216) (lf 121510599237781) (lf 121510599237781)) (node (lf 16846250155) (lf 9150620987438333214772) (lf 16846250155) (lf 16846250155))) (node (node (lf 48930482233353) (lf 3408231) (lf 7969759129850410778638) (lf 48930482233353)) (node (lf 101716973625493) (lf 1135014320964337722) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622493337) (lf 9297870667660967264284) (lf 123709622493337) (lf 123709622493337)) (node (lf 1728691) (lf 806222407751811080) (lf 1728691) (lf 1728691))) (node (node (lf 52231030448159) (lf 16644137080) (lf 13288128538) (lf 52231030448159)) (node (lf 8389091381) (lf 1135030260728823904) (lf 8389091381) (lf 8389091381)) (node (lf 53332690051161) (lf 9371954881531346681884) (lf 53332690051161) (lf 53332690051161)) (node (lf 16846119099) (lf 16577790056) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 720654007852449804) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 1035914785042776094) (lf 8560181056392919564330) (lf 8412526040113556504708)) (node (lf 114912455614601) (lf 95669054717996) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407277777095) (lf 9371846803936382615596) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46731190542357) (lf 3359031) (lf 15972810764) (lf 46731190542357)) (node (lf 130303739125925) (lf 900827139535339566) (lf 8781695136252470034526) (lf 130303739125925)) (node (lf 122610110882003) (lf 139652339056726) (lf 122610110882003) (lf 122610110882003)) (node (lf 69826438291503) (lf 8265096213702441074752) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715631349897) (lf 3375481) (lf 8781641049076476379150) (lf 101715631349897)) (node (lf 1515671) (lf 1135012668542779456) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 7822194192156302082076) (lf 14967070931) (lf 14967070931)) (node (lf 16712114357) (lf 2023436) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191210140627843072142) (lf 864774700667502616) (lf 1153040260453302298) (lf 8191210140627843072142)) (node (lf 1564735) (lf 1135043454868357240) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 6420241649148895789096) (lf 53332287299617) (lf 53332287299617)) (node (lf 139104664527069) (lf 1112516666208354398) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208302727) (lf 3293455) (lf 1071938082556772364) (lf 11208302727)) (node (lf 57727112241161) (lf 900827139132686376) (lf 120960238452816) (lf 57727112241161)) (node (lf 1925339) (lf 117659421818926) (lf 1925339) (lf 1925339)) (node (lf 57731273269289) (lf 6862999539014284247086) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 117108525703317) (lf 3178833) (lf 1062968266563715084) (lf 117108525703317)) (node (lf 131403384971431) (lf 878307492533633076) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106603593) (lf 7084252369413516525592) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248936173) (lf 8265105225299742343240) (lf 17248936173) (lf 17248936173))) (node (node (lf 1286173) (lf 3277185) (lf 8191075026037589147668) (lf 1286173)) (node (lf 8120639541) (lf 1135017066589290568) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 9297969746852769595420) (lf 139103322218653) (lf 139103322218653)) (node (lf 2039929) (lf 135803645329434) (lf 2039929) (lf 2039929))) (node (node (lf 10625756967207516209176) (lf 1143997877564981272) (lf 8781415878990712094752) (lf 10625756967207516209176)) (node (lf 12819226783) (lf 117657945423896) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490593) (lf 9297996775047603634216) (lf 141302345490593) (lf 141302345490593)) (node (lf 140204578824415) (lf 999873890375270408) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 110511187370119) (lf 3326235) (lf 936836688792256524) (lf 110511187370119)) (node (lf 1044936279962468488) (lf 783720902490964012) (lf 140752253354076) (lf 1044936279962468488)) (node (lf 14430150867) (lf 123157785346106) (lf 14430150867) (lf 14430150867)) (node (lf 15638241481) (lf 7084387492795500675124) (lf 15638241481) (lf 15638241481))) (node (node (lf 84023517438318590189256710) (lf 3211615) (lf 7969660050658608447502) (lf 84023517438318590189256710)) (node (lf 1369129474180087848) (lf 1144013270727770164) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 66526963769369) (lf 9150485864056349065240) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007699) (lf 9150593983432754987092) (lf 1007699) (lf 1007699))) (node (node (lf 6241394717) (lf 12483387450) (lf 130851816718356) (lf 6241394717)) (node (lf 9150449853405299277976) (lf 1008923977362178134) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025195735) (lf 8412616103305648078876) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445854497302812360888) (lf 1112511165160472618) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1008911880453062808) (lf 954848892238331932) (lf 8560262115688654241824) (lf 1008911880453062808)) (node (lf 1153027620231119008) (lf 123155772080156) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6913040483) (lf 8486511172588747358248) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590849) (lf 9127018504) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1204363) (lf 141304224555201) (lf 127552476479496) (lf 1204363)) (node (lf 95119098552453) (lf 878300893987373086) (lf 8117459195324550135844) (lf 95119098552453)) (node (lf 48933703852103) (lf 98967321215016) (lf 48933703852103) (lf 48933703852103)) (node (lf 134706081079461) (lf 7084387488397454164012) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 95667109314694) (lf 3309867) (lf 999892582073188364) (lf 95667109314694)) (node (lf 3020251149) (lf 1116999921515298860) (lf 9445705857616602398800) (lf 3020251149)) (node (lf 990910679573217428) (lf 138551887888456) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1639378441399468076) (lf 7896071256936496496698) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 84628054252200188107210760) (lf 3342697) (lf 120955809267726) (lf 84628054252200188107210760)) (node (lf 1098979476296319140) (lf 954868683447631936) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136904298930377) (lf 6862945485923151052828) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131109) (lf 16577003528) (lf 8121131109) (lf 8121131109))) (node (node (lf 86441664369572614550765582) (lf 17046790270) (lf 14898937882) (lf 86441664369572614550765582)) (node (lf 4362510381) (lf 1035953267949748324) (lf 4362510381) (lf 4362510381)) (node (lf 53332690018385) (lf 9150620974244193681436) (lf 53332690018385) (lf 53332690018385)) (node (lf 8658067573) (lf 16577839214) (lf 8658067573) (lf 8658067573)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 972855590743293964) (lf 11074183301)) (node (lf 6912598055) (lf 1144001176099864606) (lf 8781623050071129653290) (lf 6912598055)) (node (lf 128107668971721) (lf 109962706092076) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407143297191) (lf 8412679162496524402732) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980732527781374738436) (lf 3359035) (lf 990900775847247884) (lf 83418980732527781374738436)) (node (lf 15839109290) (lf 963877534318641198) (lf 15839109290) (lf 15839109290)) (node (lf 119311441649815) (lf 138553498501216) (lf 119311441649815) (lf 119311441649815)) (node (lf 1648386740300070958) (lf 9371900858127027437632) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 6789122479188201341064) (lf 3473785) (lf 9445804900524521013262) (lf 6789122479188201341064)) (node (lf 1466519) (lf 954873081494143048) (lf 1466519) (lf 1466519)) (node (lf 68725987057749) (lf 9371720694350722990108) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547861) (lf 135804584968204) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749213) (lf 954846693215076376) (lf 1062971565098647578) (lf 35736342749213)) (node (lf 4228341807) (lf 1144052853146370172) (lf 4228341807) (lf 4228341807)) (node (lf 106390194929471084095471648) (lf 9297933724652820332584) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609606910172) (lf 1112519965682810988) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13355835527) (lf 3227925) (lf 108856348983308) (lf 13355835527)) (node (lf 57727112224777) (lf 963877533915988008) (lf 130855843250256) (lf 57727112224777)) (node (lf 761937) (lf 138550143057966) (lf 761937) (lf 761937)) (node (lf 66527500509225) (lf 9297996778346138517550) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117108525670533) (lf 3293521) (lf 1044956066809085964) (lf 117108525670533)) (node (lf 131403384938639) (lf 954870335466537012) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769431) (lf 8264916047727113371672) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248936145) (lf 8486511190180933402696) (lf 17248936145) (lf 17248936145))) (node (node (lf 51129505521691) (lf 10470121500) (lf 8191093040436098662420) (lf 51129505521691)) (node (lf 8120639529) (lf 963886877818667092) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520860) (lf 8264979100320919928860) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 113643749955258445950812216) (lf 135805256138778) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 106113677910169) (lf 756690508633669660) (lf 120957017227296) (lf 106113677910169)) (node (lf 1581121) (lf 138548666662936) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 9371810772940340330536) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881521099734106302) (lf 1152996279987568648) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 110512261243017) (lf 3211553) (lf 1044923081459761164) (lf 110512261243017)) (node (lf 10994520702001000833058) (lf 837764098019508268) (lf 140752387571806) (lf 10994520702001000833058)) (node (lf 14430134419) (lf 139650460008506) (lf 14430134419) (lf 14430134419)) (node (lf 16712016073) (lf 7379562419573154644020) (lf 16712016073) (lf 16712016073))) (node (node (lf 14429659287) (lf 3342687) (lf 936826793187557390) (lf 14429659287)) (node (lf 167130062766120) (lf 900822189384204346) (lf 167130062766120) (lf 167130062766120)) (node (lf 123709622509781) (lf 9150539907251877609496) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056437) (lf 9150621006130030886998) (lf 2056437) (lf 2056437))) (node (node (lf 6241361933) (lf 13422911560) (lf 9445723839029763080212) (lf 6241361933)) (node (lf 94905178124557991190806554) (lf 1035945575126450262) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025162911) (lf 8265096193911231774748) (lf 123710025162911) (lf 123710025162911)) (node (lf 2056315) (lf 1153019922307088426) (lf 2056315) (lf 2056315))) (node (node (lf 11476967587) (lf 1008892087766876188) (lf 8191345248612301635616) (lf 11476967587)) (node (lf 1859779) (lf 138548935098396) (lf 1859779) (lf 1859779)) (node (lf 15504007331) (lf 8486529186987256873000) (lf 15504007331) (lf 15504007331)) (node (lf 14167680482238152835136) (lf 1044909887320178696) (lf 14167680482238152835136) (lf 14167680482238152835136)))))))
set_option maxRecDepth 524288 in
private def p39503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c7c2848b630ff21fcc5b88b730f0e1f7c36582f315714e161b4837506de0d3c19983310e9e023c26989af15aa2b84286850915b22b9403487f90fe6073457a8af7023e1e1c43283890fbe20d456986cb0d8e22dc18383b915522bb411d874b065d2bfe1b78aff16460e2c9c84aff86ba259c9c38aff272a02e400f800f06d20dd4074876d06de008400b850d010e4e1458d80691fea1974595938d8bf2189431086ad045d4e16007801706ea1434043850906ba259c9c38aff272a02e400f836901d20cdc19a83330e9e023401193850e1a1914321891d03724e34363938ea71b2d1c9c68a30a71f1fe43f993970f1a2efa9c3caff003e003c1b4837501d20cdc199808d270e06e49c7538586660cc404783890a124e149cb939987162c1a9cbc7f307162c629c2c3330e9e4e129cac37506de0ccc3a789b7139e270c2849393938e4d4c3f989d70f0e4e1636387de95ff007c007836906ea03a41b783330662023c9c2838b15fe4e461998331011e2c0c1c487930f1a2e1c3f68b82a71f005c00789cf16fa28dc05c850d010e2d3c9c6c0691fc14e1e00f800f06d20dd40748017270e273c5be80b90a1a021c5a7938b80d23fb29c3c01f001e0da41ba80e906de0ccc198808f270a0e2c9c38aff8a122bfc4d9935327131e341c44aff81722bfa9c3c33706660cc422c808f011a2c0c1c487930b16164c2e881ae95ff0dd41998331011e005c007850d0a12021c9c18b4715fe1fcc1c4879316b54e161ba836f002e003c59189b70a1a02e40438b1b270701a432b8ff4a70302e47f6537f849e1b24323537d8e621dda9bdc3cf0f0e4de67f987e0a6ef2844552839916314dae4c1895b003e003c4af80e526d602dc2e881e31fc2258a9bac71106994dce00f8017097a068c0854ff388b202340118021002e003c2c68cff03be06ba7f0c08d1fc23fcc0cd8fe6a6e304e404342e9938e2e2c5728b47041a0ba29b7c7870f794db6085834ca6d702dc7f4536984a60d329b3d14102ea41229b2d3652096057c829536582d2056c8aa4fe99fce3fa40ad8fc6a6c720c443453618b1206e29afc30b0ea21e4c38c535da6ba082c1048ae8a6bb2a541068a7aa6b72cac1058a82a6b30e7c1d28af4a6af0c2418f489186120c8a1aec35d11214d560478021001e0afc1195353938e27543fc89b6a6a301a44ad4bbb826a021a5dbcbb717761fb459953498ff22eda448d34911214d3e2228084912322449a7808f011a005c007808112de3f8c163900ea69f005c00789970cfe144420b934e9123023c0468017132e259c4b7866b0cfe264c20b897f00d2256c288898708064464163922286bb4d1c35a86d50d921b2c1ae89671122265c4ad867f00d225fa448c993133e116400b8891082e265c28885230b1625fc4c3898b0ace100c92548918cfe265a1aec9970c9619d433f935112ce263c4c9874b047a4af448a883511224d4c1ae895aa6a7023c131820704160af44b55351802e105c0078511269f02144bf8993130e100c80a534d922a253c432534b88d240829a4c66b132d4d1e047808d05cd4d164a788e8a6871e1c3ef42e980d24012173c2e706820ba29a0c68f19c14cfe2ee8131267b06040fb4ce1811e07fc1484cdd99c213ac66e533b81fe051299cc1fd04a521864958860a66f11dc251533586160e0c383834c863b0c2418e47c38f861bfc3df533386161e341c353318eaa03fc23b84ca9bd71d3c3998df29bb70c2c1c046298e761f02311c74f1bd50fe63a9824b0bfe190a0a4c6230e0218a20a0c149066e05021fac3f906660fd26eccddf1bb21fbc6ed532f9c7e137c721532d8e7e1882995c813079e1f82994c37104ed247625d8414905720ac48e532786d609dc992c34107e112d63a684b4a6470dbc3be441787f6105a990c74f263f0dcc3be531d97762e4c3f98b32a6370dac1b881f4894f1d54361845d08fa160c3c884cb06861f8224fc49f0e06129a98cc6ff0e1e127213cc2470c8d09d613a833504f137ce1b9877a99ff03ec07c858d08b200aa67dccfb19fe341426a8d089be303742514ded86ea1df26f5c3750ef537a66f48df31bf213546f64de99bd237c426c8dea9bd3137c2758de899f733e468084d919f533e626f84eb19f14c5e046809ea62b17542c85313849e17e432153118e661dd2987ca550caa2d3a986ca990caa290a985c2fb261321144a388a4a60f023404e809f010a020c08383d706e24b32982c42925d5226e4a28898905320a444d8280a607013404a530188f21c6297fc46725554bf6019825f00dd227e415889ea5f71a2422e52f9825a038a447c8fd111d4bde29b8718a5eb251c44d52f3808a025a978c04d25df0b3404b52ed812e4b3e967889aa5d7011c03752e985920a02973c7310ef14b961b88272a5c70db41fb48cb928a232a970c32f115e253c45b52df9132251442152dd809a025a96dc26d0109034e1ed878701a54b6642192d7928a213a96ac12706994b4e4a2886ca5a321bc967c94710a1241e4848906900f11d425840d38ea2160440387e0818f031c069802aa59b1d4c123834ca5970f543c98384a593085c113802a8da31d4436892c7849e1922962c2470c854b0e28792c08ce7091c339840b0c894b0607f84ca9dff1d2c3a68efea57f018420d52bd8bee18c295dc213043e00aa3adc7470eb5) (ReplayFast.packedGroup 6 0x485a5c7c30501e602e40e6831526a2046a433c94b10cd2bfe22c855b163e2c9c5958b37041a0eee29f921286fb259c1a9831105d21d34254874f06ba1164046801f001e134c1988333066e0dbc3b683750776147c28c80e915fe2e3c58f8b27136e1cbc05c80f3175e2bec7f28b3b06fa1e1c3f085650b1a201c0d788e9037620d4432811a86fb2c7c3978b2708b2023c2ad8b370a7e45f48a4916706fa095a7f2c74d095211643e285670786162c12b9180975f023c1c4878d0f262cdc3f58b3a971f12a4011801f08b2120c1998331171e2ebc7f2870d07162c1c3c6935f172e1fb45cd4fe5811e0e249cc4baf81e60cd4199833106a61d34254808f039a1fcc5d78fe507124e1c7f58b72a70f0734079874d0172046c9cb88650fc220d42b2915f91d2201a7f2c0f30e9a1c348af864508ea02e4200811b09664d144324baf8fe6008c00f845909063f94386915f175e4d7c9c7515fa05a1e1c5b94baf8ff207341a983050172046c9cb88650f0e20d45d78b15116e08f49c34fe58046007c22c848308b6008438c86030ff22d7c4cd4b8f8046007c22c848308b600849a989c72726457a57fc2e90952008c00f845907761464241851f06ea1db41b7833112ce0d4c3a7835d08b6008400b84d3171e106c7f28aff26a6271c8afc7f313ae1e1c38c860316bf1aac3dd4aff86660cc41a983050e9a023c079915f16c62bfc5af902d0fe6047c5b988650f0e20d41c488b716024e1e1dc832ea2bf03cc3a6808f08ea1cbc05c811d10ca219c41a882d11d2238c403848b0716166c6ed8b069fcb1d3458f8b27136e11d439780b901e604744328867106a20b447488e3100e166c2454b8f8776146428f83750eda0dbc19b833506660cc44b3835306220c14174874f06ba023c010800f09a63f9411a8b8f08761914386838922be2c7c4db8b2b0e5e02e4079820d023a0c549a8d2e110cd457e00f800f062203a42548459011a4e4c9cd858b03724e5c22c84a90b162d8c5c58b9b146202e4106856d22bd3f96010800f27192e3e254801f001e0c4407483370666008411a8b8f27263f947f5c6c7066a0ccc3ef870d0c853f9622c808d0b1606e47f587f316c63f945184feb96e628fc7f2c0b91fc12e3e00f800f062203a458f89b7165602e41068fea87770dd41b7833506660c44174874d09521d3c4b3835d0046008400b800f09a6021c20a83bb0a2a4d44079938b00d2409c5c78b2f201208d49c38b2a971f01a400b8023082a0cdc19a833308b202349ce858b03723f948048b8f0fe62eca804c5f90c893f961888021001e08d47f2865d17521fcc5c54fe5811a3f947ff902f2012066c1068a34a70f08349c3539d866a0ccc1988353060a023c9cd8b8f039a1fe408f8baf10ca1e1c41a83890fbe22dc58686cb07722b1c11d832ea7371b1c32350278cae100c813538b96362d1c3fc87f316ae2d6c3c387df0d960bcc55a53518952005c0118415136e4d4c4e389bb0fe6275c3c387df0d8e273c32b840326a2409a1ddc2e90952005c0078375010e0dbc4b383110e9e0d7400f80e90a4e0eec4ad52e1929622c255ec337066602340d785d103710eee01184a9002e10541998353060a1d3426980f3157a2cfc58f806915fe2d7c08f8865106a22dc19783bd07720eec5b98b01145616047f8c7930fc12d7e19b8333011a06ec0e081af14552bfe11e823b16d64dfc55c4abd81724e2c4bf425786a60c1412f825725c20c5251dc835116e0cba174c74f12ce0d7400f8017001e0ba43bb837506d228ec28a85090a3e03a45af8ae113862d0c043939494770d743a782e90eee0dbc19989671476143455e4a3b86ba1d3c174877715fe0dd41b7833312ce005c00780871476140c55e4a3b8e9e1ddc1b48375003e003c0748a3b15ca2d8c4e39395168d28ee3a7877706ea149c1b4836f066e0ccc0468a3b1fe22b544d787f301e22bdc9b08a1c9fe3003c00f874f0eee0da41ba80e906de3fc458f89b716364e5605c938a9fe3003c00f874f0eee0da41ba80e9066e0ccc04687f3272a03c47f88a2b26c22dca9cac7f306ea0ccc3a789d70f0e1f7c365938585e626aa9c1c94f12293fc607880b91fe24e2c5ad4ff18f0e1f7c3f0858914524e0c3638a369477007c00780e908b202349a9855b01e22e0c81680b91fe22cdc51d87f3037216245df4ff18ff214fc7f88b1aa05b2dc43fc8b1e97072bd43fc8ad485d3259c1ae8459002e003c39987310e6a1cdc1748add15c22ba457a850d0a1214440438ad915ca156c4d780690cba14fc81642e980421cdc0078733046a1cd4398896706ba116400f8017170614342848511010e156c07482e9270a4e464df8b67167e083403493878cba40229c2d385041a272c5d28b4b017214fc7f8c0691fe14e169c289cb13aa26ec29f865d24414e1605c915d1fd614fc0348b56a6d3275c3f589d4897b008400b87df0fc21b2c36384bd26d12e0e0108737001e1ccc11a87350e621bfc3a7896706ba11645af8b79170608349c28b750ab61fe43f5853f16462e1c91083cf0ca21f7c3638b7ca70b1ccc5bc820d0e6a2d7c0108737001e08d400f80170a46147c07489c3010e2d0c05c80691fd52bfe3a7896706660dbc57f85030a2a2af65918b750ff21fcc5c18b870f0e1f7c36582f315792bfe4b3938506de0ccc3a78aff16be)) (q (ReplayFast.packedGroup 6 0x4d9e05b8b46a6b70f3c986899b073625da9a9c08d0b0206c2826c751003e005c3ef87e1097a41342c0936ca61b023c1c4c30b0f260e228e9c0b5168d459e1e791438bea29be1b183f08d6303cc0788a2c8beb023c15f808f0042003c356823505710df64c585f506fa0ba43fa87ef14de1ac48e9914294df29bc52191618d5e1f0a358c2e90fea266c3c3837d05d21d5c358918d0a511ac635883cf0ea21e1c3ef86c70bea0df4174916722c2463639d87bca2cf0f3c3a8830906c612f28b0c021003e003c07487c303121abc35586d515162784986822f14f64d7405d9160a2bb02ec2a0814b22911ac617487fb0fde17d41be8feb15062cec35787870f7d17d617486b1244217d48aacb3b0ff62e6a2fac2e90d623fac1be87870bea2c9c1cf8b8f15c924ee49e893a8beb0ba47f58299011e1fec52885f515aa0e4c9998afa8beb0d7c3c387510e8e116426983090e7a1ee434d86ab26b62cac32d871f0ec224e4416890f0c1a17d42fb8719165e1b1c3ef87dd07b612dc2c646b186fa1ac41744b97a2862e6c3f48b96a2871fd43f78bbea123023c046918ca09b008400b86c70d96094a57ac9ff0fde2842539d15d228605a482646b191de262c3fa87ef15ea29bc5278a730d6206241cc89de95eb262c3fa87ef11de2bd458a8b19079e424257ac98b0fea1fbc57a9155079e266c848c7510532008400787c30f0e1aac3de87df04661cf436386d526ba424432a865b173d42461579090a2ab0e645084af5933e06244cd86b1803e003c3c387bd0e761cf4074437d85d21d5c22c801f001e2bd42ae855b0a521ac40c080e90e7a459c1be836307e60f3c5c5c98b0fde267a1bec2990042003c9108b8b0ff629444db8b3b0f0e0df43dd8a250d56070c119935b22a92e2e91082990042003c53089c7164e2e6c3c3837d0f7628c435581c104662e2c1059154a2cf11642ad873d07ea48849b38a9122ce2e6a358c2e90eae2bd429484590ab615749a9818326d225ac04782bf0f6e46043585369a4424d9c5cd837d03e94d9e0478021001e1fec5c18a830e7a1ce43db823505814d4e1748af526a61fbc4c553658e7a46029a9c4590ab64d4c4c55361a6c625029a9c08f26661fec9a986ff0f0e2cec58c918107262bda9a9c08f26660a64010800f26ca1edc9b086ab04664d4c192c30906494d868c0808f26664d829b2c08f26661eec39e936192e60e4c4bb535395f60e4c56a4af585d2125c24a8af4a4431fbc3f88b26a31b1b2c1734af5a31a48848c088ef26a61fd43f7936115e923be047830b11dd4d8604785592666457c9b089e695eb023c57a8bbf07260f3c6ed8b14a6c30e645695353960e0e4c57252219fd61564910808f26661fec57d839913dd488653082f5164d46364c584590fea1fbc5c19181231a055c2af808f2666474c3c387bb0d6229fc1ca8a7a8d63023c010800f05721ac411a51d3811e4714552518186120d8c1904b83a3022e0a8c6c08f231a15644f091c58d5e0afa8c6c08f0042003c55082b9057e1ab411a5183872a2c1a8c0c7ef0ff62cec54191678f0e1abc3dd515f87520e4c4f55155811e41c415391c4a05b09f48c14ff3a5c224e27f5cb83172e1fdc5934b838fea1fec59b41b5879a06ba0d8c1b1068606d257fcaff02f6059482d4b4797062d1a7f2c75126f52ebe39c86ab0c421c343dc437d87b60df25d2d18d06f6474a5c7c73d0f792e0e9b29366968f4d948a44affa0f62ba68aa8161231526be2ec855c923717e431048ef87920e021bec08d020e4d821aec3630e860c24010800f06b90ba6174899686bb0c7c19084970f861aac357823285d3259c1ae8023002e003c3a782e909520df445788ef0a32147439a8515082a2b644d780870eee2b94034833506de409c56a8aed0fe6191c3638af691df0d74457837d05d21d3c4b38aff15ca23bc399877706de2b545c187f315ee1aac3c387ba91df22bc5728add0952008c00f845909061d3c22d802109a62ba45a38525135e03cc477877706620ccc1b78ad517061fcc57b87870e321f7c363860291df1d343a786ff0e622e0c57a87eb15ee0f3c3ef87e10d6a1b1c2b28aed100e08f432892bd11de24c448d4b47915e2ba45728add0e9e11642938ad906ea19743bb873115ea156c29f927095ff22bc2548023002e003c291851f010e10544d78ad900d2409c57689d513762ba24eac74f0e66402419a87769377197480f48af8e9e1cdc1b4877686fb1d3c4b3835d0042007c00b800f06220df43bb87330e6a08d445785230a3e03a404393911376272c9ca8b4a937708345d78b8f137522be0108311001e0d743a7837d0eee1ccc11a87350e621c6c38286ff12ce0ba40478aff168e22bc5b887eb16e60f3c1c48397160122be1ae896705d21d3c1be87770e361ccc398873500420c440078235168e2bfc38286ff0952005c4578ba50fd62ea41e787df0fc21b1c3658ff304a60d349b983f6915f11642ad84a90e9e134c1068baf115e14945ab87eb16b60f3c9bc48af841a0d4c188801f001e03a445789d526d214fc1e787df2442194436389ce915f0c143a680f301720c548ae88af0b3620d48af4b47801e0c4400f8b63171608345d78b470a4a03a44e38b8f8172456a57fcaff171e0e8c5cb4b8f95fe0d4c26987f9205a2e941068b8f26a614945ab8baf8cba) (q (ReplayFast.packedGroup 6 0x5640b0907284af008c290850b002e10542ee85e70272095c169919d02c242ba169c16502f6417c830842312fd095e12b8fd502ca3f2212bc17b02c23fea0dac0b3116e2bfa0cfc19f036a267a0e0d361023906d617481b50fd2266a0dac95b06fa1efc1df819f05d21d1c2698361036a0d749b281c10376078c4b9872312ce257c4cf8963016a0f1c078825702364d843b041c18f7e0d749b2837d077e02344af81c10b8a06c44b980b505a6258a0e0c37d0f7e0efc4af835d26ca0c0c8e981c086071efc1ae9365036a0df41df84850a260c0c0348ad923a627ca1aec37d0f7e0efc00f800f06ba038a1dfc55703d2061a1aec7bf06fa007c00783bf03d20d721dfc7bf06fa007c007886506bb0d7407241b585d20d843df837d003e003c26983bf0dea21940da80b301c6039408e836309fe0fcc1e686b0836b0df43df84d305d20d841df86f510ca02349b28879023a03bc07889a7036a276a4d3c08d002e003c5a38fe90b8a021c0d885070d6121e61be87bf09a60ba41b083bf0dea219443c8abd13470f341f948b782da05640b8906490f30d84269895f016a287407881bd023d1bd60dd81e903c6048408f80b301e24d944ed80b514390efe3df837d002e003c1df848507ea07a4040936a85a706f416943bf8f7e0df443c83bf0dea21962ab81868deb007c00b800f01ca27dc9b28add016a02047f443bf90f20c0c17487bf033e0df42a9818706c21bd450883bf06ba474c57b46f58aa6061c1ae851310d220c44a083610e8e134c37a89e713e61c8c32f87608deb13fc289855310d220c44a08865106a23a41b08747011a007c00784d306ba038c8e98ae115b203cc32f87610dea22dc258856503610c0e3df837d003e003c52c855306ba061c181487992ce0df43df819f05d2005c007808103c607a42e885dd10d220c44a08865106a23a41b08747003e134c43c89a30ec2197c4c1851306ba2b6451489f301c602d47f049a383c607a43a3801f001e1bd438d8723116e03948c08adc916f134c27f835d0d622874570856d096121e65b9887906ba1c8c57b48798e8e134c434883112821d84325865b105f2ebc5d447bf92f6067c17486f98fe2267a1dfc0b30e8e134c28984ff16b62e1c32f806901e604744328869106a20c447489410ec21bd438f84b31752100c5d7866517650ee600f800f030e0392167c1850fe2275c50881c7059d067e1be82e9033e459a191c0b705a50c0e4ef8a4b01c6474a167caff168d070656e936713cd067e3c3875109a6067c2ee85d126561f843ee833b076e0f541ed83d90d6a1b1c0e08323059e0c0c39e8a2514420e2c50e43238e8e269c4d589bf139e0d7c11d87210caa1d8449b8835122a4af44e586ab0f850c0e2ee81c10d6a06ec3a3801f001e134c1b080f1059e1cf439c80e90606291c52c8a6914ca292c05c823f0bee193408d934d0c610c0e010873d001e1ce411a871b06c22b4c3df83050e721cf438d86af26ba06241dc80b514e50b3e0e0845b08b2008c010801f002e003c3dc86ab0daa180c38c84830a0e021c4bf8967131e01a44dd41c18046005c007873b0a2613fc3dc8087082a1b544bf898712ce256c4c98069204d067e3c38303033e1c6c38f87210e461ef49a987870ea2023c00f800f0b8a155c2a987e101ca2d9c58f89bf145627dc56e833306760f541ec81c106462c0455c822b029640b4545419f86064d4c3c38751003e003c269819f0b8a155c2a987e10fba03941db83d507b21b1c16783bf270a26da1dfc3bf144a0bcc50c43bf877e07040de89ee877f03c416986f9060e0efc1dc80b7163d1be64f580b716010efe0788307071e0ee61af874713ca281411d865526f50b4e04690f122ae066c8a042cf803e003c07289a714a2293c50a89df14b207040a580b72281067e18193530f0e1d443ab8747011e134c1dc83b707aa0f6445d87dd0aca17342be86f9134e29445278a47142a0d8435883070382067c41a8937077e1d820cfc879116e067c19782cf05a6475a37cc7870ea21d5c1dc88bb0fba15f42e683d907aa0edc18193530e8e134c1af86f9077e1d8449b8835116e20bc4d189ab138608ec07a832e905f1e1c3a887dd0afa4d4c358882e91770d0c3c38751002e1f6c36385ef08de1b6420b87b90e061cec268852a905f0d7c1ec83b70f0e1d443a384d30fba17341df8761126e20d445b832f047625ba1dfc64b0ddd0ee618193530f0e1d443a384d3261a1f7c3f086b50d8e1b2c2b2857d13660d8435883b9077e1be61838afb05e62ab21dcca51149e291c50a8a69060e0ee40e0823f065e22dc45c8835105e219443d811b033a02cc0a5818512bd0c0e9a987870ea24cac2e2936d12ce1d44995857d09a642441e7930d0aca1f7c36389b30d620d8435a83bf06060c14826836315a50efe3a384d30df22b1c5868b7d04760efc19788b7117620d4418893711e21d84403865f16d6144c98746f98e8e195411e8761126e20d445b88e9122a0cbc31886f909622c0c1e08a2c95a71d1c5548aed15a608ec1df8655060e4dee1978761116e4de64a78936a6db1c6c3de49b38e8e269c4d189ab139e26cc4e1835f04760efc32a830701ea0cbc45b88bb106a20c449b88f10ec21bd42585167a2ce0ba49adc99b0fee25ea44ac9311129459e8b3935b12d54da61fb833505c5) (ReplayFast.packedGroup 6 0x6ec0f18083130625cc4b1895f0e4202d4078811b10d220c44a087610c964c9a18fc2c1036a142c3aa837d033e269c18f83b9097a06144f782cf0f0e15f43f088bb0d610c7e16081b5033e0c7c41748358cde29ca417c9a70df10c7e2e88755083a005c3c387e10d620ccc1a083430d8e105c26887030f721b5418f8276905b0b040da850b12b514ae22d802300420c2439e89bf0f7112ce0479332836b10741be819f134e14ac1608a1d036912be046910b05d3066c8c241b5833e0df44d3841d0a560b040da81eb07e906d620e8017004610541be819f134e14ac3a382c109a606d459189ef163e1c8417484b3165e1d842018941106223c423a808d149612bc512856503c206c2174c7530cde091c8048993165506d620e8017004610541be819f134e14ac16084d30fe220bc49b8939106a20b448a88e311d20ba45b98b87142228fc390847503c206d424642e9883a005c0118415003e11642418747011e02343c382e901a611cc50c89db145a12cc4d18a370f72100c11f87390c6617dc51a48e991d2107400b8023082a1d1c269898713ee27ec5088a4b08e6100c502482f8e8e20bc3c3847309661d8438d871f0e421ee43558b668967192c5d784b2905f1d1c5b987210ec2192c32c882e930f1d1c26988e9130e2dcc5c38a4b08062ecc3378baf1752264e32c9271234205a4859498791d2107400b8023082a1d1c26984731306261c4c984031495268e3c387510e8e003c011845b0042007c35586af0c0612cc4d186b12686174419d84bd0e321cf407549a38d6a268c54c8a9514ee17dc11f863093470bc44b744738ea219bc363827886fb067c4d382c109a61cec28b85530a2613fc1be81bb0bce29a423944b38ca619645cf4473932e25fc4c3895b131e1d1c1b080f30cb21c7c3b08937128220d441888e910d2047c08d80b3094a11cc25984030846264c337925a86fb0b042a9873b033e268c2f7837d134e265c4cf87f1151b0fd44bd49a38582154c39d936f033e0b0427f89a708b2164c55e89a28df325ec37c89969347265c4cf87f1134625ea545ca830fe22a72539c2470c8929a635586790de1299600f800f0262039250ac3cb1429298625e895e94bb453c827815b228929662b6924a949f185438c4a4b81ea11d42594a2b8e9e28aa510c5c50ba20ee45104a2b86e64df2510c4bd030a282250ec1e7030d285612182e293cf1d3c33e877693af1d3c9be49cf888211c24e5c4bb0b1926fe38c86ab0c0526de22082769067123c38c431f802e003c176c13901050ba61ec86cb04860bb2160c19f05d20b0434088ae8583067c41982e9033e0c241b2873d063e0874190808f2666116416083f507e204c41a18345079a163c4df80e1030226dc4e1c70f0f7926fe9bb89c3137e2bd43f783991521270e58887ef160d26fe54e8399141126de29785290d06134421d932685d3067c17489a78e9e0dcc39889a693671ce45af48b5811e4712174c2e9033e20ce45989971066262a174c2e9033e008400782c106d60fd41f88341116a07942978683264e09cc22086f10d5622de3578236916b023c99988b711690b06160931c85d3067c0108017001e1cec17485590f7a1f0c0c487070f0e035c4db89b305820dac35586af046e0fc41a0827304e21a0c04149b7936e067a4d9c08f26662c4457886af07262a72174c73b011e4ccc0cf82e91366265c3a889b69367067c4d9931d13771d3c4dbc373134d26ce0cf836b116a1d3c4d3c6810eed22d65888af1072a2822174c73b05d222d445bcaf5116e2b943f78af6916f023c99988b70fde0e5458c48b7811e4ccc8c148b5833e22ce1b587be85d30ba457287fb15a90ba6047933305d22c1c1c58b2685d3023c999915f1705095e06e855c833f0ba40cf883304ad067e0cf83f491631d1c39088070ec221e69bc88e8833f067c12bc2571315067e174819f10671fec4bd42c1a44245520cfc19f03be079409d883304ae0ba422c887915ea3f941e787870a0a0b042ae87bc90f3067c419825705d221e47f28b8a90f323bc0cf81df03ca20cc098936504ae1164282855d0f8621e45308a59149628548ae8a4e90f3008400786ab0d5e08d49ae8a7302c605e4432c17d20c920ce12b82e9172e067c7f5836d0f7f0f3c1f844bd836a2d1a160c75108b21bfc38287e1097a163212bc19f05d2095c0f382c103050c0e1ea930c8583079c04687bf0362142c290851709a602cc06a813505821c843918adc85830c0c3a382c114b2295452e8a1508ea03d4419882d11d624e440384b30ec210a47fb8191200120ce471848b0a7a061a160c30312e620cc1828747030e14f41608315116222cc41688311272239c3b0848b0cbe11d45a142c18e8e023c1038209041a219423a848b11c620b449c87610cbe2a1c1608b4a90cb023c54682c116f120ce1828747011e2cfc32f8761127220b44588315040e08241068a8b16ce0b0635682c08f7f079c2e281868deb20cc45a430386be0d5c525425784ae067c28585210a2e0c0c17446b18ea21e1c3ee437d8ea21e1c3ee86d90f710c0e26989870606259a0dfc1bf12f50c0e4bf898306be11d439087470cbe0c0a1aec15b22950c0e3b08939105a238c24642d39296238a12bc19f12be095c0da85c505a60c0c0b69184860702340d8905b20ce40d40ca896285a7)))) (q (q (ReplayFast.packedGroup 6 0x4b0e3a992c48c871d4c32146478ea6191a20cc3fb083110561fd84148c070ffc30146738eaa19ca050c08d01410276046809ca5831d549614baf8eaa4b02264c755099113463aa84d089971d5426544cf8eaa133a593c08f175d1c2e3858b26934f20544d341b58fce06d20cfc7e7033d4cc628293309bd70adc9a0467d8cfa37aa77fc7471dfd4e1e35e8573125324a447cc92b11f14e161a6812f062e038a9b4c53526d14df601e81ff005524b647e892ca6f31f1c35e4aff8a62172c57f5377807e08ca9b7c05500ae0d3259bc08f166d4db629885cb0b194c76018811500d92106463884081171d6477040898112003404542df822e16bc0eb4239808e4c72118c239002608c204fc08d00ba0b7c04f536b88f214ea9b4c5330e314d9e0c38be6a6bb09bc1a65187a30e2d6e0b98b5aa30f41dc0b39186a6a7227c43a48bd865e232445e476f8ede14ba437c94710dd4d3601280e8975f1a545d7534984723fac15f532b84c201c2422c94710894c7e1fe845ca63b045c213806ca61f00bc82652cb86164b2a986c5310ab94b9e1b581f6a37346e486e816b20cd46e60b3817f2371382e3c887e09c0f4c241804dfb9c0e37ec3f78e0aa5674c2417e52a585b20d32950c36d205a051a910c05323af00ec04051d3a05a04fa1c2c30b07a60e128c5c11700d9416e82d817302ba05dc832505ba31605fc0b5905aa31741ec0b3918aa38b1e94647518386f631c28b3c70d0d221914369515f9922321c3f78c8c899b1d5423b8501099945761858384930f162c1eb8986a2ab1d54266514b87c60bf28a0c6970e3143c61f283b2923324f448c48ad918e22b2848c1f303de0db41f84b5f801a2d7a82fc4770e3141361309304a06f006c1194b5f803608ba5adc15d20c12486490894716bd21b65ad886c95e303ec578485d803a117241dc94710b901ce49a883b00e301cc0008070a05b0d0c1f75027907624d44534ffb8b161d5408384cc90bf24d442f4ff192762412476c93d11d92cbe0468b2f0b1a027423b850100b613327f5c1ff04693fa61ff869508b93f9634b86950e313f860e78cff90da251443e4bbf80a64c5a534c53114d1221e463888691c70f8c0e9486790ce238a5dbc1810ab92ece2f08470975f081414b4ba98fb6163a5cfc3ff0e312e5e349845c971707fc1174b839bae0e2c6e84b7d86da0fba5bccb0d03e92dce099834c96d704b4041484d918e21325b3c12d01c9220e495888296bf229417e489991322d6e4a288a2969f246449e8950969714c42c74b438a621f4c5a14b478a622d0e2e4858e967f1cec3dd4b3b811a014c04e4b378d260a5a599c8ab11bd2cbe3aa87510b252cae3aa87510b152c9e19e87150c852c8e017806e90e724ac4394b1f83fe0b0a58cd0730b6e42b2588c60724212c361f583ed06992c1e187830d00552c0e1ef882696031dcc29448ab91fa22aa57fc1a70b192bde57b8aff0b3e16ac9594aff95ee4a942cb92a695ef16842da85ad25412bd6347845c95e30214041837102852bb60d081a506992b9611e92bc95c3115c2c64add8d86117256cc10309952b563a883d51fe11f863a887e095a71e343dd4ac786e609da55ec30901aa0d9c190438186160e02552cbb7154a2cdc3f48b3a954b1fc43fb8bbe953b025454cc06d109f213c4a28836905f20bc7f5934917252a560468a91866e0ccc0dc4a8ba6b6265a534c5cb0abd0e061e9838094c30dec0b389ea94971d3c28f83be946f01bc51ac935107528a64cb87f513151df63a7836f0cfe1df2512c759132d28863a7877c943b28744f5839b13c128761ce83af14fd22ee45d899a9423003c00b836d06d602024c9c4590b1e264c2c5494da6f225324dfc74f25cd268e1ba92e6933f17e49964993811a0f344c3c107035d253e39a89ba922b0f3c40883f691d30f341f748bf80460084007801701fe33fa45dc9970fd2267a458c08f011a0f2c9b44869866e0ccc0d74831929e2532417cfeb166520b63a783730eed17be0cd814e8a570d0c1fb447383d20fd21dfc685263d0df6467893510a50c7e04a8007029d0b3e09a80828583253c45f41b5836a25fc1be8023003e116416085070906067c34182cf0bce17442ee8021001e1bbc37886ab0d5e0c7c3a887870d8e1f842958333068208dc139431f859e0b040cf837d036a0c7c41743b987ae0b8a191ca8b15490c7e2f38021001e0efc1b58a6526ca25fc34186f10d561abc11b932504e50b3e0da82c1059e11bc4bf42cf836a0df40cf89a705820fd418f8323059e14844bf4323811a06c42f78557037d0b3e2e282cf077206340c281be863f067c0da837d134e0b04011801709a60c7c2b285c5059e0c8c58d8b53167e247441687f106b62d2c5ad857d08e62d0c5a780f50c9a22c2191c5c50a420ee40c28a60859f1714191852107720614167432396362d4c51487f101a62d6a167c5c50772288425e89ef13b6034c167431f811a06c44b182c10bde155c0da837d003e003c4af898312fe1484072832312b506d6160808d036a17742e2855703620fd40df831f12c506fe4af81bf12c512be046907d20b6066c81b431f895e47820dac19f134e265c16081b506c20d6c18f8a8c905b19e45d7431f92f607ac4ad41b58e8e10741be82c1033e007c00b800f09a606d4285882d063e0efc072936507ea) (q (ReplayFast.packedGroup 6 0x21ac48554a980562c1c124834ca94f11dc28291548f131e243c5845ca94b0f1418a54a3801a006c11b54a185c20694050549f85920a0a31bc43d00b218daa4ec7230ec1526e1e4915ca933017c98b54978f020c52a4ac059082a142c0415493900a0f643659340a6c31c84278811b26c21d7aa48cadd0fbd3ba637e870909453b9e275875e9bcf1cf455e4de58172046a6f1cee71bce37943268de29dcf3ba432d86551dcd3ba677686511dd1523e3c387e0a91b14c422e491f90ee247aa45c78d052952261ed87e4a90f176ca3a4ae195c2162c1ed87dea90b14c42c64893921e224aa41c4570ab94e5e2e49396825304ec094834ca71f4e3c41b5481a6ca08c2a3fc1a7013951f63898698a8f70b14050547990b22382420c84111c151de298858aa8eb1ed42ad5473919e236aa38c2fb013251be96b88a2a8db0b1c96b889b25de0024a29546b8c760d32a34c019010d515e3a09456a8cf09ac13292bb01560d32a32c00900dd518e01580cd046d06ae0d5809ca8c30064074545f8a721a5c22e545d8876020aa2dc4450111516642c93fea8af08ac9ab5455859a0262a29c2a1050124c602c841712621052a28c05907f610ec48e544f86ae1d72a26c2d125b9512e428886f029d51262af855d0e761e2438c544787f610e448e52ed8152506a1eac79307aa1f7a95ed2ed257951160c681d0a887063ca20c099287f1aeca1ec92d10ad4eee43793ba95e32bc4041543ba8160262438c8cf10e150e62e2855aa86f0c441075435820e133a9aec26926b950ce09e812b069950c61b38320a85f124c9ec542d83fe0adc11952a585aa4a92a15c4db03a150a60d581ad0699509e23f9154a84b14c42ad5423815a50862608482a83f086c015541d866606caa0dc191029d50662ed855aa82f12fc1a648e780b601741a646fb91ce1bea475c4750962122c16988ea87130f541c4541582664dbaa09c01b0469504616882a5259e0262a07c3fb25f550369ff81d12817220c42a4bbb80762eeaa04c1250699501e031834ca80b05045e15403831e0252a00c0a9017d4ffe0ca8094a7fb12dc24153fb840a180a9fcc25f26094fde12182e4a7eb0a4414a824327e70f4417553f1858e025a9f7c73706d21de29cfc03d273d4fb625593daa7d70dac13953e9833602629f3c0e30e8603929f2c78d07094f8e0d38b3aa7c3027c5768b3aa7bf178c2af53dd86ca4d5a9edc62d08094f66346868b0e314f5e05481610bdd4f5611782330c3e0c82152c2a525794f4e2558406a57b07ec95e53d1803602029e7d3690e321a3422e53cd8cb234aa9e5c6b30f6a1bba25cc4b909054f269b9884f00d54dde012823281db4ddc19040e781da004407353c78a6a45729e2c7af0e314f0e16e8dea922f245c487860ca7831edc98fc7af26d24c7c38c53bf807e08cc01280e4a71b05849c6406d946a01b29dec19b01294eee47b8570a6174c2c04853b98956325296fc03703f6024496f92e8a7330b1c9d88851108a4bd49cc8090a76f1d0c19052d9a5b202429dac3d50f261f92527c619149d4ece2fc8642a7630b1c96e53af813a016c1a653ad88ee132a96ac13725a94eae263810aa75307fc14a53a787a245729d2c571274723e446853a1919620da9cfc26d01014e7623d80b0a73701640415399800a0a029cbc7d30b151dbe2f4876e82cb02a40b2814ea72b1e5c1c25393869a4e46080810500554e3e96b8094a71b02a40a7538b83f60a029c4d33108294e1625d8412a6ff4dbc0405373808a4bba983c70f22a94af61688280a3af07f40155167807e4e127f4c0a902a537c6316840899f3102458fc6bb15eb24b44694ae5825a475a4acc0450129255e091812f0699252e02f80a2929318e412949478d262cdc58f8292928b066c2f78007012918de31b84168137002404d493d80be027249ad2d7012d24ce047805907f64df2498c053260d24ae38391669213023c57a474b8e962b92403c7431be11f3e27b8cf88e9b1d2c95e46338e9618ca318c74b0c610dfe183837e89631d3425847cd8e9a201a3afc7470ebd1d8e3a387628ebb1d1c3ae47618e8e1d823a4c7490f991f2e3a487ce8f931d243e443158e921f2a182c3050629239618593889193023c7f448979192225a435c8c910d50cbe49e832e918f24f447248a1918e228243bc8c710ed216646388589117251c44548f1921223c2473c90911cd244649889109247252c4a4490f9296243a47ec8fd12b1231647e88c491eb24ac4ab40f7926a03da479c93511e5233e49a88ce917325144914863928a23d237dc9330df50cbe45c832e81ef218c07b5343811a06c24d1c74f13451df6411877c877f1d3c1df4a738ea629ca41ac75310692b6623f8ad8a6831d449a149e786e6279a991c75326fd275609493728ccf199c4ea50098ea64022459c811116537b63a78deca6231d3c98853138e9e4c8a6f9c74f1be54b1e3a9931284f31d4c13c4295811e0a52147c08f051d106e1fd841a88270fec20940a3811a028a95fc3fb257d1f763a887dc870f0c2c1c347e58ea21f923efc7510fbd0e0e18583828527023c1494297811e0a5a148c08f0521120e1fe84828ef71d3c3bd47778e9e1dda3bac74f0ee91f8e3a887e281630c3c05847798e9e1de2190c309064119163a98644a58b1d4c96346498ea61922320c7530c81) (ReplayFast.packedGroup 6 0x2c7aa9dc5d508e150ce77d90b4a4bb019ca9d921904b642d415582c3183531ae1b3831c983f22acabb40bb80be3e647cd9499127a0f5c05d843b082a105c25f86c9049e0d34a19808904de1ba437585e508e102eea4c893d07ae0634162805f1f323e6c93495b1083a10f421b928124ba1bac16e809f0d9248bc20d84a9020e0d34ada95b7243200f4040810d25aa0d9c09991e522ea16dc23688db11c223cc44384fd09f6074405d8c1f0caa31aaadbc29b04ba20a2adad22f04aa09ac90c829b105307ec17d8829114956c69349499127a0f5c0c682c500be3e647cd8415082e24c408386c9049e00b401d803d069a42d48ba92192b62022413792c30dd21bac38984cb2b67174c23855b185563e647cd810d25aa47940b6809110962124455888305f60bf40e8825d07d216dc94092890dce4972abec05f2af95676ace8096a8ef12eca3b55af80b20212ad6c04d1be1471629e92890f860f9c8e255ab8cee0522ad4c1672345569e3e39288ab4b04d404455a38a4637b2ad0d22f054e42d2acfd3e7093a039275ac7f31d6940de0069036ab3b215c49686bcab37006c1fc8416a7f300cc9fc5569986230ac61187750ff21cc46194b1f963e55a2accc6bb1143228449755978c5618b49279595886e564e02c8416ab2311bc65e558f8e061c3c3dd558d8bf21902ac5c5e708e156262378c9aab0f2efc8924573a7fe16a43e3819510aa23e42b95305808e10a498293a11be10ece3d283b2a877063ca1d81d2ab0b0d9418e558384ca07f4117558181560494074557f8c3e185c38c5387813a4c5c0c682c5270d55f646f88d7125a218c2b9856f031a12a4051841b058a18ac35f557b83ba24f245ec35706090f0618383c1117955e611e8632a2cf07f48b346338bee18ca9d4c2b7275155de1f1830095e3014c5788b3aa8b3531c026945911a955d6213804709564e9420355738b9a11c2ab8c173012151ee0c6947aa99b232c96b804d298a025425494ccaadf115c3518560aadb1764ab5c43308e155a60238408aacf171c238556587d216e40eb556383fe0a3aab0c09d03ea016c02e8b0caabf13fc265555d8cca4b1aaadc10d03ed55660d3893ca8eb14c42e494749bcb14c4484432986aa3792090c0f50f99046609083290231555e1ab875ea80f0184a035555928a210aaa9c9430ec13ade75b84ef09d23b22758ceb51d5e13ac7584ebb8b6a11b275bceb709e63aea9a6c025002603a26b5c03f269a08da677c2bf1fd60b0a245c475091502d66b58cef016e02d2420c84108d902d605a8e8099df33bc66b555187f61172677cce3017633baaa7c05f0829553607f9154aa97011c9e95549921e24e2aa3cbfd17e613645fa5545801a504a7f9cff30609550e5fe84eb17ed550601f80e92a7f009411a553da8260202a30c03b28c20202a9dc68304e954e61c68c64aa6f12a4a62553597862fac05c8bf29ad7335c6a980b91ad554ce1f18cd692b3066c4ac553182f254be15a8090aa5b13c4390875e9347148c4d145818b020f6c3f1552ba22244943039122aa53105c8aa552781b6032c015552589a6132c3e7538f83fa114c22c803d00ae00aa70ec045271e01ba70cc4631f0d33de1578cf69c2f385c7168e1d0716389a70bce171c3e0e5c70c4e1787220e8c70b5523885a109c9225521a48e547e211925491d715a44754d0181ba3402a8ec4272499546e07e80f90055546616182949e2b11a478a4a99808a2a6404b551785ae0b6c1a655158c420adc31255138dae1b7ca795511843a1d129bec45308b24df2a87c607216554360cd8d08928b4b4c96b894491bb21cc46e550b84ba096c7fa55098c2a4da267dd3e919f621440019507908a0242684c0351a115416022804d1fa1540e081802aaa03118c92c54ff88d23bee231925c9db70e14a4d81f49daf18f420d4d09a71a05844398849012134163a987510da534063a1889099ef0ac4154909299eb310c62084df189133ce1eb83d3166d137626e8cf31a0233d426f8cf69a03139c2708ee099e7137476b8cf309ee3b6a26ec4dd1a1234042798d049a1313e427a8efa89bb137427184e51a1153f62b387cca9f720c448054f98dbe111aa7bc81d03ed53d623190a8a9e753b4a78c46129df118c85a54eda4ba53ae23490aaa9d353a480b8429248953a6210842f20293aa61d683951d51535621594d4a9cf49640cd911aa89f1c8ca2754e5a4b6118c85954e38842109492a54e1808a01baa6fc061082d53762348f32a9b700fc07154d988d2413a338c6710a321dea77bc0a919f53bce054816319f53bbe17e946f25b933ee9f492d10bdd1f3e67d87cf1dde138426d8ef69ddf3bcc2768efa8f9f13c43e784e71ddd535e2348f98a9ab108492354d3a6de021aa68c4692501533e26584d1081614baa66c18d0b19514e02c841481370a8416382fd114a228c97a92d70136514a5cbc08f172d510e1669442820b041407d8082a5cb020c042824325c9532e041808515e2090ca1954c98f8e15ca426c84d125d531e25594c5809a101aa61c68f052953061629316a97f10dc23854bd835207d2a5dc7c71b2d52e62898446a96f011c20354b5847a194413154b3845e08cc33a88aea9631f8c3ee83330dfe1de26f9c6850a3237caa57c71f0eb552b6364824f0c8552ae20584cd068e1912485c11f0b82))) (q (ReplayFast.packedGroup 6 0x216c8d7c463235d216e0478311021a216c231917a90b700d40548161017a216c969846302a60dec91c52c7853e4e628e9c0d508b20d9c1908de70e86156a5b8d1d30a82150c5b851d393ee14fc50651c588b20d9c9db855c945b159c2b58a2c9f370fec1fe954c9f3326344c5802a901b042420684cc8f7f0dbc40687be84730db40f291d2817716dc23640959f323e6c11c9021286602548f280bb25120fa4493912500a62cec5df91c5020a11bc220844324d24a042dc8759245f321c3be8cbc820b0f5c0418085020a532c09982430699471685a82392042249c8928bbf058a02548f280bb25120fa4016803b007a45d490c816d0556329e17e93090121249e85a8927245e0b1c04a91e501764a241f4829f2b8e0262493c093012a4794493927b032a02548f280bb25120fa41fa81b11811249e04a91e501764a241f48927194e4a1c16695cf0131329e349808f012a479405d928907d20fd48e2897d291a49ca493c0952b8e4792204c3f518a1101e166959c82cb125c29340bba8661b7c9438239204202ec16282cd2b0d02eea1986df250e08e481086e72502565c0b2927b0ba602ec62c8cbb295a4b1c99187011972514421b95a70c464df464b40bba866059493d85d30dbe4a1c11c90210dce4a04acb809523ca101c89280bb177e493c9918409083a110493485af24e614c435d8927119e4f6c25484df0b16202c664440982ca49ecad99432859f00ec1674407a866059493d85d30dbe57b20b2d4330472408404a91e502ca16542d189cf24d10596a1986df250e08e481086e72502565c0b2912501762efc9918cbb08de1794af7926882cb50cc36f92870472408437392812b2e02548f2819528810256a19840724f6175423895f5012a1b2c16294330dbe4a2436e928104724084203927b27c644942ea841d086e1104927926925ba1d64428885310de233ca6284a90b164c54298818d24e6468cafb85ad02ca32f48ba8775115e37b439a9460812b50ccafa86df25121b74940840724f6175411c9021012a14c42389273088257dc93487590b5a316465e8c2b05e61df46434095a86657d436f92890dba4a0411c9021080e49ec9f191250baa57a420e84370882493c934804d0eb257e42c6858b031a025442988cf298a10246538ded1332265c56e4ca7a5024a24a1982392042110493487592bf61df43ba83bf115e4c4439a87312ad251842ad865122ea49cc2438ca6abf732f42708bdcabf350cc36e92810dbe4a2411c9021088249a43ac8437249e107425494c511aa21649d8922f172e00741fe8015133255341df8080abef4a24940926926421d642d68cbcabeb08e4810840724f64f8c89294330baa57b694395ed08e157ce12782eaabe31f540d4858eabdf4a04927842518a64c8c64d55eda86608e4810841d086e110c92792812bd74bc4026837d1be157a6203927b2a7650caaf3c4412ae5101ea1982392042101caf2c4412b15569e64b808900b2105c0418247007a05241398cb906e64df632c8cbc880f50cc11c9021080e2ecc93992690b2e1594ad380590176105420b9125095218ac9be9287059a57743e392890dce17ac62c94ad049e1c4c17583430995577635f89290add4df67cd82392042016420a8ad90176449420b83fb24d250cc36e86df0d9218fc360928125121d64aee8c5d132e0b1c22e922f08fa4df42658baf066e578e1398088abbb37b49908088ab4f50cc2038bb324e649a42cb8565249e12acaee9125009a569c97792870dba1b7c9409289084a1d6464a8c9d099e0cdc51055a7895650cc4298855119e23e4a63856f084a4a0436e86e72b4e4a1aaf0c85911fd577611c902100a602740d091a3099e32b40ee8bf502d242d2203d2690aca50cc11c9021083a10dc2378443249e4a0425595dd298e4f6c2039125250e010c04e81a10dbe133c94495df8b4232b2aeed26904724084a198437249e12ac22192810aca235442c95dd0b424a2436f92872b2e4bc48928053013a2efc0d09323099e32c2aeec8d111f249a411c9021286610dc92784ab234608e48108571031a066c59d9124abb737b4040409981325766a3782fcabaf0f943d287fcab9f0abc85a55c98552452aae3c18f234556a60418683010155d60fd92e8847342d477d95a9216a00bc11c928104c20abc17d8301058a0f9494486df250e4c14166924f2932449211cc6e725120f9436e92870472449416695a92aea42d292ec5312b9108e637392892b5242d492e91e507d208e4ae393168473573c0c686e7251249748f283e92b5242d4017805f249e0fd4157957102e60c044238849146a220c11c81cf24d201a421f8c80ab9f1b9c944925d23ca0fa4ad490b50142571e1629575855e0bf292ec6e725124974ae795a9176619dc341843f086a49a49279575013a0284006801b058a08cc14c83e505f955d60c681a724f61684aba525dab9e56a485a921924ba57541f495c6abab096c1558300ab9f573c85a55d3a5961642adec1152b79574602f802aab9f119c93955cd805e572e1578090ab5342d44528845005e56a2ae4c5c70b1d56a615795a90121571e5d991e4ab8b12fc31f834cab8700bcab855c1855255daadfc1172b7b10c403855bba6e60b34adb55b9858e4fc4adbd46f05f556d63e3959cab63115436943b387ca0eca58fc62d0592) (q (ReplayFast.packedGroup 6 0xac48a55661805602ac952565f824a02ac085565d8322238ab2dc2dd2931596608393acac8b0a74b2256578b12209ab26c03d04d65932b2ac025045d238e0ae88e2aca70b745df42e185c206b4051565187d216a40e9564f82de075ab26c317045d592e14e815d06f6527c9a99628ac931f1caee5647832215c2b22c3e306f60bf489788a2abfb24f4afe9498ac870b2435d564187d20c02b1fc6bb1172228ab1ec55f0ac612549b4563b82e6074ab1cc17302f24542b1bc08d00a600f4583563580a6017c226541f845a507a9bbc01126ed58ce184830d046d58c696284350c8506ae02d81aa95d305cc574562f87f6112c4c0562d8ea61d5402f841a95d305fc574522188ee12727f3c16702f23f9a8acc12d244105ee900817b22b158ae3a9841aaabf11dcaaf562983220542b13c10101f6536ab12c1ff274d588e1358080ac43014c5b553a7852a4e9c148561f88ae1acab0ec1a70141586e00a8029045d58663a09356ac2f1bfc3868624ac2b57ec20d53af95da4ebaafdc755020e0d32af8c0fb028512fe08184be965f24f4597536186c24d82a4ac43b29294b7e14f92dea2a74c448a955238bae57c2a90d5232a41547e213951eaa3b10c4a8e54fd89aa53f2773c7211dcd4eae03093aaab070adcafd54cb89aa532aac0c03b2b0155e601e9582a36b0ef48da478587861e12a4ec6512af122f639188bc8ce31cd433853fd86ae52729d4c53727f91d2e328874a93471a3c9d44817902e268a9fdc69527f534061b38d00a94f03fca534ad98eaa2b624f3c73313cd584e9688154ac23334464887f719a503b60768230ac1f0fa417e559f87960baa25fc0ff097e1314acf560d92ae038a48ec3fb1239582e21b8bb2abbf12acaef545f811e517ab04c5f90cd24b0ab03c5cb0ab9581621d8bbaac07176423854398a6250e2b00c5a3095615c25b5c03b16d557fe59d8bbf2bfb0f5c17255fb807a09b40ff95f98c3608ca176c05305d957de0d2935cabeb04e422341d182260742af7c0c9005515262a4845ca88f017ca2355ed91921c62af4c45d173f0ff45cf55cf831a0272976c15925d95006088815928012f6e27b8bdaab8f1cd43ba55b38d1e0a42ad3c25b008a00cc037883725ae4fc2acbc4770991561e0f08082a81b0654a065569850e0f4447251d787f6018c8eb55578d9e1172a96c08f1749532e2b48120a8c31d0c06e9430a3a703548e9499388b2264c0ef858ea8831c7c32d943b86be1d729dbc3612a5922fe1e188bea7331c743af537d892e156a98ac107037137ce39a8df2a47f1a04990523d86c627ba884c0d5030543ee047808d22120dec87d523981f606ba8f9c7232aad4746398877490b7023c42d51c587b21f8a8dac7ed235f1e043a451538042003c9f793210469451e0af943aa25f226c1414a058caa28120dfc1bf2159445e0b38179228d1e163c28748a21b06548da50f78e864cda5b8c46724c522461b28741044a224245fc7850ad61d22197c737117d012e024804b065d27ae1b48320917f0da43bd44b386d21cdc9ab41bfa336023c04681bf222e0a9c1bd896b12ee2dc44f58966837f12cc45f81bf001e005c04790f705322dc40408967202200bc022809110864b5c15f92ef04c248fc36a923ca1ef0abc4b54b71811e087415c44b38966466a4f5c08f11de376c1e8897b05e625ba259c37b12ee23bc259897b1336023c1c889771bb60f44163896e93b71d0c0709180917f059c8cd41bf93b606fc04789ea837f22fc8a99063037e035406e845906f605ac4bb90d10966158245fc1bf01aa22fc4ed91ae93df1cf49ab49eba136118c91c49db837e035406e808d13b627bc83191c5036246244f591b302ea257a4f7c9db037e035406e8021001e005c00f89ef22a6443483c90f703c243444c185411f3127be4ed808d01f606ec0d781bf01aa0f5c06e81b113d627bc0ad895e93df023c046909b207e43440af82c713c927ae22c85c70ab9276e0df80d5011a4c545b889eb207e063c0ae89da93d72dc48e2931513de06fc06a808d276e056c9cc89db2262171c2e9912f226627ac8e84b71a38a4c5483c8167238a4c544f781bf01aa02344ed91310b8e174c8f991fd16e247463d28a0c96e3023c8e889eb837e03544f549ef837e035406e8459011e15744f7907923a247cc0b489ff16e227ae259837b13d527be22c855d011a27bc81f90d1031e057c4ed49ef88b21574046815b273227fc4ed912f038a16cc5b8913113de44cc404858ea62b418c8e29189037e03540b9895ea38b06fc06a80dd21ee471483191b302fe257a8e2c1bf01ba035487b910d21a205ac8a9c1bf01aa257a886c1bf01aa22fa87bc4590bc2157245fc16712bd216e1e88dda837f443445f9147037e474c98a885b21ee46cc0bd895ea21b22fc8a381bf23a64c540f0895f02f647148d950f788b217842af936503e522fe98a816723a6257a0dfd1d3262a0d9c0a180fb26fa06fc9cc915302c2257a0dfc85b262a474c1b38143068603ec9be808d21ee44340b081bf13b644c445f85d307e54ede047808d23a2445c9ccc15b031e276a9bed147231205b44af5131a6fa44340c89130a6fb066c0c791f4a62b418c047909b20a20d9c19086ff06f6058c1c389eb23a7060c0f391d30311216e1b3808f10b6426c83183210dfe0dec1c3897690b7) (ReplayFast.packedGroup 6 0x40c058579187921e62bc7c053067a0cec18589a305ca4c5abc6c05f082d5e2e0c08131092e039a97cc03b25f15746046830d061e0fecae857898d1252327a7c2c5058e0b347a74c6998ee31a41cb8cbeaf0f25dc4b9838b12f55bf612e82fa9f7b1a3cb7e4f7ba5d20b2444cc89905f53d3e186830b1ef62cdc7de4f499e9e0b241668f48af0b056c96357838c8a1b4a599cb3308d93df608b8bd89e9f3d3c1638f7ca9870c3418594c2af030f8c4be428f867a0cec186830b051e0a5434982eaaeff0c2c184977d98ca31c41cb8c8ea8df51bc8a5577b88c63cca6accd71072e3562bbccbed17d60e2c5f7577781ca0d9c07553cf8c324f3a1f9c34107e55dd680c842b203d5dce217842d24cd425684a908eaee30dec912576f899651f6387947caedb041c26555098bfa190a9c5c6192a110a8e151938aaed7117c857576988c242d2bb3c45f22dd462e019918aad4f0d9cb5344b78b8a12dc5705765896e1292bb1c46320e55d8680b975f88c63f3abaec4ab2a961f1c468c8d111f215ba982c03326095d6e2339256a60b097c982575988d25d5e23290aea88b1654a22575588d23f3aba9c73d0649547ea8f9016aea3118c85b574f88ce3e42ba6c4691e6d5d2e234924eae9320ac33153bb88d24a1a43bc87725d94e369dd938cae5b5cb49c645758f8e16842558574ae8f118c922574591f25802ba1d3531fd15d06a7a9244ae7f118c84348ff81621c4c3204877ac8e21dc47f573d88ce4a329f6c42527d95cee8438463241d5666acc938a8cc3108433054eb88c253aab9cc46921595cde53e820d152d5cd601c816f062602f2b99c0ff099d5cc615a82a7240d5cbeb97904f0072421ab97c037006a456a797c62d0d7505369a9814c9e5b3cbc796834ca12b1f1c84a572da6a64e2ab95cc6b01115ca60ae907eadd71104b014fbf9f7a3efc1a649c38e06270a8a4c07b2dd53dbe0b3817f22913db67b68f6f06995c9e24b9486ae4b03ec0d957239ada36543f68d96a6eb1c1c9ba572186da050ab8fc493015a0392b8ec73f093a1c4c312560580b258121f3c3e70b72074a8ddc16702fe46ea6c1cd231b0619546c249cb8a62272a4d7c497135d5c6e02c843708295c661a3833502855c5ea54824d06995c5602c843716d55c4e02c843b010e20b4297548ba9164e9a723c4f109da391ab76c5c72dd95c4639887bcae1f00ec07b80eb061e0d32b03c5310302581a77ec4ab0b421f1c77e570d88ae1582986c5c726195c2e21e8414ae131c2424e54c983365322a0ac03b010a5054044570786ea148c0a15705a7de1de43998234ab4b1114ad252cfa59e0a0ab62c30f2d895c0e184830d045d56be21b95ae937f26fc3bc87350ac15ae618496b8ae0303ec09f515f8f8a457c3f887f3197957d604095f501095bfe37f8324adfb0c2c1868296a36305fc0b391b0adf7189c34356f98e8250c29fdc92d058a4de220cc05908313c8e31a93fa9e433c8c790834cadef13c43b056f58bc2157a54ec04515395bce2f081810abd5bc6012801301d55bbea1e9378a2ff05e40bf917ead2b04c40c084972d2a5b3ab76c53129995bae58392d4ab8b1054ae28416add307dc07d81f28a3b1cd428e8622adcf0e8c61c56e590a6233ca63533d825a4cf2b71c55b1067125441956e182b60644b284105820a2cea9bec5d926f9450614b8b27228150962e39424ad4b014cb11803d27c60fecb1696372d495b7e2d19666a8571354a1556dd80a64b6ab6dc37b225d5b662e58b4aadaf014cb1193e0926310ec49856d5888a4b6ab69c3d1050e0b92b68c0ab03655b3e2ee84970ac55b360c0856283e304c42ee81810ac607c491e80e6ad9702ac26856ab8262125cb5556c984c24c12b63c3ff040200aa0eac5a907d20752b62c30901d15b0e0c18562ad83093c32356bf8e9253ec2de56bd826a125c29756bb8d2e0a42b5cc36306994b6e01e92daa4170aac14f920aad6f017c20b96b5a932093cafe56b3815a12725d4c5cb0a622ea2b58c37b293d4d86078936096f317a45bc56afa5aa4d7404056ad8eaa1d442c8463b882e24f431d81a503424d7496a80888cc318b433056ab83020392b54c2c305215a9ea3083210e7a158a23dc47b09455a9604683fb293224f40d28aed2952093cb51cad90835588e01e81372c455a861218272ad3f0f2c1f8569d8e9e14b2b4dc74f0a515a6638480b0ad2b27bc07351f187ca47c2b14c1912d2933fe0ae962919fe5972b4bc86f283559ce97488992ce53f860c88fe125d95a560ae81cea2f7045c088917aad2711dc8aa5691904a0fd2b27c1132c9d5a3e44188a8ad1b0f3c3f1568189225a02b45c4a9296d5a2625b8718ad0f1e541c356858c7e106ab14c37b2c515a0e0b18fe8ad0302b49d444bb89761142a32d465041d59fe1008602acfb0dec0a8567b87c659cab3cc2c92c8959de1f487c70ff912ee25d841a8df711d437d848aaceb1f5c3cc567385920a7417e49178ca218c62fb89170c6159c621c8416acc704ccb31566f86860d1c172566d86120c3411a44ad8a42146c2ad43e1843a56120cbc62d2c85043e184830d0e0a1c54310823481ef00ec09280ab01c902de1f0819703a602dc0ea40a784d609941a6404f814e013c08784ad01ed59ae2228bbaacd30b7498b56678956591ab32c0fb0699598e18b94daa297))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe438f94410ebe1d745f2864b0cb219345f88bfb0aee134c4068bc309ee139c5fb8bf508de102c223480d89a64f745fb84df17ea102ca53457789a62ff45f99547276e102c3398bc30e265532068cbfd12c2257c0688beb23e6513c269864b1a0215dc5f995471dce4edc2778bf717862fc49ee8be50caa2fec2fc840b2a9a190423e94aa8aef25844af880d17e2138c27c84f30cbe194c5fa8bc317ee2f945fd93312c1215dca55c6c108b9203639f864b09a625844af94ab17f619545f282172e3a1c4c2fd8ec109462034c048bc2901b134c4b0895f00fe549c228880d08de2fd426f8bf6ae3b08845f38beb265a1aacaaec3ab17fd52ae269955d0bf22fa4a55932d17ea1ab426f84e717ce2fdc5e1846f08a201fc1778be49a032ff40688beb289e192c6808be50caa2fec2fc971d0e7e1892b8ecbfd01a22faca278d0117ca19545fd865f17e2192c8f984d317e6551c773840b17ee11bc2234d0197fa03445f5944f0c9647cc2698d0117e63b9c9db84ef17ee2f0c5f893dd88de01fc2284d018c9634045f884f90ca62f0c5fd837127b93406269896112be3404ad5971d17861a84c04c4f730194f7612382729a0301fc13a40d18e8203449ee8d008943090401540d18e822ff41128be530121d743b1871d0e42134c5ff8bf30d560344c078bf109c613cc5fa8bf708ee154c250580f8cee4cb438984a2b0132ff44b0895f0c96197c32a8bf117f617e4c0494ab265a2fd435586a117fe1c743af84d301a2137c24f980d97ee151c22e580997fa25844af8bf30e421d7c269954708164024a138251283d34063a08be517fa34043258655301134063ae87630e3a1c845ff8bf30d5634045e184f92b562fc2c05c73d064103464b0895f01ba03445e1941f09f2139c5f8880d17e960265fd85f90c49601ea8b8deab00b1e3c3ee55a584da569297dc24305d5462604692faa263178c3da8562a21b24f404e805b099d44068989189221a44024dfc36f137d519601988a5114e222c51a946485271a3c14957d3806601aab4bc797274d599e2f2956aa7470b44be948f783221094b3393a311ee001cb4b51d586f64752c01c3fb08996006916837b23415ff68c8837b240d2c4658892669d975ff48f14e939d260e2c76557ff8afe50d2763c7130e1a14ea760c7130e02127275ccec71d721354760485d90ba4c5abfed1e50c0e471abfdd2672a3a407abfccad90056104408484ceafef470c1bd9242afeb197410692169c93066c1638e48afe7066c70e55e98f5e1a8c3db95e8afe3068c0d480a69c8317540d381ab014236c47209154afdf22bc29757ed879a0fc2968d3d725a22562a39d47308d95f1624a94389cef1a3cb124e4982a24d4c13f4e418e1e14dcbe8858e9b6336c42c64e3d834e58740d584cd165e36c62c885392fa136be1b289ee973719bc13c4b8784865f125bac66b29592bde1848365069928fe51f839307560ea46b24a3f947e35441d78e7c947f0e6c1cc8d5694630eac1cd8e769027204c3f14a2d945a2e6c5ba856d146128b65168b870ad228fa2ccc56515ee16626d6cdad1c7a36bc2b68e489b5b39046d685671b6139062b4856b1c815fae1c683a5073e39f2ba4d74911a54bae019825b25d55f0e12d8261242d5dd63f897c2926357444985773aee65dd20f8c49703e15e8e0ed88e8809f064c0275631849e58c2abac29b2ae921ee30b887aaf430dbcbd1472f8e5e5e82a11c53728455d6e231975a975306a45d456cf83025b3ab2fc0552cbd59c602f9670afb3041cbec54278206509aa31c03f28c5512622b9448afd31e3c22e41658bb20592bf3d373059a50fa039c85304c201caaa5c4272a955f9645182faafc7576497857e1884a57aa167c43b059d5f7e10e80e2a943027ca5093aeafbb179cab553cf80024fc296dc05925b501be019825b00dd185630a93ce90f7080431e9798833b21ec0ce4211855a0842bedc08d2cd21a4c16e801b003a11740509395166d580e21f9602aabb1b24aae57d98afe557a905c2b324155f5e184836515d9561e59d80532b0d5f561be94c4afa756b457acaf51e5d4e960cd93a4afa31b2cb84c3d90fbd543ea879086a5335c2494c80a6af9f0acc04a57cda15e121c82757cb87960f5c0fa57c98e262ebabe3c3d705d55f161eb95faaf871fa43f78ecaaf830cfc38b84caaf7f0dacb4f57bda152013481e57bb95224c6aadbd5b7012d07462d181d0953b065454e57b9884e011caa593a126395ede0319508925324a435c46cd8d9a093ca8453a3a7a64e8cb0057b587c602629efc7b527bd5ece2688528af634cfc0c0978b247a5b3abd7d369290d5eb61f492b2af5722ac17e57a990864b5c9b957a78e6a1deabd2c02f0121598602980a28bff092c2ff8644aaa702340ff9660a74b12ac9d294c4878303c427c83c12aa55e8e41186750eed5e861aa80b906095e7e335877514421c0419a8642af3b19d498857098dfa5c2294cc7170e0a127207ec0fb01fa02722ccd2992556166494f579b8fd2323a94cc59b0b4a4a6294dcaf7255e4a6c2d892a8af331a2c3014145868e0cd40a245038a06146420a539d8202033c9ce5797a5de45f6a3c846c82f74c5c1eb809c82e305c40bd907e82e305c486f816d22f905c60b8817520a9504e01e9413010d15e62bc845caf2b059cae5579388fe) (q (ReplayFast.packedGroup 6 0x365468b856b1b4d34ae6af8d391b2934866908d2a9ebb2fe45fe865b17c93d6e7ad865d27993d6e6cd865f1a4d3d665f28d190cbe19746cd4f55998e333c32c8c9e9e8b119404a4f2d8c9619146f14be397ee2f8c2b58c009c07364c6af8d971bd31d6c6bbc94d0f0934667018d768a83150460cc1eb2d2115060ab94610a820fd4b94905a981b11642ae49938636032406c83092bde5b1c22984551f3640aa2a0c5412d4d1ef60ab8d19303115060368fb31f5e16ac1a283cd07d637a409893ef28c21ef44c985911f3630342a08c19196e3c663c48b8e996f055c63e8cab3032333c0a584eb236530662a1839d18ea31ec27587f52555303663b858f0a722e3c60c47bd826246e46078baf0e061c3c3de8c0d18ee30661ce8cbe981b15042b58c7f073a334a2a0cc0d182a306427585410fde4aaa607d0d1196e30642b38c0e9bd3055ca3083670612158c39e89ef1bd208047b74de9a8c202840968de9176d32de2b4856b196d37a61b3815728c2158c4f7873d266a520c18484590f1614cc9b495ef0f7655fc3018065081e18d431e84710ddd16ae7d78fb300da51841b383ef2d7207ac0ef81e50dfa4d5c19081310b5607fc14b954729063cb22d5c36707de5ae437e8321025a04c403681df03ca07ac1f88fb328c23ddc37e93572d5a1d3c3aa8f451eb23d7478c8f55053a36b410e8de904c23d7c373881d1eae158c2d58f5a9e8b5ab40b38f3f1e5a1d542b187b51e8a0afc1588dac9eef5ab43a787551eed3ebea30836707960fbcb5c81eb03be079437e8321026260427bbcd111f5e3d747bb837b1ab960461e596b92d3e3eccaa38f2d2e5320742b15547ad5a1d3c3aa8d112a8e3ebab8ec1df079a06ca94dc3cb049a5ae2700c367019238022ccc599253527de50489f7037d34e61cd8d38ad9b1fbc6d356bb8fd2365ab42c0632d0935766ae8d6309d6357a4fbc9f709d627fab53c1572ba75a9c787506b82e641aa79ec1fd04653cb6796817f1f213cb61a483451e7a05ac796533588a61572983c167233935ee27784e3194535d66ba8d7b0fea35f2949ccf717cd463e5f38bed07362ffa69bcd371aba0e6c6c34399a31e31f41cc8c4aa31f0ebc1ce8c3a824315b409050ddaee6496a868ccc1195a15b4608506b82ce4612832d0652e5241a2832c16702e6463a829d1a102ce42ca824c7a50f4649ca820c46321b9364680f924d0846496a6bcc823115d347e098812d08a12fee2b189b30a6a157258acd1f0caa2fea50ecd8309d6364432a8d24941b28745508b1507322832690cd210ca6197c6944d219a4219546bc502b89061e6438c4fb38ea20f3cb5c4d9f80ee103c05080649a5735ec69586571b3d3dbe9b4855c9e1f375c432c865209205ac829486582c621926ebc1791edd34b63f48dfc9a3f375c68dcd1f1a5a0e6c68d4dd78b2246e46d683af0732375a701cd210cb635ea6f1cdff1bc538061908703016137fe6ff864f0cba19647014dff9bfe194c32b8e009bff37fc32f8f0e9b1b367c3288d2a9acf357c6b187ef1acd01b61b3806d30224d5a6c5c05d262d01b61e4836700da0fba68cc5450a863292461cf8f1f1610ac7cb406d86ce0f2499a81eb03be0794c0980d9019204c403688c31a32362c6c68d111f663cfcb5c4fb3a8c207acb6681e5079223bca4d8ddb0f1a43747d9981d30313ece5008d952bde1e9c1268deb21d1230e1e488ef2d5a230c8eb96b89b1b0d9c1e48d8d26ea526a6c6cd1900da51840f581df30265b340968131019203640f2836707924cd447791d72936376c3c68fb32d76090c12682332bde42447da8d8d0dca186cb1795211f9d3ed686890bf237643727d9c2b7050e605c6c6904121a242fc86e9065033612ac6074d8d82d6606c835406da8c207ac0ef98132d9a04c406480d903ca23bc6c68fb323ae230c8dc806c9187574c983949a80db23bcc0980d9019251840f581df03ca04c409696cd1b1a3ecc8eb837907be04341888fb508ce0ec4949902b2552230c2138047005e01b27dac36728c207ac0ef81e5302604c4b668d8d1f660f2499a88ef0532526c6ed96bb049a2584af74fb387925ae43aa874f2d5a3ecc7d7817f2a8d3636a3081eb03be604cb66813103ca0d9c1e493350aca34646c58d1102fe3634b5c937507060abc6d682b708d23ed26c6cd1102ce05fc18d80c901b20f2447791d723520934c118d8d1b5a0ebc65f8c170ad6334a8d4d5ef236646a48ddc4ab131136361e48ddb056e11a48dd4d8b90222b5268cd81307921d54b8e96b89a23344468c8d8b0ada365a68cc56b0ad23632688cd131a22159c68c582391ca1e346f587c0b043017404e56cdad9a1e34a4d45ab8b562fdc652881d0a8a6062c0fd81917ee607629f8bf2b0371e9cc0ccbff1956150465f581780ba028a4a4c253129218fcafa581588164552c09c3670642604637f949ab01b11a48585809855e0ac485a52c1a582105c268571d91de036406491d709a21c3ca4d533583fa07fc99a5609a83e5862af7c0d92bdd128612284a0ac0f04e4a2d4ed9880218b425584250c8e5ccc76c545d80b204e4a2e54ab8d960b92a27c69108b91066254862b08314f760c88c0a965f171c29881a72c3a497459794932849340624b960691ef168c47b4bf5832a5152406c21d1b5d15de03f83710d0609da068cbfd01a2) (ReplayFast.packedGroup 6 0xfa404c818f1ec1346e68b86d91a335dec70c8f3a9a2f537468b4c2d986230bc3268c2c9a2f535c7a14d158ca62e8a689d5251f192486be1833d06760cc419f8f2104ba3c6a34fc7a307ca248434f4d11997a3ec2687d2dd07ca5762686cc6d071631f265ec3e52efd16ce2d885b323b5160e2c18e0a996f32f465f87e9198131d615082b3212d301e87482a1213d2fee64f8ccb080632d25f1c44302912c564fa8c2494771fa461a4a1d87960fda502c7e91899280e3a0862693ef0f3c3f04541807a15024fad4e91b2123ae15688ea93c30f341e5966093271fd43f58e5291d70a8484247bd88b2114c01547478a6602c22a0c2651e79120e4d182e488b71a3c17242678a7e4ad2122d2a70483118c87642238d121aca0ccc45b0d6503662d6859721d901d622a86b280db587c2c7406586ce01941a083ef03d6077c0f2806d00ea03644488c6b043a088cb538e010332090435998088483116c22a84a0833327844f184a081b351842b18241048a02cc06c80c90262066413387bd090600ac0df8f99132e13ac4c1448388a63e6c2c691b900460fec7da81672351099e4fb84a11f3627e44ee8a0f1402282c4fe8f770a7e13ac07a88ea833312cc133832e80eb01941b3807480db0d9c032806d00eb0d0440e83f080db0d9c032834107e2208c0368199090631f40368c7b00ea01b42a08c208a8b1e042b583c72d7d15061b3806506820fbc0f5806d18ee01b41b3806506820fc41f781bb03be151460387e709d636944a089070b7a15ac1b3806506820fc4036881118fd120e03a839d06ce01941a083ef03d632fc1b3806506820fbc0ef8c1700ea01b41b3806506820fbc0f281eb28c2158c2418131196d120e1b3806506820fbc0f281eb2ba50666a308cab00ea01b4a30819886ff15ac1e391ae83330e7463a407586ce01941a083ef03ca51845f9836700ca0d041f781e503d60664868807507e2077c036881106fd0ede275875b1fe216f21bfcbf717fa1e6c7bb9461076d0666868807500ca01b41b3834107de077c1f881e503d651845ff880917ee3434241407586ce01941a083ef0c9601d439b832f02620c8203ac07506ce01941a083ef03ca3d7203ac64b06ce01941a083f10fce0fbc0f281df03d606ec1a4806d28c21d04b0c821b28ae08b419080c9025a04c419789f723ae204440e837f13260944690844f08d6346c6c18d3b1a5628746d28ff10b8101960cc864b1af206647b78e010a820194325836704e64ca403c807500fe089410a85ab0bf219645058a09005517e6501898f005516ae4f989f5005501960cc8f6f0a8201947ae4293852636346cd42938526349c3268d288527195432d8d9880cb3dbc14994611832158c0cc864b1c0215042d583cd068a3ebc7d9806d06ce515c3a385f9140a28ec03b80a100ca103458a8d3a94770d9c3a083212c3208b410d9461061258244c996c708a61154287902a940b282450289de8bf31d0418490090bf24ecc1fd840f08161b04b04845920551d1e1b387410642306414981990c963dbc2a08d2112364ecc36b83f5025a04c43a38d7517fa197c5f2429394764d940cc8f6f1c0215042d583cd068a3ebca30881d07ea0a4c4d986ab0f1615743e14293a8c204c44fb864b06ce04b413b8f5b1a32600c22880d906ce27bc39e946106122fec78c419986ce066439e936517c60a4c7b7854128c234365f9872117f92f8e40c8d628527066451d82931ede15042d583cd1f6601b4a308bf7076f2f8c5f683b717e52fee2ae84710a6a4da45fd87bb2d8e08046cf9798947707ac40fc81f07e90a4e2a08f6f17f90666a30806d1f6616ac1e685411ede0d9c1499457183243440cc8d611a2a36746c08d9b1b1e15ac7bb8de88333434460c8f6f0a8216ac1e68fb300da518451d81991ace3434160cd392d76364a0ccd4610a823dbc8688a3b0582066251dc71f0e563612160d46100da3ecc2d583cd0a823dbc60c90d10582120e5f68be317e62ff41dbcde918010b062698d7f0e562f8c7014199a1a251840368fb31f5e16ac1db83cd0a823dbc1b3829328ae30641608e010e8e28ec241812d26ae0b0c1fa871b0dc21b94139819921aa118c94e41998ac635746868d131a22343c6c48d850332348a689cd131b2634940cc8d969a2314fc90085b7254534366d38d0d1b0d28ee7b794611832158c2a085ab06ce050c1f58d5f1475343668b8d951bd2368a51dd2ff21b51d1e7b794610ac615042d58367028e0fac3a3981f2555120ea30834504323dbc4fb8993025a016424183f48e8f3dbca3085410b560d9c0a383eb1abd120e18d82191ede51841e6834506120dfc3a3859124f21b8415f82972282115c2414747879a5534b99847d0b1d0dfe2b297331a210b066a18d0d1a82353c6a68d491a8e1cac2b587eb235e37a44a88d4b11da532c6a2851110464fba0ccc783060e1d1c11d835f287624dc1608831147646bca4b819905920dfa149c06d1f5e15047b794611a6e46cc158829d055e30642b18d2b052614fc5ff4de989d61fbc6f44293a1c20a4c84e51b38a823dbc5f3510997fe30043f48bfca1a30d9c39b83211046358e1fa81310ef134ee6b18da3073634ea7bbc7210e4e368a7b7c1e522113d7e1af823b04c536961af8ee69abf2fcc26993ef2a8534e63fa87eb1b490aee14b82ba9a2f))) (q (ReplayFast.packedGroup 6 0xccc13b4d0b9a160e0469945858b0a5db26c6c66f258531ae11f86b70e99035606a8c6a9b1303fc96041c389da070a6c3c4db11e136161f282a905f9360e02c843d010d36061568d7f84b656ea6bcc19b2c2625626bac959033602a4a254d638212597a6b0c46323b5357e43781509abb14dc22e4d4f82f60b92068d2e1127203426a6c2612b751afe16687c70d7d352e0bd81b29a93018c31f84169a8b18b469dc2c92b31349645092e891332264aba4d1b808a538442792ee9a2f0e446394d13885611b2688c03f2aa5070e29f81c30fd6151243cc1df2be1048639084d9024221e43af4cbd86de1dda60ec3cf1c150f5e1eb939297070f5cb3249eb86d21cdc07684b293d31464ae349538a2a571a194c72f26a20ca208fc0f3023d23c62b683c7024246bc4788952901320241f8499386ea2e0a49ac73713d5248638f84f90ec1042608495029137546c032411d81e6136c08e47178a224cea38ac5a1084e5d72388c1e30139043e08782af1e651c162e581a71695116e02f954f0cda106a186c7eb1bf5043e087830d1a363e72087cd1b1a32345c371870b021e5654bc6846f1a8a5262186c3310676346468b86e5061a0fdc37187050eee346c385810f067a0c2c22d800d262e0b944d194c304e61ab43578cbd1bc6349401d87050e2e0cfc237844100f6455425187cf1a21116e198833b1a32345c372830d07ee1b8c38287770e22346c3ef810f011a0cf422d8bbf00a60b9458394c30d5e307222dc3310676346468b86e5061a0fdc37187050eee1c4468d87df0e160cf413b89351242116c2378993185a0cc438287771ed63eec1f48dd888b7346468b86e306620cf413b833b0dca0c341fb87050eee0c2c184845b0d5a1aac70b445b8e2a0cf44f4430d9a32345c0878d1b061a0cc419e86e3113609dca9d8bb30e0a1b943bb87110e2e14ec22d89350e2a1c1419e862513d33cb47ca445b811a0cf419d800d002a4c5c22d845c913711c419e833116765e3c0f095e2861b043c68c8d170dc60cc438286e50eee023468d833d06760c3438b8309061e11bc69d889b1a922cec5df80532f1e0b9413994c322b21abc1f884a31a262c1c3de80810ab6076478789e9141e0e8c4f84d138e0a1c5c251833f00f6344a6a4c89b1a32345c371844c93270cc419e8d191a2e1b8c13b846f083a1c14372877706761c4468d87df0d5a1aaca618dbb1b7e264c6a4489b9a3634640878d1708de107437183310e0a1b943bb870b0e2a0cf44e782771a8a3ef498b800d1a9224d44908625185a0cec3888d1b1a32345c37287df0dc63de444d9216926b24d4b364d499efe3eec7d58b1f1e513516198833d1a32345c37182770e0a1b943bb833b0e22346c3ef830b05ca268ca6189210d5e0fc47d08dd91bf61fb43fb87f91e1534ee23786e5034e51fcb0e8db11c822cbc71e800d0a1e5b14695c18903dd34a601796c89a47110c2384d218f8e16a46da4c1d9f420f9459a8b390fd22cf249ac6ad2e05043e19e833b1a360bac68c87110e0a0cc419f8935021e192c7a58d2129ba30747df86e50fbe1ddc69d8fc2983b537468d8d191a5224d40878c1d2b2a3d2c690833d06760bac7c0864b0e0a0cc43168dc31c26097469186e50d5a1ddc738865b1ce9348e3258d231ee5307649a810f0c9634a419e833b1a360bac68c87110e0a0cc46958c1d1e9a3c5c3728fbd04c21f7c3bb8f511e9237246a28dc508de1fbc6e04c1d9a5624d40878d29067a0cec68d82eb06620cfc6a48261008a349c7df8fbd1e9230726a4cd2b126a043c325833d0676346c1758d190e221c141988f271e4a0b3437287df0eee3ca469dcd4508de318662c8c5d0fde3182695c935021e346c6a48f1504c201146938d2a9a430b347ce49359e96346468d833d0e2a192438586e30dce19b4694833b06620cfc49a8059082a53747e08d211eda581ca9d97c0926b3c7468d8d190e161b9c37189351f39043e68c810f0dce1b947dc84691e8124d61668934821f3d2c19d8d1b067a0bac198833f021e3d241668fbd1a563efa087c10f1e3a34647ca86e3126b24d417e94dd07ca3f0249ac045126a228a087cd291a32043c7ca84431a7602226a4c4691e5534ee22184710dc61b9c22187150e0a5bec38283311707148c3bc4897aaea227c42b92f0821f34640338d291a3600f469d97030d5a043c103833d06760bac388870506620c2c18486e70cea0fc43dd88971706396472e83971cc52e0e18583091706396c1c58e5e97070c2c18483a30722395a44bc89705e62e0a44bc33b0e221f7c1858309112e3a2c76883971d4d225e6a48c8f06160c2444b8e87072e3a8a44bc71d1ebe1fa444b89432875352618583091b9a37541cb8ddc9a8f53747a14d459a8a351c7088e690d5a19347324d478c9e194c70a86ad1ce535167338e131cea1ab432c8e709a53346c68c82551a520cc419e82771a8a56546a34d299a363e7468d8d450d0634a420b804304aa349c7a54d2984aa34a26a3cf9d1a533d2c6948f809a8b19bc3854d438d5e1fa459c4d3b807a59b269bc309061e4be2695c4691e8d34a60268d27859a56da5c1c30b06122e0c185830907220e8c6e5489b9a360cf419d827b059255d41728db71b92226c35788a31b8e1fb417c4d25924230b265ec33106760fc465e8fba9a4700f40874d219e9e) (q (ReplayFast.packedGroup 6 0x2e9c5d18b4d115e27a411a8aeb16d20d4c39483bb088e112c269850d0a4a019c5bd811d13990eee3288b690cae2d345d3845308de2e342ad825d0775296e3258029002a0074533864f0c9a295c53689e9115e08d45268a5b2bb6600a52dca5b14e2114c00a80270a3e14942ad8a631cce26a429f80b922dd4216544864b00ea42148518a670c9a29b445789d7149a0dbc1cf8a52a147192c32886551746275c1b782f51659421654b865114892a2632586ad15123efc7c0411d817204726cad223053e42a2544ca89044a1aac356896d133a0eac4ba4a899512279c35586ad0c56217422a90850da65efc6ca909d855e0aa48435085916640ae4ce89990fee25f27f8cb5516b21fa45ae4a8993ce1aac356862b0c9621743778fb91511397e72f8ab29f730abc7f84a899f722a8c54f8a890fea11bc5494fb59f6a29c27c0cf8112d13fc61fd90a91f8718b485b4fc1889614840404fbf87fe00a400a94b30e6618927dec64d16a909f613e86b724613eee941922d05a2448a7d8cfb117613ee654f865315353ed652987f714d93ec65d687f716613ebe58e8b550fee2d62309c613210d16ce2d992570b76477a7d5d521202a406420f90169f43119c8ef4f8d89a60ff41fd899909ee137c4ae954d13113e0632a89989eff007498b4105802a00740824f7988a6163c2c9850b1f352a660178a989eef0b34bf14f7388c643127b7c73d04693db623190829ed73dac542839315ad3dae1c6838b14f93d867b08a8107562c5a7b0c393072e2a8a7aec0d512e9217642e91e910ba3d727afc753068a0d243a882e30da53d761fa97809eb7002c1074f51aafe08ca42ec85d21713d1e1fd8f4393ea58ba42ec85d1cd13c2e0878471087e0ff400e83fb262e0274a3f81a105aa375456397b290bb0fec929885d250a0ffc85c8f0b0c824a2c7a0c62d13293c2e36c8f4290bb21747a08f4695bf11a485c485d9e823c2c42e8029002a0fec929902524da109c7a88b411e9e11349f783bf0cf62b7c52d82351eb62da27a8c3fb24a649b442e9025084e3d047858015004e3d442268f5d1ebe13b42788115172a45e49f780e89ebf49b40148015139213ac4e993ef077e19ec4d8823513523d6c4e64f5d90ba0fec7a0926d24a640942138f51089a0ff4aa68f5d09aa136433f8b949ebb49b4014801516ee13ac5c093ef077e19ec571823514be2dec7adc20d24393d465a484d509da2d147cd89bc9e83179c2ea83fd07f61324929926d237649fa785d0b91e16217481283fb24a63d042f382af2f4a211c51a930f250a3d1e21f84709e1749b4242885d07f642e47858f4702ae06049299025234e45e4023802f084e02a408a80bf10c220f498e4f479e16134c85c845508a60ffc0118f472dea126c7d08fa3263e3d0a7a7cb6516de3d361fe83fb09ee137c4e0954d16c13d2e39c862090bb42e478684530bc221742ad810f08a6008c7d195e91e8711a4944485d976610747a181810bc2579422983fd003a0fec42e81d92a9a02742c6925324da45e48d391291e9249fa42ed5e51e8606041fe84a30dfe17840ab8015003a3b6c040885d03ea06348bc91a7055e34227a4d3d710e2531a42ec45508a600a401183fb2f7e217414b912924a64b1c9194f4788a60ff424f84a30e765bd27a1c9611e83059c8d34f3b811a14e4a274229843208a401541c181e60d8427381c10ebd14ae19b852a9e570164b854d599ab235961c583a31ac93ca62e5933c9e4f156c070855e9e4b039cb5980e29b2704c424b81811b253c86857845f21553c6e30d90b29e33119c9374f1788ce49d278ac46720353c3623392769e1749dc23390b89da35d3c79b4ea788ce413a751d75b2155206640c8cbc9d1714dcabf4e878a7255fa73ad01708624952739c833275139c66f191269cd3118c9304e67896603a26eac3711ba9200e3c3873110061eea196c56710624d148d7832d29f939962ac918c922b0dac48a4e63903a0d8cb4f4e3b8f1a1f0266eccdd09da13dc71d4e5f959e1fdc5654867ac9a0094b314721900a4d0223ac361038211d2246c3cd0796028223ac7212ded047623a811d10ce123272ec71d0fea1d7a72dc3c907e1155e2ab881b22c139661b583f09caf07945be4e55850e0e02729c7332f413946298855e9c7b0114adc4e2fafd25242716c01f001e038a473c8e70145297652e817920e6056482e4d1d847a08fc68e461d8c3a1ec2091c12300c938ae2378677088d21a643488e89c33517caf645278a5e149c3b496889c2b03ecb8e4e1387ca0a74b3946f38556184e14d90968c1f183c37986129c230b1c9164e03977e090caff4de3858e0b3491848eb91d6482c851829b212534c61cb8d3091d7482c4754d9788d202526cacd971b29253e293894f0a5937763aa969c9bb3125c9864dd584862e0a6e4c25d1b4d371e16493789b8b14d43c485608c7b10ec31e95929b871f944134dc1834257da57acaf527d936fe2f08d229b6b191c9918251262d369e15582c71051367e3aa8753082536763ac85a12b21366e7858f0d0fee3b326ccca352b79365e6cb8e2d0fd238aa6cbc7f10fda39426cace551c5e1fdc7294d93ad8a4da4b8f93c50ac12cde1e483cb166d1ec61b1836b04691eae3d587b1173d080e10182d52b6534ee14d8d3a9b23096c0198d1a967f1e2459f4d8f8682) (ReplayFast.packedGroup 6 0x2cd43f487f5167a160459448b79ce2378c16491128cab195442e835504fa0ae484e868109062a1454f8daf0fe22a9c1c48f6b1501195613e83551292186c42e8655061611541ff8029002a008c472878d068a4f045c788b692930d5413e885d0caa1abc4be896d071a25e232ac681205509f61aa8455005225a41b5827d09060fc4b4f83c9052e0ae410e899d12f20e5c4ba44838cf201d213ec96906d60d541f8801d07960f3c1e683c901461154014829707fe0fec36a86af106a09f454d8aa714f21adc738427d88aa00a414b897112f2265413e89a086ab217424183550d5e1aac4a483e515090d56241865500ea0d544f38fbe86ab21741aa899d1f6a0d945258ad707562a12525c7f713311956241885d0caa0d542418a4b06e6217452d8a89166a1fd45944a898fee1fe45ca4a5b90ba120c1aa86ad14960dcc1b2835307fe0ff41f287a5166a2b5c93887e9075a0e5c59e89f115fa15543a2935e949721741f28a5289070d541b5896886ab0d541a9885d09060f9435786ab129229145428a9b0dea5efc459928314f21adc553494986a63e547cb83ff08aa008c9e08029002a0aa414e9217245a08dc4d185b38f1a2e3a241c35512d2120c37a8969090616cc365835307f6493442e89131efe448c0268e112b6e397c14c89e700e9244e22a802925960a5a2d9c35312d2120c1aa8f951f2e2174ad896a1048609dc2d996d723c60fa44be45b3858a0fec9269123009a025c42b88ab07ca0bfa241c35310ba1bbc9418483122625241f285b292271bbc1a992830906244c42e96a104ea57945df923f22460b344ebcacf15a21fa4565494986a65efc1f893271bd60f341e48b3b1f766004557491386a621748f183e907ea16ce42e8b3d16721fa43f587c7166a2ca493c85cd1441120e1a9928310ba120c2d991e3122a0fa455982c9059a48b48918deb177e09d22d9c48306a64a0c377885d116616cc32ac3e51671193e963922c89075f441ec96a104861e4c24145b3803a193c16685b28c9f21745598e5f0ff228842f38ac28b674c5c89143558c56217448983e50ca90d4e1ff83fb0c960d4c1aa85b30d5e275c32789490cb619645a88a7314ad275e1ff83fb175a2a7c3208a730d9229b41778aca929316cc35586af021e0d4c325845507fe00a400a802307f6193c32d89490ea21e1c9e08b8f046e275c50ec6c70c81275e84e8a9a92931aac357885d0cce1fc43f78655122629ac5c8894908de56c4377494986d600a400a8e63046e5a82489c3ff07f61914397c3352649199e1ff83fb176a29cc53a465587fe0fec5988a7314a5193e355885d07fe0fec5d086410c8a1b1c19a834117560fc43f88b2c8b670d541a9864b10ba0ffc1fd85b304aa193c32086450d921b1c36c86670e5e3fc422586550cb62e9c3f48baa8cab0d0419a885d0052005400e8bb9177a1fb432a8b348e5f197432f8ba28ccf0fec32583ff06a60d542d9864f0c821b24356866715960bbc54f466787f6192c1ff835306aa16cc32786410d9219141a083350db21b1c3a98255021e217400a865f1fe2111c22586670e5e14849bf472faeea366c5e087f91679199e1fd844b06820cd40148015003a19564a483f68c9f0954325885d002a00741fd8bad1762196c32f87f517422d445c8846f1f8238aa2d9c35506a6192c42e899507fe0fec32083ff07f629cc3638a6d14e21fa453a43558c9621741ff83fb06aa1904539864516ea1b1c33383350682275c51085b307e22ce45298b2d167a19743f58b1d0a3e2ca22d9c85d077616cc1798ace8b6721743fc87ed173a2eac28f865d19410eee53887ed14e90d564ca83538c9621740148015021e2a241a98355077601d411b8a2b0e7a16cc32786550c9a1fc45d587510f0e2e7a32aca8906a6192c1dd807514562662327cb350c9a2cb22d9ca8907760d4c32580751456195431586f51f710eee1a98a890c56192c42e86af0b661d5c3268a1d07762e9c23787f70dde1bd459645b3933216cc1a98355043a1abc544864f174e0e8c575464f86a616cc1aa821d0d5e2a2442e8029002a0074013864f0e5e292c4ce87f91f311cbe5a4861187462b6a2d9c62b06a60d5432585b30dde1bd410e820715122cd4596864f0bee184237ad7bf116656c2308c69b08aa20b491f871b0e6a184448986f50e5e1efcbdf86d28e5f2b5c58e8b210e5e14944dc45b38d5e0d4c544864b10ba0f9452d83bb247e16cc1fa95e5264d2d265d3864f16b1296e52d8bb9167248fc220932694b711bc42e8b4914b62e525a4d23f08824c9c4be4a5b966a1fac4598bbc943b19345c687f5174d195654f864d152d0d565448355132219344cc43f3922a0dac50e86d287770eec68a8b4c8777193c7de43558c960d4c13a8a8910ba48fc1b9827306aa1b64af2844107e60eec1f485b3965a193c58e43bb87f6476431691e686ab192c1b9827306820d1cb50923f105a1cd437f89a7115e09d4315885d002a009c37795b10fc250e41dd865514b62bac2d98e6706aa27322d9c139026a5c1c2d98b8c94b7193c56d8a5b137a04e409a97070b662d2252dc015004e043473383548cab2d043278b688777192c4168735287222bc13a8015004e01fc733895d12ea26141aac0b92ece45aa08ec35502390d4e544864b005200541fd90850d5e296c32886550cae)))) (q (q (ReplayFast.packedGroup 6 0x161203bc077229112de38784b68d3f05647f046878d0e278c1ce8a808d0f0ebc1cd89ec8d0b08840a44655879229ba30ec73f0d650d4e1fe83528b030fec23794b88aaf027417345178a2e05e40b1905c8a2f45140b3904e86a7145c40343298ea21e1c0878b9e85770ffc39986750c41008e2c0802284fb0f6436592fa8047008c4be41bd8d0a08d20a5c029002a1ce47b740d3829606f48c2402387ea0aec011827d06de115401483f12d3e034c15f42bb80460d4c13e868100520054a59866b06de115467b87bf2d3e3dfc1488a792b6222da13ec2bb004621741948f7f04fa0f2cbdf969f06c6586c67b8a9f15261fbc2ab86cb154d155e3f787f5154e1c8455143298576008c00a872f06520f2cbdf969f05c60d8c5c5848399ee25b2194c2bb0046115401482910ca90aee1a980230e5e0aec3e1832909061b742ab959f08aa00a400a82bf05860a5c1e48ad30c3a0fc22abc0151efe11c4bdf8e630cee33ba241c0230dda0d4c15d87c3065221740148015003a009c15f82c3166e26647cc83f10fde1ec44d0878713650ca60dd801507fa007401383fb0aae30640f185e10bba154c2e595a90892039426482c326ca081c4cc895d12ea25944c089851af603c6078832885771cbc1a9802308aa00a434f86dd057607a413e82bf2b3e0a5c1e48a6f0d0d0aee36e872f10ba11540148015003a120c1e787df2d1a0fc4238879328fe19dc17587b105751a7e01194f28d0f114cb7a885d002a009c2ea81eb0fc6038c7878a0f14161fa4509465580ea25b22bec3ff07f628721a9c02306a6025442e80150afa0b14b4f8363056225b434f860519dd15f61ff83fb0e5e191401186e906a6115436987bf0afa19267c089948afb008c1a98015003a115437483ff07f61cbc32286d3079e0fc41b68081012a2174014901f0f4625a44ce97c30f0e26cc3d8449d9e1e25821a9c3ff07f629cc37a86e881a70f2414b407598ea5682011c07500461274069825507ea1b6400a801d07f657d47a14075804601d41a992830afa448c16689708afb007498b8075893a0f2c03a872f05c901d6011849d01a609541a98015003a01d44d1969f2f860db4040901e80eb1154014828729160a1c2be849d10ba01d472983f504fa4b2c241457d893a0f2c39782ea8907120c2be8b9d0fd22e622bec7ef0fea2f02241cbb9177a1fac5ca427d803a1c42011c0230afa1b5424e885d08aa00a413e836307e25a7c1e783c91efe0a5c45b89d684fb127439780230daa043c22a80290c921ab433b84830caa0bac13e8291116e2ada32ac45508a60ff41a283cf07921e64527427d8906192433b86ad01a6095413e849d0e5e1b8c36a84550052005400e83f105d60db41488087116e19541548a788907192430c86770d5a034c12a827d093a1cbc1fa80230afa1b8c36a810f10ba11541ff802907fa3dfc1e5969f05ca0cdc19c829509064d7c7f8865505522a8c54f87e9154d19561fd920d241e108c802464981a6095413e86d507fe0fec24e872f0c92008c2be86e310ba1a1c20e86550ed23dfc472c3cb05c91da61fd82e7116e2b145558acf159608343fa920d241e486c888804d2f2d195636a83ff07f6127439786490afa034c12a868708aa09f41fa86e3021e0d4c34d8029002a007432a829707920fc419b83392d5e0fec22484d3133225d44c893fd041a24fc488860e8cab127439780d307ea1b8c08783cb2d3e0cdc19c973b04b65d84241c015003a5aba011c6e3021e1274069825508a6008c35786ab0caa48f42418f71241e57a422f92128afb1b54087849d01a6095422a802906de394c2be86af122619544f5969f052a120c7bf9207116e0a7453c457d893a0dbc0698255002a00a4087874f11ca2e7c3b497050e6e394c36a845507e25a7c1e48f7f052e22dc5628aab0afa2aba472c49d06de115422987bf2f220fc23b0c34507e1195601480152bf1182e1ff83fb0d924b122bec20d2ff912d6bb89198893b16044be4483ae6e08241058aea8777358483943558e761272193c4d916ed09f601480150c3608d2069c85d07ca0eec069827d06aa0d4c42e8a530d02524c59a869b07fe0ff41fd8b3d0fde1aac341883516522cb458e8b310e3e17dc305890d121e4e0c49c8327090626e4aa68b250806138c923448386c22482193c71f09a61d8419383610c6626e4201850b16490eee069827d06aa0d4c34d885d07fe0fec1dd84830d021b5433c8683106a3ebc7d88581166a25245968b3911ca471439285f70fea289c2b2860b165224342be9345164a100c07a84e3096916061f2885c8777034c13e835506a61a6c42e83ff07f6294c5388fb507761fe43688a6314d61b5433f97d10cea16048e28a570dfe299c50b85650afa264c39285f714be26a4305840301ea139448693450969034e13e835510ba007432a8a531492292c0698a7107761fe453186d50b02296a069c85d06aa09f432a8a531496034c01486af0d5629144f5839f1499034e5248a53003a3ed453687fb0fe2298c53a80d30daa296e05188b6949711540148291052e1abc42e92cb0775244e3a7845507fe008c3c693c12e2119561aa86810caa11540148297052209f442e89132596252659a8d431679244e32a845500520a4442e891312922ef43f686af177125263fb87f10d5e2f02472c85d1672) (q (ReplayFast.packedGroup 6 0x129429e85c3057e2ca41d28a928233008c36f81f529121bfc9da8751021e090c13e89a915da5f5c1a78577023226e44d8838b136915de394871d15e504660dd85bd01e619e408d80b307fa11c41fd811f00ce113478584a50a7a11ac01187e7023215dc2e18b288b7b139c2708b948aef03cc0dd847108d6008c3f383fd07f619e408f811b00ce02cc2268f0b094a14f408c85c303830e8c573411980461f9c482893b0ebe1872077c10508e2008c0e2810f08aa114c1ff83fd07f61d3c1b98df31016156c08c87990e321d9439b80ef0686548c8aa8741130a00a400a801d004e17a44d085bd1f3103be238980303ea11ac08781c100ce07d40dd80230fce099405395fb01de15da3a0cb250c670e8c57145e989b613544e445bd8ace14fc95445778052005400e802712fa26844ae8f99130a26241ac84ed0ace242a0e0c45307fa00741fd82732d420d1c98b91550b1606e208cc1f507a60e141b9847108a61bfc3bd84410a1a09dc2c583470b01041601187e7038a0fec0148015003a009c08287c50aee18cc22384d3023206ec2f488271be614347cc89851312159c0e04581803a4dd40dc83e184864c5a0e0c53f065a24042de4119838a18cc08c83fb088e15dc08287c50046114c0148015003a009c0e088271f320bb46f9850d0ab626144c4858b0a7e159c8ff41c1820a15dc4be83bd038a18cc08c895d07f6112c033844700461f9c22a88210a0e16044cc8989130a1c749db81c1126e02cc05c883112ea525c1f088910d6a1acc3754633820a07141ff83fb106a043c319466785ce0f444d146338f8a115400a801d07f626544c08f47010618cc3338dd50da625c435b928324a2108492f4667932a1f141fe801d07f625947bc8d891312100c52c463387f61d543a789891332100c3298fa88aef04143c087c500461f9c0e283ff07f620d408784530052005400e802706d6208c41285771e8e020c4ca898113323e6438e86531f1a1d6c49b883106fe0f0c4b28971170e37544c4858b0ace3eda2bbc023104a208c1b581050f021f9c0e283ff07f620d40878029002a0074013844b088e046403384d3132a26647cc895d06c2397449b894110624d8c1bf83c312ca25c41e68b871312047c0dd83ee89071c7401187e707fe120c4a8893b0eb647cc32689b1139a08943a0862489071e0401187e706fe26941e189ad142e2e1c35a89c50ace1f221e1c6b72949041601184832f02041208cc3fb02310bb60148015003a009c435411980fe112a082c1051342008c0e283fb1016203c176844b00fe111c03384d30052005400e8027133225f47cc895d06b639741d283a3128225b44ba9363043a0d9418e80b302310bb613e8015003a0bb4041897d12e20bc41d383a312da25844ba821d01a90bb60e28f46820b07140878015003a4c5c04e83c3020a0bb43a88dd501063d1a176c01d013a4c5c12a801507f6199c5ae89f525ca020c1358dd5170e230c5c482ed08063d92082c9a10376007498b810f0ea204147a343c3838a18cc00e9317048602740118029002a009c1fd85770896111c03384d31342202c40786cb1352173c29486eb0786268c139834f0cf21d34435c97d1f3207344ae474d8e9a2c941c88b048e9b047c36dc9b9072226d233cc0230fce21ac4a193990c3b2cd41c88b12878711541ff83fd26be5b4c30e41c5838a0f0c319c023090720444d043c3838a267401186db0fce0f0c1e486790c960ffc1fd88350f02120c97d8995132225c463586b7169e5292241c1c507860f241b5810f003a4c5c12183ef275e1c1ca4d43c38d0607141b586790d02192c1ff83fb106a043c01187e7104a20444d083c317622d645dc8ba7162e2e6427994af126e4e0c4188c6b0f0a22fc5678567147a2e1c5c243c38c961a0c3408679038a0dac0118825102226843f3878107fe0fec41a810f0052005400e8027132a26044cc899112f23e6427983c3295e24dc9c1883118d61d241bf89710ace25945c38988838b008c3708a0f0906008c36d801d12fa071498b82432da628744ce41c592fa283c01186db0dc21f9c33c86810d06192c1ff83fb106a00a400a801d004e26744ca8981133226444f6835b0eba24dc9c18a1f12e208fc635874d0c6626841668403101e26247cc85cf12ca071488583a303e63d740fa4a1f84860bac1e88a1d872225e250bc2432f8d173e01183fd07f6041c8aa84d10b9e595a507ca0f043a25f44ce83a312e9283e10386790d02192c1ff83fb106a1a7601187e7133a26544cc899112fa25b438e835b0d3a17dc3ae95490c190cae292807f300508f601187e707fe0fec195823b047a1b444b8899513424b1435a949684170fec2248fab130108261038209041625d4b0c89908da30ffc1fd823b047a25c436889948917134c28d850f130a262429f94cb09162594059970093db0ffc38d87250e3a189c5d149eb802a00749a749e394460e5c50f49d7868e0cd40a349cb8f4e42ba25bc533096d26ce22b8ae09027204c57849a987b252aa4c9c4d31e9d25262758f4c92430e846b2432d8fd60cb2489c29d2d61243e1fe8d5c90130f3c404487985aa362a40cc429163d204eac384708f270e94518437f8fd60dfa38bc3750e2d1da61b6887881f303e47004577848615da388c5c513951bd61e788128ddb1cc440c458588fa) (ReplayFast.packedGroup 6 0x2084405882305763e644d0897d13220bd44b6831512a224641f5874a862b0dfc1e191b4836f03bc4b483b7133a0f144b883ab12fa0bd44b687e713321c741af875d126e20c400e81b7131a203c4d08781077a0c541f5c6b5072225e472a82870aad06de0778969076e26741e28971075625f417a896d0b2a209c1c881b712f10eae3f38999133a1c74077896906be1d7449b88310052005400e8027102220944d08f9906fe25941a9878512f239544b683af07562584bd1836312e90f163f38029002a007401382f312fa2044412882313423e644cc83c51f1a0d7c38e875f126e20c41bf91af07870d4c4b243b786b20ffc1fd864b06ae3d1c4ca83618dbe19021acc0230dc21b947a3435781de25a43288f81057626421a9c5650ace0f0c4c441c38456070a195c0ef12d10b4e0f592e281e71c8c079429187920e0a13ec96912ea08344c841c58ad625920e1c3ff140506de1438388820b0b34164911481df26740e283ff07f620d41fe8023020a03bc23788210bca174c26481b7133226544c0865324cd06de0118821036e070c4cc8023104a09f458e8b4509b22d041a9861084fb138c2778b2516c20d4c31941c3802a00741fd808313a2274c4de86532ff506de0db8b5509ca2e020dbc4e709f22d1207ac337068e09da077c023020a11c407a80ef09a6070c0db880b1f1a26320e1c1c11be6070c4e285e91381070e0e185e909c22d920e1cb7709da2d820e0c1c10b7a2ddc27b8b80838327244e984df138906de22983fd07f6132408cd155020e163a077c0f50046041437281c5036e046401180f503820bb4408836b01de04142388453003a11041f783cd02f6163c8808964838303bc0828471038211048ee41c1836e03d408280230dca071408cc0230fce0ffc1fd8835132a25f44ae836b1046204413b81191332268412183610ebe1e041488970836f03d4077810508e2008c36f81c507fe0fec41a84530052005400e802707be0bb413e84411b1e07046f9880b0a1a2b1c2c5834704864c5c0db89a112ba3e644c281c312c909f61fd91f723f63d048f541c187be07141ff83fb106a09d410383a3132a25d44cc8225043a2644326869c81eb03bc082847100461b940e283fb06e20cac03f811904ea1134994820709a60d1c09f80b301ea146c01187e70052005400e80271f3226140e0899906b63b9a0e0c93712724d14169848a81eb008c3f3899901e625d4032897c81e70d5c7f991f281df041423880230dbe1b9423581c507f6114c0778371065601fc08c8d8f089a134c256850f0a3604c40798827037603d40ec81c11e1e27c20e0c3a712c103d6229858d276a1f9437f832113c61d0401187e701ea047c2b485c1038224145b78b2112760d6c3af41c180461f9c3e688ed120a170408fc1c1165103ce01187e71022077c0f28f0f142627e44ee88f113f903be0e2810508e203bc1b58453004620441db858f09061b7c1f5801d013a4bec0f780f30dca208c08c81bb08d60ffc1fd8835023e09f42588685151d09f60148455052e04641b581bb08d609f41ac89db057e3d8453e411f8052115414b82af0736301c4da811f1609120e1fe83fb0a850ede077836b004603cc408845508a61e64411810508e21b7c37281c507fe043c00a83fd004e5e8c2af83b716561c649f3849c876f0dac01197a307d60f0c1db868687870ff41fd810709a10ede22a8029057e0b0c14b824325f609dc57681a108824a643e78f8e81e7008c07783eb01e64572148c94d078503ce08280230dca07141ff86ff0c42071401181050dca03bc411811910220dac0dd84710fce0ffc1fd883508a600a400a801d004e03cc2b2858b0b1e068cbd184cd0abe03947878a01140e282c4fc85f90a7e19341db40f3804603bc1f58ddb020a1b7c1b5848301e6204441184710dca07141ff83fb106a0ff414884b10a8713442648347136d12c65bf8b8916ee2e0455f8b7b145e1adc326856b256d0a4622a80290522007498b836b08a6005401397a3262a157c4fe96a92fbe3c3a241c4550052007412192fb2da60b9404e947f090503ce0e28023020a1b94077882302320fac408836b0dbe11542298029003a12a42c580f304864becb6982e5013a120e0d08581274d04661ff871b0e3a1c943108ba281e7007498b8453004603bc40884a90b16208c1b581bb020a1b9423581c507fe0fec41a810f07fa09f41ac949b0dfe1dfc07984d326325bcc25140f380461f9c08c80f3175a2ef45ca8acb0b8253ec1e1435988a6156c29487cf25521e9c956427d823e27642b389c8823f047c01187e70b7a046c49b89411062241c13e8b91173a2b0c3c083c284fb008c3f385670ad2170c52085432f46284a08fcbbd0ace2e5208cc9d113b2272424189d281e703cc08c811b86c21d7a08cc937128220c49a289070962170437b8b91173a0f0c56140ef8376008c082846b07fe043c1fe81f501de209c2e78751131204642b287d10e321c6c1c280230fce1b6c2de811f13321d7c4a089070b82263208cc10508d6008c36f80ef104e07d42e7898908e21b940e283ff276a522437f862102321b6c08f811b0e3a1c945d1411f86c20d6459a411b8db616f40148455052e008c3f3811b0ebe266208dc5bd01e607d42e781bb00461f9c1fe83fb12824d8c483811f0236019c059844d0a52))) (q (ReplayFast.packedGroup 6 0xd561f2830086a71b848f4432d9fd24d4c489432b824a0192194c2c904b60a6c44c432791ea22a214bc68f052d0c56123866920110bb600a890884fb1cfc82f40c58fda1fc466740c1818a000c0604257a8f22fd2129cc7718fe1fbc63d4251875a0ea4625423d872e0e545ff420b802a0f54bc48ad4838b005412582510055070e00a8e0b2fd21f820e0c42325d5052e217846c8243005404785c708ba23245959448823f015c12940f39c8a390c3288dba81ab03ac28d80e28053118c856402788463f3a011c3372059007619c8760802b008c00a881b01a9005608f897d0052005400e80271f3203cc06a83290ff60712079c0f301aa07042ac898507fe0ff442e87b30f5a052c4ba8351071625e418593e526be1c644b289a10eaa1d3c4c481211331070607980d508a625842ae873b06fe21740a5832c836f1d54b4d414b81aa03cc3d687b3023e0ffc1fe83090e321d5419c874f3016052c17681c1036e156424b81f71ed106de3a7875503824cd429481811ed1052e2298de704ad03ce1a9885d06b20cac06a83ff07f62054402835701e620d40a5811f01aa114c1fe801d036e4f940fa858f04fa36244cc89a112ca261411e8988836f00a400a801d004e3e644cc8f8d134225e40db89751aee47ca0a5c11f01aa1cf46f38daf077a07d411293e50052005400e80271f3226644d08979036e26144c889950e3e19346f440f382960d5c1a9885d01aa0d64195811f08aa0ffc0148015003a03cc39e8de7077a07d404093e5052a070c11986ab0c421b9c33b83268387035439e885d100a205408783ff07fa4d5c0e183390f561c64475877f153e29145538a93152e0eaca2040f386560d4c0a580f30416062211ec35b0241082e1a9885d06b20cac00a802707f603a4098812d0416082623886e7089903ce42e80d5102a047c39d823d04fa0c54059837709a603ca0e1c3ff0d56189a079c99912da25d44b4820901e5052e1ab835310ba035440a835906560ffc00a801d0d5e0b0c15f820702961ce4a8a81c3044238ec32586e70cee0edc042835b04160d5411e83150166134c3b1893925c222f44ba420b831204c4105435586a621741ac83278ede082a0a5c0d506561abc16182bf06ae0d4c42e8805102a11540148015064e052c11a8e3b0f820a5c3bf860b077a26641ad898d07860d541d589a087872eac5338b69075636921dec0e104790d56a20835514d50eae1de8937106206dc3a4432781aa0d5c1a9885d100a20541ff83fb106a20341938b95173a2e345738b9106b619341aa893707164e0c5848c6b2ad22b0a193c0d5101a0ffc1fd88350d5e0b0c103835706a62174402881506b2047c1d5878d070a38ecab4862903ea1c6c4cc801d07fa114c2c78d8906b60c9c3af8937106226244d0835b077a159c1e187cb16da1adc55d43c38ace04843e58a390d6e286a1d5c3b707562bac1c58b0a876f2bcc1c58b1287570eac577838b161d0eae38f835b0c9a17dc1aa893f12225d643064353823e0eac4be835313190eae06a873106ff0ca44c64359830e0caa193c4d313263e6c275832686af047c4be43558e3e19343ae4329823e25f406a87f3065226821a9c7fb13310cb61d0897486570cac08f80d503e64f944bc897d071e2582195d05b12c10c561fe835485770ce41a283ee84fb035c13e4291903a0fd213ec73b047b0ff42ac84a4838b1cc44cc41b786a6071208fc0d5103a008a077c78d05210356077896901de06dc06a8015003a0214040851b130a03bc0db80d513d6005400e8081010a14842928023023e209c2be851b08a650644ce823d0a7e1924938411f81de005400e81b70102021406a850f025604f409c85250a42134c4ce80230fce2044032857704fa047c229858b06be1d7c49b831505762b8c1968af8862b2ddc5ce88f111d228ca15dc3ad072e0aec58289fd0792395a15dd34529960cb470a8a4084fb03bc00a801d036e020404280d50a36261211ec0ef036e035400a801d01020214290898c823f03bc00a801d036e020404280d50a4a266206ac99d004603bc00a801d036e02040428f9b047a035441088230cfe0cbc13e811f09aa262213ec0ef002a00740db8081010a035433f851d1309035606a8998847b03540778015003a06dc042823d0cfe266211ed26704fa008c0778015003a06dc042823d06ad09f60778015003a06dc0428023132a0ffc1fd866d29f2190206ac0ef002a00740db8085004608f406a8968847b0fec37086e5088d03561af823d01aa1d5c01183df104e1b4407782f312e2182c32481b700ce00a40138015003a3e644ce80811f36262426f8e5d127e22541318207010a114c1fe95ab04fa201c4c2855b057508f63ab897d047a192c4ce802307560f144b8423d81de005400e81b700461d5c04283ff07f6111c36f86410c92008c0db835f133a1c743f38067287624dc49f8831112a0c5411e8262862b008c0778015003a06dc04283fb088e1b9406a8081040e2f8c933898d1f360ff426f894916f6201c1068ae2857714fc93140d581de005400e81b7004602141fd882508de38ac223864b0cda0cac4be80230fce267438e943b127e22541af80ef002a00740db808100ce26444ca83a7074652d44b08975040e03520dbc02306b203bc0148015003a009c4b4899d078a25c43058995036e) (q (ReplayFast.packedGroup 6 0x4f8c85840b788c63f3c05b94f107fa118c857804f04ba0ffc23186b9017342c405c909687ff0a6c1ff46b9809e013423184210dae42e42d2846d11ae4b5c3fe43fd809e02dca788463084242dc31695ad07fa234c46a88cf125a216446d86b9260611b42b58822816f53c43798463009e108441297630b6e11b446b88630eae203c344808d215e148405b480f809e10842db846d11b24bd40278463216e203caba8822904b1d5c269840127c62ceca1a84d308c6013c210864b08d6100422393b9216120861bd8a7e8eaf118c81e46f38eae118c027903d00a6594c12e9317058a425c37988288eaf53c4231804f0eae5d8c85b862d1a762084411d0af212e15dc8584821809e097421085a70d2211b23abd4f108c642dc81e93e32162118c856804f0c5a097423184210c9642bc2ee97b12e5e413c84e8313104622ac496882b06021ae4410866307be1f1485c87570f6a209a411c25d0c5a108446988df27b637c423680090ace083c35c88b91111208623587e70ddd0d5e5a18357031a12a4bea9302901f10842cf947327d91ffe054816301851ff69de905c86b74b5c465835b260515d629a845c83830e8c63340b9811e17a2027c463009d01bebb2852e809f02e4200804f210e5dac85b90b300de42b420f8461216a1ffc0e08fcf27c642c4255859f08da1ff446f88d7217224b443193790aea0b1439b41c1883e011c0e0815509522bfc85847ff883e100481e97bd2f2e09a62da82ca80df42dc79b8f330bba118485a806f1f9e04e43ff960704de09a4576966103ea5f2c37083f08fff42dc81e92f1059a215c45586e11b0a42e2037c423008e01bc0e08d91095240f457f90b10b4a0b2a3fec5e30f6a32b4acb84c90a66156a3f0c2d90f9b0694b3047cbad162bfa0e0c1c1274252da05cc46301711f260268154852f07e414b47c190ae0b1cbd547ad80ae0baa3d5c5a725da237423647a78aae1a4c142479986660c723c6d0372be91d76b8f96ca8e4f16942364151831e0dec0ae81508deb4ffc2d3917c8d3b34040f88a912d291a4633c88de8cd30974ae0461988be447a2aac53908b911d68249276880714e4348845c85bf51847f5417782ee0f8c16f404f809e02e623080b88783044482840b9a1661b5485a404f88c242dc02797630d3a421a027d76b2ec61e34027841f0176235c43180b7a1625b7c82e404faec65dac3c69087216a40f4bb590b72ec6013c21190ad216602e48588fcf0b4e014c05b8497092a1b8485c83e9209e0fd4192816f0626354c2aa8e84816f42c405b86e1216242e43e383e9209e0fd41898ebf1d025bfc3ee40b9884642c47e7805301720b2e37090b881730fa43e385a708463f3c79a909d016e413c0b783130326228c43e88c112aa02e20c9c863117215bc20186b881730ec41da960f2b821ffcb2881d70e4e0b2c12c83c0816f169cb35905d04aa5974b4795c0809f5dac85b9763009e42dc85690b3016e169c85840b788da236c51a81c1016e125c24a8fcf088a413c37090b907ca0fd43ae40b7a1623f3c2228ed30dc242e43e383e91daa1bd4757404fa15a42cc242976b2ec65dec8588f370b4e11b446f88db11c223f451a888703823f3c0298445009e4e2c30c948721721f1cb3b83e90f361ffc2b081572ca2075c0c98475016602e41928668809f5d8c85885a708da236c51a81c11f9e1114470888711be23f44558f311e6a1b843cc90b9213a0f941fa904f0f8e59dcb0795c10ffe3acc05b804f0e4a0b2c12c937a8f335d8c3cc90d30b4e59748314799acd60954ae0478da10e1e3485a8577083e42dc05d88d925ea55d484b478da15a40f4bbd808d216a42cc3a0c5c50a622cac22e874d0dc21d023c4c86f25d9180e30193688edf0f8cb2747638b4e33fa3b0c6a508b91d7619283131cfd1d6e1a58345035e5ab23a6c7b72f891d2622e8741896e4f62037c84100dd1cde0c696608e531e9465f437d86fa4c0a391c58f2bf6162a36dd2f1059a51ba368c01128d11ade97b845c8d3b4bc4166868790ae1a1645595c88cf322acae0466987ea39fa1fec04d07f908a629f853a802b00541144653802a3cea328c0151b89192600a8e188c6700547174629802a2cfa2a4c0150a91189e00a939087af00541eb461d802a5c5a30ac0151135042600a8108894300542504611802a57ba305c0152c1117fe00a91888bf30054bfc4579802a15e22f4c0152f11179600a8d108b9f005430a4077802a01da2e0c015283d16f600a96368b030054aab457d802a549a2bbc0151bc9155e00a8b968a870054583453f802a1e22290c0152919146e00a94a889df0054a3144b1802a517a253c01528cd127600a8adc891700542534483802a4b2222ec01508b9031e00a80c688ab005495d402b802a00aa0b4c1692309114e2c381c287ff0134adc43fd85a233e21fdc01b2c990fae4899184878b005402981ff056e37acb268d1087875614b9543bda0b64d9a1dbc5ff0da50eb6163800a82ab107c2cf947327a5002e1bd819b27d2214443792f500160552151d3b110a24bd416382a28757002497743a987ca1ff216bc0151bd607fcb2682d72a2e0f5c6b1427f858e0a741bd92cf2761002e005827e850b5a5c14a414d829a0a121cac797070d0dfe489837b2e850dde0b18d7486b715a4a5b4359a852239a1abc531272d) (ReplayFast.packedGroup 6 0x4664684916a906b0d6c4148891110e081c01391db2236224c92c804d27fe214443791991f1634640ad92ed258e20d48b548939126446a44ac1952e8a2152449c57723325e1491248919052009c344808d0a42221c9e186d723b649648cc922524c216a467f4887804e221a444c42524b5221e8ed920f23321b54435c0370556056c92d809104ba212c455964110c71b5c930485da6120d521adc6d506b6081c379435b804e0d6c80b48018bba5b3cbc58131092e1ed4bf7435b86b6119c400802708021b5434491db13ea496c225919904c225fc61285211b1e03d40d993dd24b120e60b992c686b70d6c2338801004e100434484492a3e495436a925b261e20dc465954b24b225fc290435b88ce200420085dd10ba1b542338801004e100434489f524b6483c8b5844b261e20e441b884510c6446c64b897f06b6148492c4863a786489414f81792f4921762ee84972d9e5e2c09887b50daa22bc225852e90834d74a0a4835a41e09a4912482988ce2002412d6e52779208e01a816d25b24ffa400c02724ad1ff621294588f970aac14f920885474894151920e8de7009c37947c18f824fc23e4c70f0dfe12923d5c6cb0b0e5982312d6171d8e14ec38186248deb5f0c12e8fca815b02b429d432787ca1e942d6875906aa0c9c40046f3883e09d420086d188962c52306c3e323e116ee0158423890202c220fd7c3202d0ea6be690ac86af17fc3298e8a85af009c88d4279853a425a131c00302a5064e30e88e682b31e8c878402788c6009a027c6d101d1011e6a79316804f11840278027032609e4131804d008e42d437090b90b765e5a027c4610326024c0ac80470376013c85a82632b061b8417383f507c622dc628426384c642cc13c95eb032509e60ac90b6832740f42308357216a42c413c804f0c36056485b80470b4e1b8485c83a90f8e237c23684231f9e064cac188a304ff59ec84b427982b242dc02385a72ef6013c13190b308da09e446f8fcf125a065c13f82d686af11841ab976b0aca056429e8047037642d485b8b19215a208c20f846d11be12de455967a891f51d4210c49b285d0d5e0ac976b2ef640f42e28531011a42d43a68b2b08ba4f6425b848f28e90566bb4846b02b21b54a724159808e10840ac804d0dea42c402381bb02b21084bb583570bd20f8c546415982b21b548594159809e5dac0ac803f008e183481e90b120ba4f0c3b190968c1b192c29885e90bfe007c00b80210dae411c2dd83e91f3225ec2e29313144a40fa0acc0472ed610840ac90b105af413c3d5905c82b306ec29885e90bfe40d481981590306257a13fcf37078a425a0aac4030e3101463eb892a808f118485a8155083e011cbb580510f920b5c30683fe82ab5dec3798051215a1b54023842302aa214c46794c5095228d420097632ed6177423580672166112c130827f00e21f2c61246f3808e5dac0289763009e3cdc8568fcf0daa098c0aa92d711ae11b413f90b90b4a42c42f48ba913aa029c0cf427f8dae01420aac27f009d011e230976b00a242d437980470ffa40f404685e902aa42c23fed0b52ed6014436a903d0ffa0234407c5e921611ff6379976b216a0144bb190ad207a17742ff8533216611ac03384010896159421182610dae42e42d287271bc2236c07a8a3509a201c43e5c10d129d1cae249818116cd1bce7e797632ef601440278f372dae40f235cc5dd2d9e5e2c24b87b50f6e0c5c3bb85288c1b235c75d42d7aec6013c96b88cb25ba4c0c9d894c5058a06342548deb26da427a13fd3b10c1a4b72134c03d011e0adc16b4051aed242dc02882692ed6013c30d903d04fe18be0ff82b71bd6268c34786b307a21edc17592fb066a03b213fd09704fe4172134c05104d118361628deb212d09a613490b2880b0adc6f589a30a824fca134c4212bd640f2131c4212165014685b976b2ec6101402884230c1a098c856862f04d211b2317c42311ae232c3e590b084c7108c13188d71196552c856460daed61014028808d2ef61d04858804f0c361b8421190b90b4a11b41d488de8aab0044a9f43a991fa24b485c87c70b4a0ea46e3909687530adc34786b30f360ea227ec68d0aa913ee345967e880b014423594e504f342dc0238423009e18b467c82c51bd6206484b405181261a6c2009763009e09e478d8fcf27c6014c859826d2b065b74222939f083a0434b9986e107fa42dc028826388da167c8564051809e081c46f88d711b624b446588f30d7212ac0aa859f09f613f46148caf080a0144395835f0c5e183444982628d73436c6e3909a8a8b22844894279aef61004bb1804f08d6192c210976b0a7a1bcc7e793e304f243ac79f862d0dde326c3f385e30f6a32ec66586b9199a111c0299623007a134c09c85450102304c1328aec8de75dac210864b08025d8c0278fcf04f23f0c2b2853d2ec611ac64d86ef0fce178c3da8cbb1996167c35c8ccd0ace15146588c13020e50d426684d10a66506235cd3b5102231e41c88c8a84f3014cb11803d2b1a19041fc82790e0208d48ac8320809f118c0279086816f11f4264404f88c2118c85a845f016e019c027864b04ea1ae4210825f08c611ac20086f3089642bc8588a550bd11bce05b804f0d724fe451a88db08c6052c2d283fe8d73013c05b93052ea102de22f80b687ff1b5c85c43fda07a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc5f4494f8172141418b86d707ea253c10e8277077a090c0c3905b1bd6376c5f7838d17d9253e36b8505115e02e401f942d030e0fd46ed905b17de2fe45f28bed17fa0f8c32d91d5230925260879499013e1b24b0a45058a0a363c05c803f127e1b5c0c38948929b457cb08494987ea376c82d97788a0b02e401f893f046208d435781fd1292061c19983430a0a02e24a4c6d707ea376c4a044a7894e25241cb8ebd19e2136c761494999c63a0426d8e82894f3a7467384db1d3d0e2e253838b12920e4ca9c494998c60e7c63844a7af0e129a4a2d5d12dad250e4a18e931d59250e4a183a3072e3a824a1ce7b07223a124a0d77d1a1a0e441d18c62927f07fc15b823692735dcc48ccc811a2e327a488c88905d1242e015905b12bd24265f5823d847a2fb2187c03f120e0994135970f024a0d3494c830f026a038a092c059007e0492483c03f2cda08d401281fd01c6598ca0448f5917e12fa282c03f04ee551411a80252de2038c06a81470a0a1052289c51308a122fe47a88bf21c923d60bf8167237912fe6ac8d531aae0e446a84125815612fc092962702150ba68d882e92191239ebad90ce84fb347c473415faafe09f4248815e91e7501c20e95c52ee523c6a0b841491db008411748e9947e34f46988d3291cf35244ab48bf82d641ba0bed17f20b205f48724793917e385c3c98e8907263a92470c91d2442105246ec42f204923669a6958116e522fe1ef97eb1c2d035606a8450917b0a741d6489987c6169c1ff487d883a2474bb9486b87ca0ffa3b1d1ab246e1d8c94b486383521f6c2c8480f87ea308461987278722308a35cc7e92fed12ee02f84bb2f190d6e938817d22e502e61ad80b9241d1a460bc950681731b5405c438b987230ec1c58c3c81730d6c05c90aa8cf3530417d463da332446c92c81672aaa5e5212fcd99108d02e61ad82b5006e02e480b925b2332097c44c979486b70d6cb9f459d87ca16941ffcb3306010d6e1ad80b92ebd0d6e45e86d508c60ffc2ce835b08c600cc859825f207a5fcc82e459da13a118c1ad97c30dae42e439388df11560bec162949887ff10bc859435b88c6222405c82752f86259c40743278e3239cc260815f88a2105205dc589083502e60af8327017218dc05d919910d6483a0afc0bb215502e61ad8327017202ec8ed8f8702bd0d6e05d8ea2864f236405dc0bb2e7d057e046940f0a6a58b431b805316764f8498b8137064e057a05dc46301750d566a5809c82bf503c2c2815e817702e404680bb0bd25daa05dc8bd0c6e42cc1aa80b9117a42c42d3905d00a6097405d843b082a12a4b23867911f502ee12e90ad08561a4405d435581720d549f1907286ab22f405c977b08be41ccb16863700a6023459d93e1262e06848578137281e14d4299815f09960c9e21d863d0bba022441983730a5d057e76b94ad083505468618467252902e60a8835501722d6a0a8c1510172446a0a8c15f064e15dc1aa80b9233242ac912973102a20d6a193c0b9241e02e488d80b9233242ac92c82b5128a1ae20afc355017222fc907911b24ae466431b925b04ba0aa40af925928a24954193886282bf057c0c7859d07fd0d5605c835523b50c7e43f887d10de4b5c18f4669887610521ffc94510fa238a1f3c8df115619a205cc463207a118c45f888911c2514446e856520ba42b405c818f02ba0dec6af887f07ce0ffa470c8dd11c2057482e48e1a0ba42c40c7894510fa59441ff48dd88c60d5483942cf80b20b3a46dc3e32c752366147924491ab0b1c461c1950131054642192d302a12306a6a924c8767446c25a922524c2495c8cc82c70765208622f929486ab22fc1aa86370dae483c855925b2332498484e803702ce0f9412e8e0701210d56231903d117e222431b86d71042514434e84632166427485c90b10a2e421c82e894504ba228c1aa4821917e222431b8463213a421c859905d215a097446090b1017217a45d4857710412306215859f08da237c45583552a2642e2410c2b91bb62082061c31302f2030a45fc28f248a22f614794f491373ce42318fa691270a3c448d2451113118cbb54887ae7a42ea41ac1891e1e257a414c463217d0ece14e816b07665b6c4604825a44a4664b96916a8deb1bd47ec44a1894209ca3aec53f171d030e7ad80c28d73210c1adc091006e483a174c16b20c10a3e013828f21550b5e0ca82e8851f221c16b835b110e224c444828f104a009cac18890851f221c013911b08020d6c41488351126222401e81390daa0a3c0c096ab0eba1ae2147c04d11120d6c414803d1126221c01388bd055e0a3c44d48bda58e22a68cc816122d5226e91d91932a1a4592147c1ff056e37ac14782c52b6e155c12a85330a6a08cc7c5957e9113221c013911b110e224c44d88a9104b009c92a91991112496402688249153009c92c9255223612ac026925524b21b8493085a12332446c92c94e7277a57842b8489b910e20d441480270daa496c907825d055600dc34e916b02f2024444cc84b11560d544314893910e20a401385771123446c8cc922502ce4b1a443c35b105220d444385ff0a664f8c2008b3b0342134436a802708024954223925924b610949dc48878bfe14cc9f1840116760684268818d2ca6009c09c86d5110e16f435c96d71eea3d4c7ab829f1a11221e01397b10f96) (ReplayFast.packedGroup 6 0x1b60368ea91cf20e7474741bf8a0a5c8a068d26111ba4a12036cd7d1ab60e5c6aa4061817200fc08786d701a201b418d8317115e018455e812328c204b409884511a92367c4ab8277037e1abc5c78233004214fa0dfc0b910f61a240df81f307b60f4c20588bf07fd06fe09885ed28461f6c38c840b0e5a22fc1e8895080c31b5c03688af01720c5c18d80d110f61a2403086af171e1e1c29f878b011a023c00b802101da06641678b6b0a8206fc98c82190f9e0e2c33985990da60ee42c74219807e007c07281bb016607740f480ac8333023c993896b0df20ba2030c6890d6602e401f806d00c203340cc823f01c2034436b88af062e043c34482b7129e086400b9407281e5f2c1ca826703b60f3c3698307881e104426e852f181e16442cc8cb7255d099ebe581f507b6102c369840f082213742978939253d086610e8219115e00547cc898f12ce265c4c1899b0cb628a4133419980b2020410a821d033200aa11fc06101a207a40ee80b900da038406686d7115e0c5c18d81bb021e02cc43d8689047e1744a1193ab08a235246cf834d0e321f6c29c80ad2aa108fe06880612af607a40ee80b900da038406681570dae22bc18b81bb021e00fc05982070d121a6c2f684d30766005c0318277285a253ca03940f047e102c23c423f872a100c35a86cb0d8e1f6429d847d1dfe0d7c1838c33198e332c62f871f0cb608fc31843078fee1e743cf87a5191231c46418c8b190a0c1c2fb86fa86bf0d7c6198cc718fa196cbfb435f8e3a13c41af875f126e4e0c27f8c890e96322a27fc2f30722313a278c7271841100e63d8ccf072232321d9c6d7115e0ecc31f86c90d8e09dc6f580ad002a00ac0fc840308175844062979b1919100e174840b1892306c32d8c44815b258c4cb898312b61be49b04061817201b418b831b01a21b5c248806100b20b3c05685ec80c31b5c06880b900da0c5c248840300c112460f797ed03ed100e18b831b021e00fc43d8689015a006400b806301ca09dca16894f281e100c98040ad8dae043c43d8689060a02b40d1980702a902b6182810f03da02b432a872d0e31018605c806d062e1b5c2f680610922018c13b903689230ecc31f8277277e144c27f841480c302e436b85ed00da22bc18b80d1021e00fc34482b7043a253c47a8019002e0184a0380e5281e1244aaf85130a760e543ec850709e246e482988bf0d723d542c9865b0fd2197c77548f5817201b410e82b70dae17b445780d107661b1c27881ed0caa244428346b999a230542b68cb28b2730cc51d8c308a0f2f945fc8bed17fa2ffc600865b0d7113c61c081e307fe414c45f9611018a3224646865b18450ffe5f68bff07222fba1d9c41b0a0e105a1c5cb63172613c44e3427d9bf634b46fc4155870206a40d1872d069a1c642609684819f0f6c0e140ad898214dc20d86c70b2501b606886d7017209f409680ad059e01b43578d6b26323992036c3b304fa0b3c06880ad017200fc096893f019e35ac98c838707161b5c0aa88b303b601b41ff438b83d22502067c27d00b203445b583b30dae0b3c99080ad071602e401f812d0d1224fc4a780b9007e24fc36b810f10f61a2406797cb02aa22cc431c3c90da619cc43183ff8b3231a20aac1f507022502067c0b9007e24fc43d81e90bda0554067931908aa0e1c1a8c97b12ee0e444cd415581d21d14a11801f02a90ba61578350815b0ecc12a838b017200fc068827d025a1a2449f80591c5a536c0738025046e0a643579551072a0b3c5b59319083a02b40d481ed03de0f7c2ca890907fe0ba2282cd392d9a368a1dec8f507ba06a4bec8504876703441d9827c871702e401f80d104fa1a2449f894f00b21b5c0878ddb076609ac1f8838a87670164572427d8172034413e83bd0dae076c1d943bd877a02e46c7803f127e08d411886af0042503c473c39512811cb629c96748b0716942d8904088f3222447343bd877a02e436b83b3927a00fc49f88890765102e89d91c32fee490c72492b887971b1c2c1841a877b034413e80b9007e24fc6ed81db03b21b5c01f872d046e35ac01089410a7e399205dc6c7017509f634480b9007e24fc06886d7077a09f41a18d8f046208d4357802500425bc4071940f08f204c428e839512820f3c60c83cb0da625742c8840b12c20b0417490532ee63d544b2cc9d0fd23282160c2c117fd258645f890892bb132c2cc8c0f23722fda13ec3bd0d1202e401f893f129e034436b810f12ba08d4993827d03d9257601f802503fa58321dec0b9077a363c1e983cd04621cb63578940877b02e4b138689007e24fc4a780d10dae043c6ed83bd046e08d435793270e5a48fc4dd81310932039a396c0b92c4e1b5c47a872d03722a2ca0785870af62532396c10f00be52643648dd50836039cbec81f68a0b0c3c25f82e90b4a46e21dec02522cd03460c380b9021e141402c830504d21b5c06888af07ea416c167895d17fa2fbc2f9821d17ee0ef415787fb06a30a74853430f9b365dd478487ed1d910c163aa962a81a3141436b80b9040e0c3c19982cf1442061c2f983f50166416c5fc8beb17de2fdc5fe83510e5a0c143fd80d0861f1a2405c803f127e253c2828187061d253eb168f5e8a0b1b5c28288af129e363c0c3895d87ea416c5f78bf917ca2ff41f1865b07ca48124a8cbef17ca)) (q (ReplayFast.packedGroup 6 0x3c01082331b1e523c0cc438d81720b8c356838c85c70d14171438d803a1b5c1c680b90c3e21ec99383b907e25a7c19d9369042a503a1dcc87b06620d8c9b4940f001e23b21c6c6ad0172187c00e887b0dae0e341a2833b06664da43bb940f077211446c78967132e25fc32f90dc877300741a280b910f6187c19d9369281e008400783331b26363c9ea438d81720e34171c68906921c1cb168d0522ba268c171438d803a346405c861f10f64da4a0782ed1bb625ac4bb838d12f50ece419801f09710ebe9b482ec873f337c7238e388737016421d937087330e6489091e1031e467a1ccc2d72216064487e40bb898214dc2c695510b16005c05d43938a6e3a1a1c5c8af07b608c2030cd491b3e0182183cdfb0fd61fd470442699452266a121c19f26b60eca11ccc9f192e1fe4640421797fe2fdc3fc8bee83db41bc0bc914c82ab33143fa8cc6824b363c07a8277259a090c36940d5883a352420e88f300c239d486e407faee645ac88d90ab202e4964968919880c3501c478401d8172018430f801d007a016406a82690dae1ab435581891e1e08e4b11832100fe0fc41e488e880ff02e430f80590472588c190803d28ba21ec0c486ab0d5a1b5c08783050d12049410b815500fe564c36486c71bd605f20aac49103da17b43d38154847302e40c486ab0d5a1b5c1fa82392df2049403f95930d8e0ee2092c0b9007a2e2c1178021024908e602c803d0102089411c426980b209a431185110cd109a602c8081010610ec33e421b836a14fa06ac01d00b202e401e806101aa086c19582250101086e00e82cf01aa016418280b9007a018430f887b0d12043c36b86ab04d20fd4096894515ca588c5b58f25142a22cc1f8847310c5035600e8059017200f4030861f01aa089410d808115ca2af407c890a81ab007402c8305017200f4030861f01aa0b3c183810f0dae1aacbce8269030e04b4092801f01d2488420d86c702f9049636b8124860f0884572818684a72a0c1d18aa081ab007402c83050172018430f810f0dae1ab4355826910ce1ddc06a905b12be04961e5817c81ab02e40928059060a043c4339579069a1b5c01e8689025a039c7168f250796503c21d84112b26105436483bc803b02e4030861f0d121ab4355801d03123c3c06a9181106a503c20888e881ab007403086ab0d5a02e430f80d50642086c11696f9066e0ccc0af8835075e07dc0f6940f0af606e20afc08d00be16ec2ff40d5803a018435586ad01721a2441a940f08221e4a00ec6d7073e007436b839f07ea4c9c0308e530d561ab408780b90c3e1a2406a8473019a07940ed815f062e03841f8969f079e1b4c10a83070b8108564b5896705de25ba0afc0b9007e21ec5c5822f01d2006c010815f281e1e5c3c8838b05d2094c1c9839b18d9035699380d50caa0e648c740d5842a03521cfc0610d561ab436b8455115e0e7c047897b12d6266c4cb87f705d10e7e03080b90d561ab4344940f08220e7c23c8c8f071a31f223cc39b074a31c222ac0b900c21aac35686890f2611e4208955126b225ea208c3950f2e58921d9c9e7132d0ebe82d841081ab00fc07580d529b63524994822f003623849c4438b989630e41cb8c3a819b033410a425192ee25cc1cb899a847308e41288c6d075e30e211ccbeb2aba2f9a10ac0112ca903be04e817b1291018611c80b90dae018441a80ef0716062410a439f987a312c1c88c3a842b01641cf83210dfe1c0cc058935106a00f434483b3042a00ac78780b12f264e9c5f3834308360ba41f886c708150ece02c839f30163c3c2788410871702e402c803d0447087400a80f9010103be0308239017200f436b83b304620e2c0c480ee82fb102c174847881df02e401e893f106a088c1e5817d01de3c3c5f38beb07262fb21c5c059264210ec041838b28a50ece03081890dae08e403088350796503c357805901720ecc22a848109160ee472c834301610ee620583b889171204990882d28a21bfc29d43cb80b21b1cac9841b0876122a1d9c6af017208e401e893f00c208d4010940f1e1e0e54484439f807a09ac1b38080847301840c482391b1e018441a83b3281e1b5c35780b90a7e2e3ca5183cb07b64c9c0bec17d1e1e2fbc5fe87f1180105f60be8bef17d60e7c5f343b380c206241d94479987a5b9c62543b38dae08e41ed932700c202e41dc840b07120eca1dcc17d07722fbc5ff821d07462faa1edcac726425a142868d48877305f420843b381721a243599327047b08744a0423980c220d436b80b907b608f42fb83b9076608e40ef8c1906da4244b4f83cf079237ac23c45f7926a1c5c6f685250b33551420a43b380c206241d945138ff61fd464744ff98ee321c1c88cbe876701841d98f0f08210ece05c8061056e3c3c4af83ff072a503a11ec06101720ecc11e86af290108f60308189076602e403086d71e1e20d4278823117d60adca078395047913c649a83630caa0fc44d183cf08f33c3c28343b380c206241d943898d9637ac1c443b38172018436b83b3106a0ee2208cbef17fe0e945f343b38172018436b83db03da3c3c5f783b317fd0f6e1fa84bd03162fbc5f28bf912be0f8c1dc8bff07462fac49a8bfd0fee196c90243b98d5e1d7411843b392be1a241c88bed272a55421c5c5111bd908febc9802a843335cc6b887e91add) (q (ReplayFast.packedGroup 6 0x1aac35782372302048c0c080e0816b02b405a86d707e902d636b80b900c200f402c801d015a02d4a0788ef01a630642398081141a087412840d391de157c2ad89db04a102d6056806100b20c1405c803d003a21ec34485350a664da4abf86b328ba4c4c05a8c190a8e544404040b58172007403080ad00b20c1429a85332afe00f4a2e93130d12588c1f8834309960f34b4f86b3056e30744a28c0f048a318465b80d322560b1c91d40ad816a023c0569333024a4d0c4bd897712c60f8c87d82d7174904960308059060a007405687b7017221ec3d78719016a008400f803d0d561abc11b823306ca1cacc0540e189260392056c6d7016a116405c8689015a03843598125043a25ec4cd83a312e5049605c801d00c202d422c80ad01c2008402c803d046a02048e994610ac103be2ad8f2721ed038605c861f016a018400e80e10d5a02e430f87750042018402c80ef044a1e4c04792cb02f903beb11803d15ca4f52070c08f00b200f42ee813907365c4c281882f044a0884174825314f502d60308059060a02e400e887b0d124f04aa886d70796049405a8355066e03ba05ac53500b20c14299957f0d660adc1ca9369007a066411e853500b20c14299957f0d660adc1ca80b501c20c6c4a0419980b20c14a4a82cf030658f2092c01d0d12018402c8305017221ec9e095510a6a14ccabf86b30dae4da401e945d2c462884111801d01721a2435982b7072a1b5c3a2854f0a8e126c25f8943024a07b40b3816320b1049606988a9218e168486540d38b6a049205ac53500b20c14299957f0d660adc1ca8299007a22bc51095c71bda08d419b83350666236426580b50332129c93080d30b3e09020ccd133248246dc1d692ae816b14cc5108337099637b4ae388af07ca129c92a81251286152c25f80b5222e4142092c5a508c6434a069c9430a9612fc490838f074e39f203fc07f01a6290c1788a4681a70bd41798a7680ff2a0c52882ef1561018608780d3003a01842f48017060a0084007801f017221ec344807f11de1cb4193861f0dae03c63d883f517520fc2069c6d7003a01842bb85e9021e01fc068897b002e1834069874d10fa11444bf40d3803a01842f480b9021e01fc00b8305003e15dc43d8689064e1cb43eb83810e220ef2068c5e91752376c1a8407f803a01842f48017060a007c05c887b0f6e1ebc19340618dae01841fa810f0dae018400e80b910f61a24171807f2782023c9a1933312c625ec4bb83e321f646140cd952c80ff02e400e82e300c221ec03f8199056e02b49b4839501a217c44a0831b0e865b0a068c0b9003a0b8c43d806100fe02b49b4853510660e2c068805f01dd034605c801d00c201fc171887b015a4da429a88330716066415b83950362034418d8935043a060c0708e0b068604fc07883e3181231c45f780d317a103c68c283ff02ce058c82540e18306102c28381ed02ce058c0ae904a81a302e400e806100fe02b40cc82b711cd02b6a079343133625ec4b183e3230a12bc0b383a30722257c4b98977030622bc8e980e1259602cc056407f81720b8c43d861f26d2503c4cd897b07460e944b9822b12d5018636b806100fe0cc419d83f080ff0e340cc86af071a1b5c03080d1262602e499380f10e061bfc4fb845108220fc4b4f8343079a252c2658415001a005c00d95450c2a0c6c3a1807f1942302c64f8c9d192632545e987e91b0d03c61c6801d01a202e436b8061264e0664171887b26d20494a078181002e17d422885610abe29bc20a83432abd034605c801d0d120b8c43d80d10f6e1ebc9e0936907661c62068c01d0bba0e3405c86890dae01849938199056e0b8c0dd887b040e5b3cb1e81e503b6049438186ff092a0e1c4fb838b07e25a7c1a186d301a2533c29440d189a624d407880d10a1a303c634815f04890346634815f01a2319c1cb8c7281e3305c6368bdf01e232aa0afc7eb18de0e5c63f4125a6d246042fa940e80c302e41c68199056e00741718061067604943db9333077104960308333071a1b5c0928a210172363c19d834303320adc0af87030dfe132c1c3845108262464363840b01a1057e05c801d05c621ec9b483b9281e216c4b7896705e625ea092c01d01720e340308d8f06760d0c0cc82b70d120b8c36b887b0d6a134c2ee83210e061bfc3db8495070e5b3cb1e855b016211640928935002a099c0ec815f1232103420783db07b213fc201851306bd0f6e4a68c0f0489057e06884ff0a26100a092c0b9071a066400e80610676363c19087b7056e035637f83871281018608780b9071a066400e868905c61b5c43d806101aa087407a83db02be116429993691c164f042658745024a11442a3954f2f75057e05c82b71bb6057a06ac06101720e340cc82b7003a376c17183b90f6e114420880d51231104638183370632132c2cc43bd88a2454c55280d112fd0ee605c801d10f64da40afd40f12ee25ec1c886af1335018605c838d0332007436b86890bba0ee410e80f5043e084cbc5815f2f7606e4092806103ea523c70584ac877300742ee838d0172066415b8ddb05c60c843db84952d9e156c1c5940708b2250400a874701f204040fa438b8eda0c643a243218bba02e4171887b26d2503c00780211b2608d41909431152a07d20ccc0b9003a1a2417186d710f61acc1c5810f2782) (ReplayFast.packedGroup 6 0x2f9c0bf90ba823b02b405c828f003a01bc02880bb01ea00f4357903704624d94195808081eb1bb403789f5089632743558c9902161b441b580f51b1e4b3464d864d29c9042e32d81ec81ab1a24118942d04661cf47af8021040213f435b40bb851e007403780510d5e0a3c00e80b9048202d409283e5187902d616d808f1b2902be4d185b3127d02b6147801d00de1aac028406faef63e92028c6d7015e0a3c00e8689015a01bc1fa80bb024a111c2e880511cb222cc5d48cb72e8e090a028c06f01721a2402883f5015a02bc00e84470ba20354147812501761cbc01e819f0bd257d402a95451f66164c65b8155016a196c66787eb19a102be147801d01721a2402880ad00de1acc1fa80bb024a02bc10e8e5911662ea41e480d30446174463480b502be3d52057c01d0172014406a806f07ea00f4afa80170036551430a808880a302e406a806f015a014402993e306ae0b8419c83f680a3035403780ad003a1a24356810b011e3d7c02888b104560852028c017011e02e430f8617007a007434495f504ca0c5450a80510da61f6c05740e1a7c60fd206ac06f015a0074147868901c24c4c22789f512fe03542bc817c81c302b400e89f500de0a3c34483f50ba202ec22580d5993e325c64e87f5024902ee3978cbd0f7e0dbc380969f2f0501be36b80ad00de02342f4811d27c6035405c8225003a0a3c2ff87ab0be6111c9298223024602ea06ac0ad00de047402982e1011a17a49f180b927861a2411280d50d66194c1c1821d030e416c25f40d5851e007408e80ad00de4f8c05c8225011a17a4929805305c24f0c32985ff070614dc3d58151030e416c06a80e1052606fc991857b2cc1038629280e081ab00f40438bbb1eb204f409580b10e9e4e3c1a6406f8d1202e411286b3056e01bc10e828f003a049406a882d08160e244a040af815e1c62037c06f0172089408e803d285a0a3c00e8689015a111c092819f0bd206a40cf845d072a04e42e880e1081607d43ed845281c322bc4f4954101c101be05680b9044a0474147801d048a01bc111812504a217a40cc85f3047109465ab8b1b0fee2d4a0ccc689007a50b42f4845d072a0664096808880df02e400e811d044a1a2412280ad007a50b47af828f024a067c2f4845d072a01bc0d4c18720b60f945f7406f815a067c2f480b9044a047400e828f00de17443ed81a907ba0c3c05d93231bfe02d2122c03d115e55140424243a17616c485f406f807a174409c94d328260c5c18c88af00de0912112c01d044a111c147810b04860492112c0b9003a0a3c3568125021609444f38225154a0c0c3c942518172047401e810b002e0212085c0b9015a0074147868908ba226c1c940af84d6099405397f126de4b5426180af021506660c48f0f1ab635f41c88d68823b0074225801d13ea0a3c64083e5024902b636b80ac81c3062478784be815b0a3c00e8241024a03841fa80ad04a2066408e42518bba07ac22393130446022445980d2823b0ba4457836f1cb631a2070c24101c202b4033828f003a1ab41f28c89191e094408e8c870fea1fac6468c91115e2b544a0411d87ca323c392897b01720adc103869b0d6a0474640851f0816323456a86cb0d8e127463889411916152c1ce821d0c9a3474318411d8bba0f946478725003a0a3c08e8c8d0cb24a3c3b191ec823b134c45789532b4614246328c8317a204746424251888e088c6404199ae8e0662122c1390a59048e4578447264237b4a0940e18d121acc00e828f024a091472981230b2a09a4070828f003a0904122868901721acc0928e5302461654134825105b70b6c6ca412384820a3c00e86890d66049412281231ca60ba42ee82e305de1b2c24e891504290bbe34488bb08b90b8e05c861f0c2e007414782e282471a243598e53003a0a3c223822302450ba64c580e1196d0916344828f003a090405c86b3024a187c30b824501590b6e34489a31bd60b6c9e3845c848b0914205875126d22a2c24e42e391364da2133c8292519094e01e878c846f1a2449f8237142a0eda128cc49140a312a122c03d13ce4c443bb94b3027a4f42120c01d112508f6233924884771e5c240871884570c541f9422391824912110c47f00c107b6410928e8383118c45440ad803a112c0564199a182169485d40b5a51e16c494a40ad815a02d400e828f038206641e789f70e1a39643978f2d24990706056801d13ea0a3c64f8c9d19021fdc0924199815a00744fa828f02fb034c09240ad803a112c05c80b5003a27d4103869b0d6a02b41b78cbd0e361c04993872f2d3e191464c86d118a608ec48b8c9a815b22bc00e89f5015904967b9929081a3160c44340bb994202ecbba8eb4816b0a3c00e9253016a27d422580d1024725fc06980e1983a1272069c965193d034600e89f50896034456a891881a30a3c00e9253016a102a05dcee51dc61fa477040b58172187c65e88af003a27d422580ad993e070464040618212134200ec6d51a32007405685e900c202e405a87af0f6e007c2988059060a21ec34487192842154c05d40b58dae007405685e9017202d44cd806128a20fd48a9897b132e1fdc30683e31ed902d600e80b9015a01842bb80592c461b5c5d483f101a102b6087806100b20c1405c803d003a21ec34480ad016a1edc3da87af27821c641fa801f0042)))) (q (q (ReplayFast.packedGroup 6 0x53cc3709261053e0b3412083b280170564024803d073605840ce903d075a42dc37580bd059a0b9c84b829d20ba002c1bd90b10a62548c6ed8e0d155a1d820cec46302c30564024803d2156446c09c925f017a0b34912829f233212d40b38913225e2274421887304c65e5209cc05129d9048e09c838c820b560ca7940bd83fe043c1cd86eb0bc61a3c15b8deb0f6a00749fa866705d6187c30b8b8b06920cd49b48f2727a9012605e81230092184c8439097020a42cc31b843d216e34ec3159592820b07ec855825d08c23dec04a804b80a242da024c123017a05640249499127a0b140c682b908c65cc490784b5233220940b381811a1501262318123017a06ec3e59225241e3e147c481ed223618dc6d382c724be095412c82a529e606fca0892df073a4bd408286e1078e45ac4928049009649840b093790339067e23b855a8247089423180bd04164f8c091925929e60144370925f24c21f1c0cf420b88c6446c15192448247089423180bd248a496ca799225241e048c10541eda236496c9128dc9241d02f60ac810f03da024c02993e32cd21f8405e834d2c5a52641a882d507361bac17693af0bc61ed429a93c707da1f9499e8827064a1dcc85583fd215a167c4a143918dc253ca1a6c0bd044b0bbc855411b8a321d94bd740bd88c653cc0f687e100a659a49f18159021e483c7c580bd29320d4449e82d50736496c17681a115da178c3da825d0a6a4f1c58687e5267a209c8b5832506e60c4c6e68dd10722372a05ec1ed00a659a492f94f3248a02f49f192590dc249843e3839f22d60564087822524aa16842559199271a06342b7966127f623ea05ed20f055653cc0f681590736496c12e9199248a014cb34925f24b618b4907803727c649643f081670236495422394e327da5884466916b10760c4c05480bd021a0eda08dc5e30f6a491492f925b0c5a1f9c907869b0a7a06ec26981392d9e45ac189834d076e0c941dc8b9b19ca3a4474c8e1b0b861ab448289031d2a24ec46389230c12046c3d48e970efe1bdc3c087831016146476d84891d550c9619284b3063a0d8c37f8dc28773373c32096c10e1a3b6c59343b7878602245cd8e8c869b1f9c34d841d078602245cd8e911d32386c2e186ad12063a5449186590c123a5c3d4880b0f023a6a112c1390bba08942228ddc83db05641d3834d0772421c81e90b729e615dc37090b103da42e21a6c159074e0edc3758577213a118c843903d216e417485990b1059a0d321dec25d28e10ee623183b782b2483c85594f30aee00dc31e43b39a1e49121d6c05129e10e9e02894f281f303e42aa424580a656a42238244874b0b1c16690a48747206ca7b439f80a600ec09695a8833306649f4439d807604b46c1439b8de2014437741b78dfa1c2425281b6871b2bb4b30966f16f10e2e157803502f2329a110c75101c208821c4cded27de4c84988953c82bf057cbd843839bd60e0633395f2847f1054acd823e86bf44bc421979486af14f40ac435180a610f4b16863a869b09740cd947082ff05fc983415182a250b219dc46305dd0cae2558876820b041495e4327885252da190c111022e45b218cc17922d10c56b168f82861f41ac83943058b465972178c15d05e10c0e1368d8285e705742d182f1863e238a030c52f0a5a11dc03042ef804e42a2174c93d034200f449896a485c7011412d82e18552349a16dc05f2bfa5ad4b5191d685270cd4175421184ba181c108428fa86a4432142d7c30de909be088869e84d309d460d42678ede00d4a83887e84bf098412f97a484a7213c98e4251822645ec814424580a6020a085c0250215090e93c86072429090621e92da847718acb1f423984c238f211bd8050fba1e4422e422b925215ba0cfd20f244a0b240cf42258bba581c09c826f1b8208540fa42238b4a1f1cabe42218fc647143e6421593c20fc20cfc19f2ae9082e028925e84030b34022959c83db0b349bc892f115a36120dfc2d1054a067e45086bc83335784a64417d99ba0e7a0afc1810bba5e2c098831709210566bad8f2082ab156c0f4856082a337ac09ec66725f504ae1588158824314c409041258b7a0f12091c29b1a890476185823a8217004411040f588ae0a12078c053273d03862de96d681ab0c0c10540d186c6202205dc61709f502e635a8ed8816b06dc29340af821e57a200ec01d279502b6aac8e4080df1cfcc0740518daa0072010c62703710076147801d00de014401087b511210086147801d00de014405d86ed017200849e183f51b2a1aac35780ad00a6094cbdf9316815b27d42259327249a38d4719865b1b71008605780bb017202d42f4800f004202b407840b5851e00740378051015e1ebc05d86ed017227dc05683f50d5e02d409280d1088e31242ee8c4d0fde310a068c0b9003a0a3c03780510d5e02d40688253007a0a3c00e806f00a21bb405c8689046e4d944008223150e38d471b85490fde38c2068c9f5089630fa057c0bb01aa02bc07080d081ab02ec147801d00de014405c80af01a200f435580d504ca1abcbdf88b312562e3c11b40d58d5600f435780d481a30a3c00e806f00a202ec37689f5089632743558c9902164c9c61240af851e0074037805101761bb405c80f5007a02b408e82550d5e02bc6ca812501a249346248c4518861964239826710d6) (q (ReplayFast.packedGroup 6 0x18ac1c68351a12e0b2413fd64306a224bc456827e871b169c1c69087213a097482e83e306025a3cb2e439184ae40f21c6c12329e10bbe23182ef06fe11ac014800b21660e4446f88ab04ff53c4091827e85df0dfc23580290016421c85983e707210a8e04781ff0c222e2a12bc46308d653c402890b708c600a41ce825704820bba12bc46304ae0a8c1c643b7858a37ac45b425788c65dac859846b04ae0e6a1cfd2272c8a466a12bc38d0376024c12b8b19073d02f649680bc873f11aca7880510aee172417388b718b10e76231839d009753c4235804a873b118c1ce838d0376024c84382cd073e0f8c154839901310e7e014802728a20f8c1548099031e465a151c02905de514421d82a2873b2224231838d0126421c177839d073e0ece04b94f1037611ac370839903620fd41f183ad8be236ca04bc1bb0b6e025a151c2a321610e7e0148059087a53c4049846b00a215dc45b84170c560d463098350873b0e7c1ce9279059a1a1c5fa439d873e0bbc1ce83b308da06ec049839907590ece20e842b054649921d6c8d725ae515212bc1bb0722095c858439f873a024c23594f100a215dc17388b708d60e6c2e48c58873b06eca7885b7012e499c2bb81fb244d0e4658c8d1321590e36231837f867641ca1a8c46b29e2014484390972b3242da1a6c3130ffd0cee014846b00150ca62e894bc8423222c10842e9a4a2013489342cba112430c0fd9098854b487c0fd92348547169c0148bf5032a0b3442b8855125a23e435d84190ae107ee12e81fa853706b416c894a80531184014429580d22f0a014c029067509a6366845c844b1a9461b41bf837e3f5a076c1ff056e1a3c35987b701d907ee0fd829b1ef5088eb228ff6833b228cb07402980525d7a0a9d66f06a9052e1308294823723ac15e97c304d103c688f922924de22f48ce4097a4ca169c8ee4029a9de11ac01482a5033a5dec02882e7116e5d440788463207a3cdc8588045012e5f9cace845f10ae4b5c31587c50f8e42bc45588d7017642e43da86e1216610bc130814b18a60bfc2ca845102362c0a078c19d005211ac0289751116e0b9c152840108c640f402280972fce567442b87c51156054c859842f18a60564078845082a73cdc4b782070c96186c3708c5b2172183c22f890d215e4e0c298949d015e0bfc3f68c5e80530674a77846b00a25d4401482a308c642cc13084630592417414e96db2fc900a623580512ea2054c15182c9005259c421c862b0dc2553c2548463216242e42d296488053088c21680288447118c85690b10b3e11b411182ca82a711ac028805f0126511c0a9809d2d6a57f420d89d708c615fc112907316323df20a9c46b02a60562152c19d29de11ac02897512e7e0ca4151c463212d0a4e09e866705264f5214ac0311a3508063e3820084170aa48e3419da9de082c0ce846b01260114028808f08c642dc85992ef059a10bc1308d4d10ae214c6c897971a360a644558a35210e1654016803100c60bfc03881ff1bd604f4015904f07be073408680cd03ee41ca132c2a9211906761058463207a222413290b1216609842178123033a427444c9072833b099485890b304c210bc235812304ea4274843859d21721ed42f1829508a20674856429580be5b3c827831328ca19e2105c20b29de11ac028826508c642dc85882010f8e0b2a132c46b0aee0562105c46b041609660288094841753bc12c888904161d5c20e868f011e5decb16978d024618d49e086e10cde19ac11b8463210e42e412d85928417048c84e86e108c642c4843820b21710966444857729dd09161f295d4844b40f4a2390ac804317740c0933f092e04c4bd8803f14ca03940f78025079a0082110c62b2bb906fe7e38fc9037e3bda10ac3e50715018e347801b00c60a549f995b28417096c2ce4203856e268c6f5942d127e080c1e88af6829b0dec0c78d5f10a2500c0048007029907b60b38ff6837f3f9c7e481631f8d054e0a98704833b167c6f04161883619b420a4153811a13f42bb805129320f643ef82e5049e1b8425d4139807e37ac49f83170bc9048e0ff82b701ea0bb2082c08d0a6258742c0870481e31714a3b40e18e764cda05ec2d126f101de3ca8076817311a483c40778f2e1172024c16306fd007601e80a70101002e024800b05d20894231804900163e2c070925f05d249149f1925900a60074b6a9255095603c4b99962307220884930821507ca1f1c762401d88c6012400582e900a600f4afa826507360074b1193e3021e3e2c92c924524b60384091925f088e495405c8244803b002c02480532c46023408787e1017a3cdc03b800b00a659a40ac80bd216e012417490a91e6e42ac046803d03fe00ac05295f50dd642cc12a81250d1e0adc4d1801d06f2417428b86050cc2247c0a940bd80161f8402480532c46023408780bd004e0c5403b800b27c6012417480bd004e492c18a808d00a600f40ff802b021659a4b118159021e0e6cafa86eb0bc609944d18aed2596303a05ec00b0fc201240299623011a043c7c580bd00ef5b74078826d0cda049c03b92a5267102f600593e324b23e2c046804905d2014c01e81ff0056042cb34962302b2043c1cd95f50dd6178c13282b713462bb496582af1b59002e024800b017a009c12094f4817b002c855911b0272497c0248105244a) (ReplayFast.packedGroup 6 0x10beb05800a8823042490b43c988d24792181c033008a096c9e44211832a063c7fe40278822009c1e441d188623f8a084d7e1241903fe0ca8bf528160742039d0af0896025c108903d01fe042418180730dce10ec02290b1085e42e221dcfd71fbe106616696ef17e901ce07f90ad1f9e045c24580728607559c20e84351f9e42b408b8073a16601cc9b942a1868e190ca6f4109a15a03fc22290a9021203fc2e38531088a10e2084d459216103fe81e843b0dc60424aca862b01fe435c166848881ff10ec08495950c6a00f4181971b04da110c0dd86b5059a03fc56c8baf12661c3c29982e70d3211749a1845281ff0b3407f86350c561b9c6cf81bb0d6a171c26086650cd60a849a38419159213cc56042a1821e14c416686b50a421aec497885928aa06345a586330f1e0ccc34c871902860c6c7f54109887600f416690b5021242c40ced46f17e9042685a82cd0d6a1b9c36d90c502124264a3682a1033904262e38531011e07fc258845d136604248aa96930e061eeca12443ba07a10ec8564473859a117e978943d1e5d10ee01e81bb0d6a10ec235971b2b2a0fe41c084070bf24d0c1668453943210b60ca84a4880f10dc6cf80592b2a5c6c0dd86b50b8e13042038419059a10b4560443b8d6a11e4235442d89d213d42798ab913561474564441f87f200ac2fc847f080d106635a9347059a2ad2203c5c70a620fe4385845d2a1217f419a8341048e5124a6980c72e310b8685484252165094622990a88423025c225821104a20b8481f86e31f8a40e412d8275208a07ec218903b184a15dc23790430b4630aa170c25105c23f4c20c80a70dc64352170c2510dc609441708117210e00cc203848b153a107a203d567083a3642170c6e3059a3f2c7ec81fb1f9a15dc3728fd708763f7a128d03d04a23f4c8458d8121ad0946253804504a20b8421a86e72ace101c6c090b4880f425420342e1894e045c216803305c2111424a42e1aace1074170442d885a0b8422f42518d6a11cc20e8250894f3f6c7e582ad059a00047ec84a7086a1b9cab38fdf1fae0fa446144a79fb61b6c7e844a5831e419a0a6c15d0299125654e90b088bf10b422f90888917029c85942e1aa0a171c298908705c2533485442e1906e462c7e74211812e112c81e82110dc60b84aca862b09160b3435d892f115a5722245c2cd2126122635d892f115a452a170d0b50db642a2108d03d0d6a122486a908b04ba07ec84d800121ae084485e971b2b2a10dc2bb959b21a601c45fa9063007621443c4905084230134170400184ba0ab410880011a4d11ae23590a8891311ac85495950c56510c82e4479886e11ce23885df0dd1084612e82cd055a0842236d2f52aea4282235d7e12165118e2e38e5088c35f24961445fa8b2423a22ac4252b59114e21293a3212d0a8e02c803d1266268c6f582b701560f4409e82a30039113e371901b1b0249ca225d0af00ab015483944478b8e4c343148e5084a7453c1299000888b42b47e78427215110b67e584272111015602a842d012d10ee0cc8fc888730b3402692f12b3a214c3e288cf2a6e162a216c42d207910be16695b4885b10ac37386e321520bfcc048f76885710d45d9441f9b22423a20ccd91211509466c89086804f009c1284417804e107a20ac0270969104e01396388823009c8bd440f804e461a206c0272199100e01391ee87ff009c83b43fd804e433a1fdc0271f590fce0138f6687cf009c2df43dd804e49621edc02722350f56013916a879b009c92a43cb804e3e2a1e4c0271fdd0f1e0139150878b009c92f43c3804e46621dcc02721fd0ece01391ce875b009c88a439d804e42ea1c6c027200d0dfe01390f486a3009c89642ff87ca42e202ad0af00aa41ca038c08f0aee17e202ac09706a242cc0388055014f0e348564055883a06042f0933d025a34dc5b5808903de015c02a8f3727d60f340534071a07a0b341bf81810bc23f3c9b9826110ae214c4558a3505fe01c41ef955a872357ac854437f83021784b05933d025a34dc1ef81ef031a0f3481e812d00760b34af5945501323ce442b829911560bfc12a825d15ca4dfc1fd908886a30d4485690b306fe0e362188fce86ff0dfc822905521aa3f64129c04504a64dca1bfd03d209e052c7e741998b4206621a8d0b3012e0d44856960b084a42a21a8d03d2c160d44af590bc86a3582cbf090a88423349c17d800904222292177c02724ad0a4e1ea83852db109fe013922484af1b942f0853114d2124450880ae845700f40d1cdeb03fe0adc1494191a15a5f8481e4097804e42aa025c5c70a6249742c581a32d264554ac7942480534984013c4630096118c235815908d600a400582ef012e111412b94f12ef6014481e9073011a1d0401390b12152169c795978d095218ac37090b90f8e08aa04bd76b06fe09fc014838d05de009c854843d2f1a18ac1a882ef0052009c8548f2b2162025c235800b29e20bb4299858507c6132c82e86e10a5606441d6427f86fe53c4014838d05de15dc84b82c9004e42a421e978d0c5609fa1c6c2570c320bbc12b802908d6002c88583b300520bbc12b8027223210f402c846b0016442ca7880510aee105c88988b70c5658fcb3d42ef88c6012c23182ee867748340fd922285df0bbc19d83912ec6009c01490b32152514421d90b12f1a))) (q (ReplayFast.packedGroup 6 0x25c03180d9005a03c484b829d1a9a0b8a078c03f011e1a3c15b89a31bd607fc0a883d1027a185c30f82eb045e0d2419a824d0c16047422e402d80aa024c29e86b509a65f3424f802d05ce0b3462a402d81b212cc049809700c61ad40d1802d09120b8a031cfcf01b212cc04b80f10126018c35a84d308c21b8c25f825081e3036403190b11f9e01542cb853d09a6024c24f97cd0966025c03186b504560b9c1668ab91cd617ac11b90b90f8e39b206cc1bb0126036202ac4b309761b8c26981bb0126112c07884bb096a1ad404984b3037601541db84e9005e1224372928503324682274c6b5012612cc0dd8055076e1b9481281991fed12d625d80f10376024c269844b0966018c80e802f091212d225dc0f10376024c269844b00aa12cc03183dd2ec200bc25d848929ca1b841e18199005112ee16282d1097337ac13f40f18376024c02a84b300c61ad400584b9097e04b404984bb01e112fe34782b7134637ac0ff93f507a21eb457244bb8bc206040f786e51522124225cc4b300161b8c35a84d30126018c0dd844b00aa12e40058461055e0b3428b8cfb232e5f848d044b98376024c26980550966018c35a83dd08c2492cbf084b58dc649e2230c03d04821182259c09508ca12ca230c43700b25c6caca95af08c2020a259c1bb0126134c234844a824f12c42354063824e12cc37181bb0126365c03141278376024c03184670376024c031812726e600bc2448851108a5e548d04127896612d40dd809300c60b342ea81270d6a407c78f8f1d20365f842988577202a0b9c80784b91fda2edc0c081ed08422794aa844b9855e00d40bc809110865b6c7fb44b58376024c0318127269600bc24494d08967049c0dd809300c65d849b98851108a5d8401797950785049e0dd8093024d0ad6232943281870ad40614389807a0e22256c1672cf912562d49676863337b418c446b856e39da085c01f021510ee36c805084af02341cc40c3806a030a093c0630002002c2ea8d2308ce043c12b812684f349c4bf0924884af12b4005412780161754166803d09a61ad423482570dca0e2413c82e718ba316427b84df09d62f2c62b8c55024e5a4a13cc08f03fe1a3c2bb8deb056e13f44878f91027a3d4212bd2812fc2493a0c8c12d03023ca412b843a80c70004269807300c6025c23284b280c7064423584d300e61ad48598f371e663f3c6a68489053200b423290b504f2023c0ff868f00c611749fa802b07264dda0c8c00b0baa348c2698073092a0642128c2512165122e269848a892b12b41ab448984c2122222accc517b632e2229c4d30f9e509c074444f8d621f743c8855a800301540008fa101b3015483940a788ce11a4901405580aa000422780a701b2119c23482218dc649ca06cc0a7210e12d426980730dce036416690b121721f1c11087c709a601cc85484ab0ade23ec47e95d684435c6c1109594814f029c229846704770b34938921304ba5f84155924905f608ecaca445389a601cc16690872162165c23290b508a65c6caca84a90c561b94aee87c72171113e02a800108aa125425c8467089e484a25cd087096b3f3c6c084b38dc642d224ac5d51a45115602a800108aa029e053846724e2125480d40a789a6421c8598fcf014e364222ac4b30baa119c93897e1297e4922229c6e505c242cc85490b904ba115431684528323134c8548191216512ce26990b3032242a4256c4372a7508862548220894b1f1c6fe447f88ce11a493944798e2a42e2229c7592e910b8e37190b28213011421892fc80ab0564000c4ad00020424269853d094a0152084c6e309a614f402a810905c6114a181d30d09260482084c6e31b7e4d2a000c4ad0606134c29e80550002478c24a83c9238e104401d84d30d6a3d8c155825d03f65f8469391cd23b2010c047971b2b2a10dc20f4001895a0c0c269853d00aa000408482ab2f8656ea084c02f08fe485a000c001021212cc208d01f05560b3412e81fb201e51c42bb901d03363fda12bc5e10a622cac12b4109a42e4014b8a810880031044259847900024082259c5e1030204b499e81ef07be063416682ab013110ee53483a30dd1104621d9715082112b6269853d00aa3584269853d00aa129c022973b0556096c69344a780165d8218cc8af2b8e039a181c319095a129c1818fed22b6360437191748607134c29e8055094e0c64259811506061b8c22944b389a614f402a84a7095a0c6423486e32041129e256973b07aa129cbb044af8dc6365a256c4d30a7a015418c838d1b7e129637183c8871b002c6b0431989a614f402a8319071a485c2528ff50556542cadd44a5894a129e08a8302894b11a481882cd02f24b7c8098577205e3bcc7ff438d8632134c29e8055071a3fb424ac02f08ff10c420bd7c31a350e3624a84d30a7a015418c838d082e1294155847f109622ac16696fc894b0b341c583e50dca403220bc417092b10c40a54417806a10ec166825d05560bec34888a4871b00d420b838d091310c468d438d871a0b3415582fb114a211423fc0372a6111e6234903088a711a490c443b88d2402a18cc4d30a7a015421d831923c6134c29e8055059a097415781fb000251c48e691e50aee0e6218cc42f06320aac01b924d25e245cc222c69110a10c6601b82ab059a5f8412e8319261510ee90b8109238e) (q (ReplayFast.packedGroup 6 0xc04a408b8b42022a025c04b249a577c942404b80960df4a63404b9b3a494a001c46929e6000c14094f30dba012c85794f301fe000c0cd85d509a642cc1638fcf089a098436f90b90b5a1d646f093211dc10b1e85a90b3215e175426986df217216b43d08759058e42cc85a90872a1e052412e8df526423c02163c4d307121f0c784404ba9e61b74a798003033614c42ab9097058e03fc85985310aae01d426986df2172012c19d87590d9629dc56491530579066e0cd82818dba0b820cdd0b12152066c36f90b8833716849d2905c800742d4bab94f301fe582c7e786dd091642cc13080030a62155c84b8075058e0a02001d4f301fe582c7e786dd091642cc13090b120ba25640cd885110ae387443788ab000617bc6bc9809071e0c0219dc531093a012a171c46720050a0617d88a3114e4b5c51a93cf29c1093636f849d0286162cac78477284903fe00080ff23ce10ec07f83c920e603fe140800105c6000414080ff049a024c2bb91a5246222dcb22424d850200048d2824d24f9007e00b801f067616aa1a9c5310ec10cee4fd84e3141108a6114845c85e71b8c94142e39e2e0472151d231258e4942140c43b01fd094e00093bb216d094621b939a81ff03fc000928708d2047407fd4f301fe1b7c1fa40ff81fe05461f1825081ff03fca7980930a62155c03a82bf04a60f8c0a8425387ea21a45a141518a62155c2e38093150638a429085b902a2383c16386df246509460c3905b17dd0846218932a81ff0f8c108809303620e6403384d318124a8407f421184220b0c67b825084230844810828129e61b74129927b049b063c179421181260934a7981b10dbe0f8c1fa8211181109361268281a9e6134cb8d8ad9126601d415f8251850253ca126d4f304a21b7404981b108d210b41264281812606c436f83e307ea0e646d5427988de30aa12bc46f17ed094e8df91ad0ffa4702128d4f308d216e42d186df21d909361708c0b08de304211dc4c92e665c7a112cc3d1886207c625420b857e01d461e41518b8e14c4367898724b9038698680e108c505361fa81b107320f8c60441438b8e14c47fd925c823b000485b40ff822e2f12016c467256100060a680ff0126134c0a1844b000204740a8803d005a0abc16686b523be1b8c8f197e123b210dcaca971b2b3618ac03891cd2c86249449792f510b20eac1404177879241ca08ec0ff023a00b48004151805a03fc1dd414381fe00b4233907281ff05440bb811d005a1ad42698093029a050c03982cd04160894089816d01fe08ec12685770b8e0b9c371825104ae05440a6809309a6050c039820b044a05b412686e30aee5f843274251886e559a126c09309a61ad4016811d02ee05440a6814300e60b341058225022605b407f823b006a1b8c93c97e124965654b8d862b15b20934915829f2c862134048424d812624cc90a839904830aac1de423b828240745e5857705cd0896105809309a605340a88177023a1ad47f6822522e215dc17391630dc645ccbf081fb22d2456c01e8406844b024c269814304a201ca105c09309a6050c039814d02a205dc8b782cd0dca49dc1f4838a828705dc01686b501260b3410581130285082e0bb8ea682a353aca19817707aa044c166802d0d6a024c04b815102da050c17780ff07ba15dc29082e704fe0a7c112414389a614f4243849f18aa2f54b8c82eb06860ccc0a14177829a05dc16686b509a6024c105807304a608ec07882e7048209e412682a32fc220e491642a38b8e095e372924d09a6494c1f485b90eb239849898e6e849b094c12697e125e2225493c424d8416090404984d300e60944925424182ee0a8c105959504ae18aca21919c84770a8c0a681770416094c04984d300e608ec12b824d048215dc17197e1242e225c91642e38676493212bc2a3007605dc12982cd005a1ad42699595086e0164b8d8d9f083e4d1c203825726862862151c14d02ee082c129809309a601cc166811d005a1ad480d8411200a03c417386e5204a0fa4204425382ee1b8c0a642518b4606545fa88551106236a126c09309a6082c039819517ea214442a884511f2093490696df2321093601b82ab0122056cb0091968483492c90a92f1006e0aac42888450122056c8cf420b829a05dc2d782cd08ce1b9485c905d07d2451a0d1c08f0d1e55420bbc14d059a047435a809302a25d8468c83cb012e0d5c177817703465394bf0974105460b9c13f829f186e1a9429083e311aa0f720d1d583048209fc41c974082ef0b34b9d8037055605cc0488685109505469a3896e829b134c7a28095012611a4039411d80ce00b40a68177023a068c129843102a1068e08e802d02ee4dcc42892f50d6a024c0d183eb01e247320d1c11d005a05dc9b9885711560b348e3820b04b6353417b91e307ca0d4a08ec02d02ee047404984d30346112a0eac465239505de08e84d3012601cc9b98855110605da0d1c46523c9053604b811d805a00bc0d1811d079212240a8411d822e053408b811d03461074218956708d24dcc42a809511061b8c93c819503aa1b9494241a3805a0eec9b98851108a066615795c2823b00b408e8fa082a31b8c8f1411d822e04740a6c2cd15310476218975b08fe119c371927081b30a9c0a68ff680c75c64044405597a611bc5ec402d80aa119c25980930d6a) (ReplayFast.packedGroup 6 0x25644288845005e5e52026c02d07a90086bb0802101e2112c80a4021a69640740108857125a052c371901f0c5a1afc37290248043085402680f1012640749ff900100423c5210ac02d1fd903c6078811d042a000437183cc842b052c000848724cd052e0a5809b005e49f48d289590337214442297948297026c8114017923a005c129402d82960ef410a819b2ada3c541de819b029610ccab983bd0336052cab6824101360ba4016424185c60444022814b02da066c1de940d0b2a55aa0a5c3bd0002090423492690dc6052a120c21501e1052e0a5821505c6044405981410002499c120809b05c60004933926b071e09441628deb244d094617182d1071d0906325826104ea2f1a10ac09b077a12bc10a83bd033610dcab3819b077a085400082412ada49aa120c2e304a20004222926724ca48440ca82cd048111160cd83bd2ada085612f8467088a0ef478b86e5042a49da128c4610002026c935819b077a5c6c128850b139d11860cd83bd0166052c23082e302da565421b86e301261ad41c0803d00b208fc166818313c91186222811c84a300f4128444baada3c52174c19b077a0b8c0228469012a1b94ab682e8888b11fc1de956d03350b8e22582e30296478c37183bc85c7052c00091dd088a11841de819b0296121cab682e288c30ef4b758460891311a48fc4487855e3532230c14b1f4111160a5841f8136479a0cdc41f0336052c04d91e7006a4bc415784448897052c1e4441f8336052c8ec42e988ce49dc2b9926e83370ba411e841f05d2112c233901b03364bc2225c46702da00d4234927325e24b1c2398851245249c44229583213a024220fc467013649d4174c09b05d2107c230816d006a492c2258bf488c305b401a92f10897214442295ca883f0ef417482cd02da107c963845f08d202542bb86e32459107e166816d077a00d423480950aee1b946ca92532f5a0242174c16d05d249442b292c7083d0ba604982e924fa0abc411441f88d249f4208d2310aee4a1a204c74d27b10ef60a58035072a102415583bd1ac205b4048884325ae4bc4ba343bd8296358420482ab072a0ef4025814b006a05b4048884325ae5d84a28840688131044204973a8823052c6b0816d08225d04963827e882305b41ca83bd0096052c01a976104fe514414f92d9080d102623483bd013602cc0499761045650ca203c3bb17ea0f721dec3bd10864b5c1f5d37307290ef60a583b783320eea1c7c111008a00d49798a9910ae214c4968a3500d6195c35d414b88d20e3c0a58efa872b026c1e2438f871e0e540a580510789094e9c2891d2f6e14820a5c14b04a655cc1de809b076e49f21dec3b7071e4b4404d91a483372144422819a84a7094c0a5838f00024b44a9d92648297365c0a583b7871e0e56bd4819b82f257320a5c09b1e2e052c21f84330bce026c20e838f00ce00d40499251250609848268e1d106e4b5c46596ed25ba0c9c93e83b70335052e000814b013649aa0a5c41d071e0004371814b24cd0e3e2538395071e1b941de95e5000249b410ac2cd04290ef62538395013657941d5c00124d50e561c784a70136408c16686e5042a40921c7c4691df60004234926908d25794810433b883a55ca179c72f11c90bc61ee827f2c960f0a158c115078d064e0468192852f098414b80051ef50a5e164826105f63dec4538009146d080e17b820f058a0a5a09cc03f0272016c10142a385620c0204dc43b0002026cb9c926884bf00045b842538002466a11cc001215903fe07f901a831f10ec04a409b813610ec6cb4165888204d401d84970bb25af40b288af021603a20bad5e5001505a60ba8168816b1c0424c80b482bb06046ec409b813610ec85a409b8136025caf2869b1f9e0ac40ae82c3210e096c36e814904ea543c6de415d8472026c04b869b2eae179c0c0978b092e5b3c18d8c0d0ca21b7c3dd409b8876097c04b90b520e60f8c82e818f02ba026c84b808f0d2614844e581870dbe094a12fc09720e642c40ca905d0dbe0bc42d490b8847310ec04a846904be0a8cbac80970a621b742ab90b318ea08e484b42a3a9b26034234825f06ee41720cdc5690335097e12f97552041097e04a8469000242b4a7996eb2eb1094e1fa87c31ae1047e31c811e83230654b28411d80020426234926881ff119481040f180024062025c0010799000e0018c9509ce3272001c4f909ca32ca000c33b009603c40018001071e49d490d82530dc64a0c8d284310212569c41b923125ae15dc4ac927c81e30474129838f000603fc000809324ea0edc12f80f103020b9c37286e32516134c0c8928284bf0e3c0258253000600048bb82af02f2097c179419186321d6462e404b80060004811833b054600ec07f812d071e5c5412980030002134c93a92510bc206046df81910dca07bc18c9283047649f40c684dd084a012a151c2a30677119c08e42a38006000493a80030002408c1c780ff04a6000c000960b0dc60a8c19d92508547000c000917701fe0e3cb05811d04a60e542bb8003000205e415143958006000493e92511e92469208ec00302390e3e000800307890df6402858a8677109494142538006094a170c2e113fd000e21d800285c3282426f89fa837b4fbc0de42c7ad0e0e5422e4281985630c427584df09ee309c61494a7178d066e13a8c2a8007))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4058839315ca5b42049c03d045e150435080c908461172025c68f009a024c4d1808d0095024e026927124262efc162825d05f6229442290af02fe052a039c22105dd0136000911e80972cec9ca845c80430abc85740018096008400090b1012e14c402685c5013642dcab3956d083a10e485440598dce478a016c23908b9000601680010d36016403980bb012605dc000802108321b6c86240938dce016403980bb059a0084049907508be41fa049c001059a0672039c09b004242dc02c804d02ea024c04c802108e63f6403997e68133008485440938dce0642039c09b0042066a02cc04d2ada012a022c4570d161a3435196e2802f02a4438814e8003008485a815d0042000404980170089012e0ae8021215d005e016804b2bca026c00b820702ba008402c90e304ca35fc7ea405983f6005c103809300961a7401695e501360084142827500e63f7482b906d05520ddc8758577074a0162039c2cd00e600b402595e5002e081c13a8021050a024c34e809b0552353402c905520d215dc1bb90e680e700b402595e5002e081c13a8021050a024c34e809b055201642bb81be80b30b9c15c8db6809700b405d807300961b8c00b820702ba0084166805904ca437c1f18d4d1faa514477790be80b300b405d80730dc6026c128805880971b8c04d815d004241ec83f857704a2012c83a4073817600b4010807320fa026437290828133005c15482cd07ca0b5c04c407381760b3400b802105520f8c216809880b300b400b820700421b8c2bb82cb25e2012c2368850802f00b41208021216a057401080010126005c022c0730239005e0ae8021215e0114af280bb0136008404980170dca1b8c05e804b00b243ba05ec1090455012e010804b212d0166166809b0042024c78d907f080a0fa4850829d1ddd005e05d82cd008a00f4af284410bb2026c01080930dca1b8c05e90c52106005caca805921da0e0407681950362286411f40bd8dc60114af280bb0136008405e857704a2426406c885725de002470940d9804241d42bb84b7213102f637186e5008a579405d809b0042024c06c907502ca43045fa822b10ae02f484c40d98dc61b9401e95e508821764aca80592e360364076c059092e04d45dd97130e024b0a06cd59b2f26060c11f87bd036a157a022c04501b102ee04d8126808b026c01090b70136008404980bb1e3618bc37186e5008a008485090ef07ca0a743e040bb8136024c129868f056e33844d194c307a20e0c09e82eb01760d2419a80ed0c3e0eba129c021212e019c010825321621b940c842538c96026c01082512ae610749d190a884a310cc00b42418042421a11cc9b3042a162a08cc70f0a72085408c858a842b14e43c7845c8403166c39441fb8dc600b205ac6ff01690576232815c833742dc31690b282bb249c04d802102ba42c4093804d005a1b8c0cd841d03f610cc010839083f70084859419b805a55cc026404b8c5a012a0c8c021217208047e7415d82ba008485c86e50059057609382cd0b361f1caeb895511721af2093c021216d047604d90d881b300847e7404d804208e2025c2d1287e5132016c0970043119c0938191009a00b406c8d9700960084371811d02ba34049149271053e35320aec127032201340168d970096008437185cd023a024cab9875b083a10cc0ae85312e4e4df40cd81b52466494c9d19284833714c4057415d809a0644219841d024e365c371811d245249c49d19248824f012c010804d03220cec026804b0042365c06c802f0dc604740938416805b03646cb81910096008402686e3023a00b4ab9843322d234a48b940d9805a012c7f6804b1e2a06440268d97009600842bb815d201e0364800404d80965d8402684670322012c01083eb05de21444228d01076d064612f8d970096008408e80010aee064480882d11ff207b4153837b2db60a0c421889f10ae4f3c0484191809600846cb8577000200bc0c88851108a066cbca91948337064442892f5023a0004489919a83234dcc08ec09b08d20854016804b00420e5423391772d023e7c7ce928724ea125c29897270812509494581b508b9042609a803b0bb2125c37281092e265814aca87011b1904262bb86e502c903c68f183e92509012e078810900965bac4e785cd1e31042608480f1005a002c1ea83bb059e0b34ba0819125b9042604d83c502121a6c07895e50136012c93e945124a2119c93a841120d64b1a084c09b277503c610a8001079a03c40258001023a49948ee81090dc6499a084c001059a04249088127073d042600081fb08ce489c2bb926281e3012c000800b021200b4000926522da54ecb8a86e3083a491caf592668097119c00080f1013649ac931819b23ba012c016916d0302178409681f707be07bc0c682cd055e02620cdc0f10336085604d83aa8337065415782cd2f69012e02580f181e2002c1dd80f1005a0f54078800b0aca0e54203819190a221140c8815b078506461ca82cf2e82052cb9d95a508e653920a5c0372a5d03c6af280f1055e107c1669185061e33ea078d5e508d2065404d80f1250e05cc8d286e5063e5b849454005800a55c2078c095055e2fd442a8883059a41ac3728cfb0322469a010c14b004203c40cd8215055e353437191a0842b11a48d1419b804200bc0a5819b26e503c6a8080210786) (q (ReplayFast.packedGroup 6 0x1434a50931b0f8603fc04a846508ea49dc93882611bf50b2e39887b883a7056c01b82ab03a60242154c37b02f20cb2111c5a10f8e088a13fc08d015e156a0fcc7c703f1088e20e827e83db07b48119755031d03fe11180ff2ec207b481186df204a0f940a5808d0a4204142e385310ca65f6c36183f50b1e0e1480791831fed088e0f6843b204507b67e781ed08ce00820f6cfcf26965d84111900f05da15dc09181ed0dca4074bb086b50296023481282370f8e1b8c81283e5200a052c80f827504ba377c69783f503ca12341f883630a9e060466c8dd3270237ba111c2c92ec2052c111820f0dca40748128ff70a8a4de2111c2c90446400214bc62d1e0d07e625588d127d9012e16e96690142006c02d8cf303650026025800919f106b63ef81ad03f109fe660846f1941074e42588491156220c17e947b03a5098e219978c84b311a4128425588ce0942107cb2f176508167c18f972d920fea0e1c3d90385054e0a99316840752243f281f987b202820e7c05f039d075e023805b03660b9405041cfad6a106a0c8c05103f105be046825082cb34840da41258b4616e4092415d8992133c38183370ef504768e895c7284904460dd803881870a7c14b4039812e0abc0619761005e0eec01c816d2f4a211c075848510be50041e1403987aa0eec0619761005e00e4b9d82af0332212c45594ff0d36074412c811d0489030e1d380390776030c1ea81272e760f2c0c88173055e0f1413f8415293e227444f88731096024413183c281870eec01c973b29fe1a6c0e883e3071503060ae82ee80d7124c24d8fe4807300e41ea80eb07760564154809702e600dc04888491106210c969884b11560f8c1038127092e124c24d83cd07860c141ee806b0182075c08b97612cc20b14ae440c18a62025c0b983cb1a3216542dc858f00524b2c3e887d30e32059413f85771fca0814a8c406b812e0c141ee8531079634640c684ad0c9209fa01cc2a9077603ac242803902de01acbb080c1021a044c1e680970122212c423888f10be030c12a825d28b65392060c06b2ec20c4c0b780c110be2204093805307c6573c0e7406b862605bc01c82a904b6044410180c1041e2184004883d00d5080e088888d111e218441f9735000e5f4a075c097000b080c07580052ec200bc122c27f053e0f0c20a835e840703ac13f82c9059903aea7980eb078504761e58d19024e096c130973b023a5392075c15900a20f140029761024e03aca728d2904c25d0402f80052ec200bc09382af2f2a212c455867881d70b2c1dd8167000a5d8401782af2f2a212c42188ab111e4b4c075818107aa3fa41bc89a32e76096c189820307ca1b8401440eb855e0b2c1dd80052ec244c40758029048a5cea165c17305950b361d383c485970abc00297612f4a212c45582cb2aed09660e883e305ed074612c83c503a250ca165d4eb04b20f14a1980052ec25e9442588ab04b65cec1f182fd03a30b1416484b8800300040e842b9800254aa15ac001220d0a960009102853b000487c4285800243f2141c001220909ee00083b884cf0004889426580020eb212fc0012221094e000913484a3000481e4241800243ca11cc00106fd0886000913e83f7000489b41f980020d420dfc001221d06d60009128833b0004893414b80023f8a092c001227103de0009122814b000489e4005874e00140ac40a3855e0672002c00b07760f0c0938053011a002c051818300760f8c0da94f3000a055c1e5809707ba0494157973b006e052c42588431092223c9698883283658a4b7080a5021a00a401586e101ee0974a7241b5800a15dca794005800a09fa0cec5a304cd03de0fc94372699028e051809681d70adc5f340a38146002c00283bb04fe0f541f180eb2e760e2c1628deb29e503ae05183d50626056400583bb07c60abc051841307aa00d4048884b118a0ed43cd88491106158c2ca876f079a176c2e2802907ba5b841e140a3812e049c00583bb0786056c002827f078a0f2c05180a5004a014c046803b0a8603dc03383e308ce008407580e7021a04cc952819d2e76052c42488830e6e073a0cec0970796064409340eb824e025c1e5831101d65cec0c8c12529fd03ae00583bb07c6025c157815b040e052c4258843118a4b4c1da83b128361e6c1bc83dd2e1a15dca8c40a3807603940ac80eb021a5ddc0938053011a00ac2a180f7000a002c1dd83cb012e09fc1e192a503fe056cb9d814b109227bc4418563288a028a002c3c50322025c73482c9012e0a7c0ca83e905fa229442292f5000a4ba20cac38d012d06460ac94f328ea025c0058d6104f60bc41e24165ae764b7c1e2415d80a20ad209ec7030aaa0c6c058413987c6060c5f7412780020f6a08ec61b0271042609d8d2a81f3006400680e281db0004234912481b3000488540c98002448205ec001223902ee000911881370004892409987ea0f8c7664093834e02b42ea953b2c3a60846d882e511ca143c194407388de3b72025c29f1a4a065a010d75920360084039927305de012c02680530d6a2efc701817b2cde0b9412795950126026462392710c5a0a9204cc6ad0d6a2efc029817b05ca093caca83351c061b9493882a50c5a30bc661865b0cba332464d84411441024e5df8249067a0d24029817b1676023401e801d0056024c3b0801d0902) (ReplayFast.packedGroup 6 0xd40b681270b8e14c403180911086211c42488cb10be220c9ed8df10952001c2c680bf031a50aa047d567024d018e159829f013615dc13340578aca051200fc5c70a62093200ec1172ac9003e1288127001e015c1238ae501b200ecad780bb0682020491c828500c603dc269834700ce056c47b80c9003a1b7c2e9819d0c821c4c2339155290a008200ec12709a6018c0078247007656bc02b8ae501ee023c0da8759036a03641a0833507ee0fa4646400f824e134c031801d001e01fc08f801f048e022423780dc823f0cd41a38a210ef6019436f87030e02509432084cb2e35037621b84d3068e1f3cc0a84cf0e26243c3608640811f0cd4510877b0e020d8200fc01f011e11c409340b18e8e1572047c00f00f60714093843700c60d1c04786df11fd023e007807b038a049c21b801f003a018c1a3807f0e8e02c42ad87132b1e10ec320407f84a2119c026401f824e134cb8c81e704a217ac03195a30bc2024c007824700ae11bc042803d1e1e007c7ac846704a5007e0a486a10c4a1172007c127048e015c007808508de134c093824700fe007cb8c8093068e003cad784cf00ae02141a081b90312134c0f9877d1e1e0b8200fc00f003d01fe007824709a60d0419a833d0692049c03f85e12e324dfa03fc459001e00740318247049e092c269855d0ab6007cb8c81e51bce037404786af00fd023e007891b011d037600787390f6e023e4c7823505710196398877a803f0d0419a833d06924dfa00ec127003e10dc1a384cd066a134c03197a7048e092c02b834100ca007401d81af0102035c2be80dd08b205bc08f808f0c821c4c3868ec10dca1f7c0a1846f0abe28b435783f724fe0abc191408f80c60074123805700760204125808f0af9047e12383410692267c4c789070571023e123843b133e4d5415c898e803b134c031801f00ca049c21b805706820cf41a483472e32021c00e864108de134cb8c83352f4e10ec4cf82b908a901960938437048e093c125805706820d1c0498ae5093e021c2f086410876267c36081b9011e020408f81f300ca0ae44c781c50e8e117208fc54f03ca155c22e82bf00fd023e007807b08ba153c0f7401f89a6015c093801f16d62ecc24f40878e261c04251401f810e134c00f9718810f091c044401f811e049c123805704a2018c1258341068e019c01d81af010e147406b857d023e007cb8d8d49266249743908462803f134cb49801f01b2056c142411f8496134c1a381bf02ba0a9431f815b2d26007a047c4d3048e015c1288063049e092c29e849f007605a4043851d01ae15f44f989df011e007c50489e5294e197c6a48fba80c7095409380670496093c123811f02ba018c2218bb301b1018e09382470886134c0dd806282bb00840fd406386820cf41a483471082018a0a2c0d901260322032c34700ca08d401e803f0289047608e93132b8e05748e894b12f3e562475c81a70ff21fcc78941a79d723c143f68f068187094412a804d024e067c2349567083a06740f6809b0aee030c133419f824e03dc371819384b2026a0c8c2610422409c151408bab22022a0b3c17b0a364c5a04fc2dd128e596c04f80a125960e1436e892a82ab48bc238414b8b4207e2004c2c90c5a002209dc799064904a63e382968213017c025809d06aa161495f83f901e902b6839809381260954056410581ee0efc1c4979f04be09746fb40ff8296579405e40ad81260944056809301d902b607f8531015a024c9ef8181020a09ec0c88239055215dc13241058dca02b6049804d012609440828469015903562988b2b01a902b60848093015a099a06ad30d08ee5122056c0ad01aa024c09d812902aa17a427e8221055e0a0c3ef837b079e067a0aac0ad0126035409d812908760a9c110828307ca0dec57d8a7f079e39648a14129827602b406a809324ba04a421d822105060f94530837b03b62bea094c13b015a03542e585311656024c2f4812904420abc141837b02ce067c0d389bf1acd035606a8ddb07a6497209dc0ad01261ad4173815509fa0a4c04986b505ce064c15a837b02ce0b24154813b1a81064e15380ad0a62024c35a82e702aa11740c9837b02ce067c0d396f50d5234ca0d3c53103b649741e78632833f14c42e58b2b06a6388c70f87f9015e389a0c9c09305090556298809303260a9c16483e5033e29dc55888b502aa118c56689db072e2aa20cfc2c907ca2ab44778ab083270ad40b382c90552279409dc181053904a63a6810f0a621d22082c0ff020a11a42bb81098126026a082c09304a103fe049804c8183563c0cf40ad824e024e0d3810f020a1754107947f03565874b568019001a02b404992a5027604240fa929b0251024e08280ff0182024a056c10501fe02b2094c0e9020a58740d585d52ab203fc0d38471099a36c2082c0ff01820234082821503590416382815881ff069c2eb96ad01fe0414aac98210356043cab08b0d03e6064ca918128832714dc238850f22a904a60d39821041e255c0c441059a3203ac07f9559294e069c2eb96ad2ac103fe0d385d72d5a4f8ca4285910faa03fc087947f0032003402f805d00b6064c082820902b104160948b0081ff175c0d38591290a5ab408788112ac207cc06b818881830414060810527c6069c36f85d5015a11c4b0e843b2d5a043c3658db10dba))) (q (ReplayFast.packedGroup 6 0xa4269800a80530654064400580720564002800b852a03aa002c029001607b4213840109a600fc04981810476112407594f300da00141cd406d8bc6124c24d84d303024f7c3da853508d60e1c0368317100e137419786e10ef1014600581ed012642c4206871507f900a60ac81d729d650cc002c09307ba002c0f680510dc20f1404b8029000a1c5414ac4970799075e00586f2816f17ec7a540638a6202da003c00700c5007e003801e8003075c000415382a60002101c2030001012e0258000839f073c00041ad835a00020e9c1d30001011e023800084c7098c000409f813e0002084c109000109fe13f80008233001c08c4215800e0852147c28f00010a4e00382c68453001c1144285800e111a141c29b000109ee003852084f3001c250423f800e08fa11bc007046d09a6000800705b50186003806084cf0c54000426586aa000212fc35900010056003801484b3001c9e04257800e18ca12ac0070c51094e246800084a3001c2a4424d800e189a125c00707ad091e003861c8483116c000423990f2000211ac5ff000102be00380ae845744340004221b042000210dd7db00010846a50800081fb03f4000420faf1a0002104d5d1000105ee0bd800083f7179400041ab835600020fcc0070b9d07d6a14800083e3553c00041efad6e00020f3d62d00010716b388000838759a400041bfabfa00020dcd3af000106d68ac8000836358d400041af929600020d3c0070b010696003955083435264000419fa70e00020cec0070a850666003853e832f001c28d4193a54a00020c2c0070905017602e800080b7016c0004171800e11720b7c2d5000105b616c800080a7014c000402b800e00aa050c0a10001027604e800082d34c5c0004167834200020b2c1a50001017e02f800082bb2f4464080691845023e000808f051d05460a884d509b62f620a8ccad09da2f5a04dc09b195a328c2758cb2829b0fd40a841459b6a00020a1c2611859044e0898000824f168425241258556306a08fc607055a36f208ec001099a06acacb411b86ea2e0a08ac001000e059a089cf3d206e011a085c001068e016c0234077800e01dc1c24105800201741f040ff988a306c6248cf50cb6499a067c0070002033c0e180a081332f745ec84df17ad023604c808d20f103de0009323262d02e605c91f881e30abc83940ed84c20f8c0cc82af1c0d03760c18bc281b3152c0ec87ce81931144063c001000e553cbc69499127a1614134402d800e171c298802c818711e485b40bf866e507205ec0070fca1e3c2ba4027804e0ac205dc93d000102d65e18bd903962f42052cbf1052a2f92051c15729b605c2039c7c7084e12ac0398efc813711bc04d959109aa32a204dc4d909be329203cc093030a12f403c84d3093e5f345f94099822e0454825407981263e84233800109a6024c574818522de044c03c809916762f0caf88375093e2fc45fe8bf309d6095a03cc001083a45bc0898093030a2ba4269809900ce204c01081ab178600f403c92752e42484c5f28bef04ba1b7436f80f0813345bc0898093030a2ba42699404811f06ac8aa408d822e0f02045c0010b8e58d4238405583fe00fcb19805480ff3d2c996942480e3171c29880930306118c070837c80ab001c2778302809b1f9c04995ab1d9633dc7128e4307ce2414480893b10621e14727880b0e4216247258e4d265e3972007c001000e06acab385c70a6210d4373802d01824552003c08d0003049c0c986e3024e064c372843b00fe00042008251009a03dc0ce80bd036a18b42128d29023a1d640f680071dda11bc00785b90b420512007c1930876013405e8007024e1b9476f81051e05001e0008401001e191a000c19f0002067421d8192800301fc02a804d017610bc05e80070302049c2f080930326000406486e50c9601340038127063206d43ac85a1011501560c98127017601c4372808f08621ad403380c30c96098406c8067009a049c08b812500aa275c99482791849023e02680bc80e3001c09381930d6a192c02681ed00765c6caca83f900e20364142967904cd018e063857d0ab9013e21b81ec809b095412c8127009a1b8c04d404d80c60134003804f2f16060424b88af2262026a031c04d000e049c0278181135e14cc0988093092e1764294852f0866042c26896ab020e00fc0f8404f809a018c12c80d9024e013c372809a809f023c0a68007092e049c2ec80c3287200ec09a84412d7a20544578a2b009d023e21d809a80c709442348127087e001c02684970bb2043c04786e300c650e437380a5026a086c05a87ba811f03240268399024e1b740ce80070362176424b809b0dc2113c0b280d880c7049c36e80c2800f0954003804c80af019c08d400784b2026c02b82590136049c03180d9000e032407b808f00ce582c07f843b01760674212862d27da234c496882b032e099c115825f04ba198c3ac86e50369023e12c809b03da09041288179055e5e9407b8261024e212c45583010dca0f940da406384b2001c120809b0192018c05e825102da028a031c0c90376049c2ec843b033a1b940da85a90f8e026456a86b12d1a13fa02bc6e3024d00d6b7581ec800f094407680070db2049a003c251024e001c37180ec800f030c09395e701ee015c1288241033a030c09380bd011e107421b80bb0226) (q (ReplayFast.packedGroup 6 0x1e608b907280b742b40128027261a00dc13d805b00f2529c06580db00be00ac104860101a901e68568025004e09ec29885c7165600dc986849b0926022c007810d00f1022e1858fe52d0d01e62e3809319d6335467381cb20e5016e98685c71ca214c40d6858a806f42b401280270b8e003c04981410306023472880e10332065ca42838519da33ac26f8ce8804f024c00283ff081e009c0c18036801f024c068800f000a0ffc2078138801f01e429880930b8e09ec59580c10116016c19b833f06860d1c26384c30206097c3918119034e5c24b37800f0c92048401587b30306037ca1240c180f214c42e38b2b04f6024c06e8197018250920cbc5310b8e162c0d5880281bb01e429885c70b16065c85687cf01ba06b60d5880504a906ae13d85310b8e162c3c782350f6a26ca06ec5c70f9e09ec2988b2b012603062318183054e043c035408b81160a9a032c0652f4e5092045c0790a6215dc06e85c716560304373808b1a8e064c0b440c184f61a4c2bb85310b8e2cac060915500be0a0c37484352a52043ca3540dd832e01e429885c7165609ec01280d1012642b419882a70aee1a4c46484b101aa060c035942501ba030417f87bb22aa1cc475b86e9086a3ac206ec27b0a62171c595833100d650942bb90ad01ba1ecc32484c1035633dc161817c835700fc18b845281bb14c446485770662171c595836906e61d9c3b8864900fe124c260954119ee0b0c06e419780f2001c01240dda15a09d4be1951d1b71007e29885c7165609ec210827e801f0a2c17240078126050413d85c70a6206ac0a38335001e017c0d681a1000e0a2c023400faace007c13a86e3001d00962988093215a014c152829b0b8e06acab3817b04f62cac02786c50232061c01d80dd0266001c0128196830f09ec2e380930306038403889b281bb0a6c13d86c52ace013c08785310b8e2cac029817b013a06ac01d8081020a2bdc9fb81f50516080c1b9802b273a114a068c07901260fd406882a504a601c45be83ef00760a72068c093004642b415180d1000a103c01380dc81a3024c03c810d03063ccc15580d1030e0dac1f797a3079e4972068c09307ea17242988f2706c6034414f42ab81260fd41b787bf053f5e8c5a34187812601e4086818304f60fd415d848f012601e401182a3021a060c13d83f5215a061c01f93490bf61b9c03f41878126060c1fa85c9057633dc161817d0926126c7f282a6821b024c1fa85c9103a394203cc10d0126008c856829f05460fd40c3905b04a60fbc1b5836300f2009c5e140798126061c82d80790dca04f609e803f19ee0b0c5f3413d81ce038c792873f027a33bc949429f8126014c1528079007605ec5be83ef053b0dac040410d853e043414e42a582220ffa14ec053054e070c85b410d8126061c82d90ad021a0a7483d83e3022e335a14ec10d215a024c0c3905b053a0ffc0139532853b024c14e410d812642b40a08005021a0a768398093030e416c14e82a4854f41741bd9096854b16bc1f18d6c821b024c086818720b600dc83d429f8126061c82d90ad053e008483d8117006f0f8c01b42a386da051a01bc093178600dc5f7429f815a056685685af0126416c0c3815917ee0a762e9814c84b30cd419982e4810b00f412c823b01090a6e0298168852f4fdc089429580a600ec04e8169050302146ea808284ef013c06341af8126178421d81af0345019e033845084eb019c226413f80ce04fa0a3c067028d010603380408283019c0a0427180ce09da136c06704e107b603382748107020c0f64085810a07b2040c08103d9022604481ec826f04dc0f64133826607b2135c26b03d9096613681ec80fb01f40f6423d888207b209ac13503d901ee03d81ec8477110c0f64215887a07b2096c12d03d905d60ba81ec807700ec0f6403d807a07b2029c05303d9042608482ec829b06ec0a6409b88de026a007d603001d007e21d801e80ab015400240d98a9e036206ac5c701a906f633d81bc82775d4c09d411f84ba047a102c1e70409057e0af823682371d3c08d40f78cda03da103c2612b7d080e1818004804f134c01340b78d4e02da08ec5010239070600281c08107014c041408580a60212040c053010107e6253803883e700141ea41d7800a0f1a0e9c05f0835071684082ad20e1009e0028067004d06d608891e4834b017c0d241af8176161429a846b039d068e21d81e7034609fc0e7810b2759069620d8585034906b60d086c504f5067e02f97930e8e106c36681a4832b17ec310416184061a5c3c8817081570064055826482bf08540d6415b82be5b3c40e933e825f10fcac540c98f8e067a048d6e903e607dc0b2812f12ae064c02e816880db05c411a868f008d00de1298b7c801742a4002800b03da00dc11e96eb248e5d2c00286e5232e494c1f485b903a500de00581ed047a081c00291d9036a17846df810527d64cf2005c207000a08f400580372f62476201bc25b00ce47649238bb30bc2113433f86830501002e12d80370556465c0ad8091183e212a002c0052e8200e41d3815929e60604005800504ce01b40e285dd2f165b3c24b863529060c2412c406d8302002c049805f000a099c087816100da059c26281af03f259bc79182ed26d2126c075406da75a132cab7802988fa05c2005c1590222002c00297408017) (ReplayFast.packedGroup 6 0xcc001800500121b9437180ad046e02cc0bc800b01da004a00bc3e904de16a4a5d91a4802703c48f391e923c2478c69487c704c2476469f8d2f00be10cc0f6821f047d002e0948be51802098494292790f8e4a0a004c0090a6a00cc34d81f9005e002c23581d10489002e01981f903820abcbd2884710be00bc0f980eb07865cec242834c8013000c087804502e10016001810f04f614c42e28b2b0089000e004801300161b8c06a82750dca001421d9567051e005c085801f017e28840708147184a2f4c130800324cd007e00b800b0dc6002400980d504ea559c1478c950dca10ec0af8ca1028a0884050809d18160b944728259003615b41a28c811442050c062927e802f002c37180090026035401982752ace0a3c64a86e50876057c6508471000a1a3c17682510a8e152c6498bf102f2005c19b80bf04ca302c00c800d0ada5ddc1ae9156802f28840b18c9d01a6320426c83e323f9004e004800b0dc61b9400281a10176004c2bb810904720adc14380bf0d5e09c4be1880e8027002c371812703ce017c00280090876043c0e78153003e0102005c039000b001437181f3000a1b8c1e680090126002c37197410dc65ee41ee400b800a1b8c049824101d6596405d400581260024019843b0026002c002806701d606940f893ad010e0a82005c00900260984005809308761b942f08bb30272057c13a81ed034630d40958c2a8027002c21d928324ce53943728bb302be088c942400b801200cc049843b07ba49e437285e1027209840af927f242a07b40928c3518561abc3f58c32801300cc21d8013012607e4371802d176610740058017249649e4915800924f9005e009805303f205ec14d843b00164fdc0ac82e5069200b437196c10492050c372820901260a3c05e809d17661784019851705e6005c4a69178806b00ec040400b83f20a6c0b78053002602740c682c50bc21b8c372809300660abc09180350a2e002c93f921524f245c48cf83e504ba02a40a7886d05f1002e00981f90a2e0a6c016843b0dc65b04049828f00a605ec05e809d1766178437280330016005e0c68051002e494c1119250802f12ac00b91a5251616849c640179dfa4a148d3801727d901469369267248e49ac3e383e50c5a3b3c0ed8da08017004c04981f9005a0a3c029817b087602f42f086e5001645dc8bc8efd22d900d6096803b030202049f581f6801745a4005920c8027004c0fc802d8dc609da009c053087600b4347857703f21b94371814502e208e404e817b04ca048c1fa9395017e5c941a582730102004c01d8143063a2502016c053006610ec01a86e5005900d608884030766461415481d6805b10ec04e815300c600b2019c03300a205d401a82a480a300cc029843b215a014404b86e504ee0274031802d01dd052eb9280bf0106022401e96a081df42cc85490b1216e052c85c40638eaa5ffc031808f08ee09fa028c03308761b8c152809300a20e7410a824102420bb40f74051a15a1b8c37082a508760142057cdfd0ad236a2019c0330dc6025a020c05f02f602ec0d0843b0b0a05c417680af01de1a8435281bf27ee157c2ad823104924e74020802a806700cc85941278bb211bc0634033812e1b9485c8261006655b485680c70eb211bc093907307d216e40aa4127806655b4063846f215a1b9421d815f217242dc04981af216207b40934033843a10ec01990b3215242dc84388190246425a10ec43b042742cc85496c9216d0826371829b04b228820e5c36f02c506b65f08bdd0fd22f7a06ad51d01aa499a0d5c3f517dd069eb2c85850ab506961e281f91a525d020cbc05d00a6528c81b836504e1064e40a91d082db00dc13a81b105361b1413d826482cb033c361827a82c7094c1fb40db9c7e159c727408580a602740b3823b02ea0a6c0878085007a036c0ff81932d3200aa0acc03b025a02020a1c10f0f6e1a8c3558603015d04e63718bb3035e09d2095c567024230a2014c17504c2179c61580930dca033c61a864b2fba10ec0a2958b0ace15ac6148c030a1a059c0a184d10d4200a2094c0e106e24b9a021c2fb16460b14021816882431614115405b8c5a09843e3805b1c0a3b3c086c36b01c1040e0b68165014102460c0809081f7094c1f681b881c3041413840db857e024c0d8816902f6011c9fb81fd01b609d401e8081052e08bc09696f881b705a4023824f013a042c0e7976f0349021601e80da809353cc0498075057e0a4c0248175010a09dc14780dd88d2037206fc6cb0179037685882a7215a42a42558e2080930a4c5d985e1012611a4858905d212e0a9c7118049209e00fc0ad90ad0b4242e436f86e704d209d2024c16300925a0c85b88750dbe231409590b881b704dc06540d782ba30d43f687f1186630c40cc82ca81ab10a492340d187c62f42065c26b01010306029829b047a00f4140809c815b08f4238408d86ca0874136408b866e040407d824d0102084c13c406d82e201b436286e880b71f1c31681290ff63c4201bc1a101761b2436282630349009e14482be804b013c0f8400f801e02b40ac90ae801f003c8568531004a009c2e3827b165600dc02d80ad022e023406b849b0926022c799842100d601d415f8cda811b003c01290ad004e02b408b9425033202340038bce811b0e14965925c80b742b4012809300b6)))) (q (q (ReplayFast.packedGroup 6 0x24c85890ad08561b9c14790a9019e01cc85c4009806e1b7413a40058006014c002809302ea002c01e81f90536002404e817b04ee025467b9435002605bc6ed82bf01b9004e002809302ea002c01d800303f2025401e8053013a5ce40048277286a059c5d9807b02f60a6c2f0810f002607dc3be87cf1dd203ecb5c825500da145c9ca82c311d1004e0028003001607e45d9807d007a56ac04a800902ea0b0c0099267023e4842009c005012605d400581f9001209dc029809d286a2ecc03d85e10026064c2ac87ce80270014005803b000607e42f0803d0586014c04e807703b6024c00987930dbe04ea009c003000a002c01e82c303f2014c04e8077012605d40048277286a33dc04a86e903860372005c00502ea024c029800b03f2178414d809d02f609dca1a80df0026005c0408105003e009401481f7104e03640364029803e000c0fc8005002e0204082829b058a0254029817b0016067404993eb06d601240dc809f1f26099c7cb8af51f3d009600b8005012605d40fc800b04ee014c04e94350bc2004c00f87cf0102041414d854d0ab20e8c036401f8006001404a81752e71005e0028053000607e404e8167012a05ec14d85e1033a05d409b812d03b2005c00f80b12e9a045200fcee90e7611ec1234017800a04b4029800303f202740ba876903b204dc009829b012605ec06f85e10016067441385630dd23ba41084013800a014c0fc809d0bc2002c0ba8193002614740ec85628027000c0fc800502ea002c00986df176617843be829b03ee02040c08373010a5a82009cded247e0202005c1f90013001411d8bb2800b000c004800b00a605ec14d810f000a08ecb0186dd008e4fdc1a48089052a5c62005c05302f60a6c002801301fa005c056847104ee05b400581528027004c00bc5c700a605ec04e829b08de052a009c29b00a605ec04e8003000a02b4238827700160a3c06f8013057a00f4045808102da4fda009c07518862f246208c4d09c2159c932400b800601d413d81190d8a51f412c93f70d32023c03282bf0bf603fa002c05300060014009810f015a0a6c11c8471013a070c11d86e9003e00b4005827b0a622cac0fa8289002e009467b8c4300662f22012c01727d600d4038400b805a00a4302801f00260014238823b009e014c04e829b015a000c1478265017e0d2c080802f00165a840128041051205c404a8a5d04862c442d1815117ee153c652404181fe310c5e4877d0067073461e402d80a6004c0bd809d000a5c94238800300a6070c11d86e9013a08e4056810f0a622cac01981f48053000c002801300a6070c238823b0dd2027411c80ad021e00a42988b2b03ea00b4019c13300e100b60018013000a11c411d802904f61a5403f8053013a14c45958239021e07d400b8cf7006500a6009800508e208ec029817b013a000c1329725020200bc016802900670b0c622402980a60274132802f004b000c67b401f80060014009805308e208ec027829b02f602740568f63003e009414782652e4a0404016802f1d9600a2017c03d03fe0932016c0530292061401e80808053000cb9280b900523be477a84db1a0d00a60148cfd09c23bc2014c4ed09aa340a012c00303861ba40bd809d08e208e4087853d0aca09eca12930d03ea0a2414680b7069e060c02a804c803f004c00280ad00a6070c2388f63009e043c00f827b023201ac0c3401f8026014c0e18161000a11c4027811d01ee08ec11c829b015a043c001801f2b56009403e91e3000600a40018ecb23c20b0c06d80f280530abc0e24025800a004c02984710006043c056829b0472007c11d817b013a5c9405f96a10101007e029809d007a07fc015824b0156032c135806f05bd004e0018009854a11a40da400583f2177c2e3805304ca14ac04e817b2e4a070c002815f0536000c23780890dd21a04004828904a2102a004c1f900a605ec2e3809d2e4a00140e182650bbe14ac2378083007a000c37480890d0200240af840b0b2a000c3cd8cf707c60892002c00903f2177c2e380050b2a004a00bc03d0195004e93f805302f602741329725017e0d2c0838101004a002c929926d22f20cac8d3400b8536043c0298295007607ec11d8279010100260fc85df23d2014c0fc81c300a6171c2ca91e10192479a002c5d903f1000e00180050bb2177401c4005800600cc21d8009001600bc00286e50dc20812005c175015a04441f94005801200141e587510e9e1d4c21d86e31f2e099c7cf8fa300b63e4a004c00b02ae000c00480ad0dc61b94002803300260f8c15797a51096212445588830602098494292792dc24682009c00b02ae000c00480ad0dc61b940198013002e2ecc20e82af00661b8cbd2884b1086211c45592d3146a010c13097c322e6468409198011fd1005e00486e50dc6000c056800b02ae060c009c0330006056c07891e923c65e94130885c801710ec00280090dca08dc00180ad0dc6004c00b801f001603c48f391e9229e47843e384971a7e1abc2b1401f802e004c0018009015a1b8c002801f22e645c452e81290051007e001815b061d005e01981730376004c00486e5000600cc00b9179092e0fd41f182af0ac61abc69a40178376002437283e90355004e0018009015a00cc21d80050dca08dc37180b302f2002c009801f250a005c93c401f8876) (q (ReplayFast.packedGroup 6 0x37ec365823680430004001801d0bce024c0ed809d003607943f38253000a0fc41b780bb001a018421f8337003e39640ba80210a521f244fb8cb680431f9c1298a6f09a211f4381870f13ee09f4be181712a8a1a940ca401d800200143f3801d012600841298025093e009c0ed81e503d20fc4115801f06de1f3c932820124c5009e0008025093e009c1d48bf300022192013c001003a024c0128027093e0084233926324de45bc2d08dd70fce094c537802906da54d2014c001012649bc129810f0fce06e41088221046e49d40f194ba804f00047684025804200143f3800304a60074012869b004e000453783f11cb20cdc1b6800b0279009e12983df0126055c0ed8e59057e02ec0508159013e0b1401390ad2162030c854402580021f9c1298a6f012600940ed81e50e5e02740508019001a03a498c936b012a063c17688e4804f4accbd240258fce094c5378025004e077c84840278002024c073931926d602543528170804b094c0f481e305a603e404e4023842208da010c023003a024c3f380cf08160074011802500021cd437f87030fce1d3c0498003019e043c004802700520844510979f0dc6083c04a828f005a1e84931926f249249d40398020805b083c5fd8cb51956327c26b924680530dd43b58089018e035464f8ca10fda3202013c001012619fc0d88a2102d20cd429d806c804b1f9c00287790eea0dd41b987e727de000cbce86e30cfe0004044800b19de0b0c052803f0311008e00087e722c2001200ec00f0039007e0009160803b00040d44017802e324464787eb190d005e00b8cd30ff2330200bc7ed0fe632fa00acc0117de1fb45ff4013826a00ec041400b800205fc857816b20b90026082810f0e9e1a0491f837301c2030413940058006002c6268005187a1fb43f987f11896310c62489a7102e11bc0044005800a003e3f383f480171f9c003c007019d00265e48c1b187e01a4044400782be1f6c12b86cb0b0e0282002c7e7012600140678c4c800b000400180930f8a001c621800b000a49bc36e87c724e9001e00180930bce11bc61f800718921fc461e81eb03c62f241158c0509f231042b69264800f000c2f3846f187e024c3f393ef247e5e7461c82311836311410697f5242a1b743e3921a800b1f1400180930b2a16b42cd800b025e4992001c35705de000600280070fce0004001801f2c061ba2002c00500720014004869304f6012a005cc43189a1fbc3f987eb189230f43768c4a8013000c15f80070fce00141fa8075000217640b28c43189a1fcc10540058002001400183a7025e027c04a804900ad001e0038001000600240ad81768013002400f80010dce001400186df2cce0254234904f0062084a004c00315be4a22003c1bb00720014000956d2c06001c85490b32172098436f819b028a0f8c617810d1915001e0018d968003001c8568023000a001c00081570016000c00490b507c6045c00790b921620644ab287a32166221447e84950dba42da004c023000a045c003800b000602541f181910dce42ca003c023000a00040ab800b000611a493498092f4a211c4248a351106081c00e92810dce4a22000c00b00120014001801301fa051c19a833306e20054003801700ea2f9c60d800104c21b7483240178012001400981410016001c055801501fa051c19c810f04ca003400d977701ea01ac0b8401580260014004800b01fa051c1b38333066a05041518003057e0b0c003821b007e5c9405580a12eee0a24b6981710a9a2502009c003002a005c01180250026086c15f402586420012009c017000a008c08b8015021e00240018013057e0b0c11c820303fe00fc0b080ab00560394071808d004a05cc05240258016002400181b10dce06f493683f504aa102a011c00920e6002400183c8802f00540058009000a000c00b8023033200945e6880d0e7a2f1c3dd826100b100960118bc300120e841488bd08047005c0058009000a2f7c23180230bbe1b9c36f847117b2157c2b181b104ea14d4090809d03a6522405f8bd70ce22f842b3809923e9008e00480cf17c2008c1fa8bd0804700243f691e8802f002400b800b0012177c3738471016a06c41488253013a394401181b2802b000c00a98091791005e1fa80d0802b0014004800b0006004cbe78be7002e30e400a86e70049005600280090006004cbe7801718722f9c00a802587ea0e8461e40158012002c5f380150bbe11c462181b1013a009462481930ac6394405f97a6804b002427b91dc802f0014004800b0006004cbe78be7002a005c2ef86e718860cbc62484f70911005e00280090016000c00997cf17ce00541fa828527de30f40678c49189a1fc48f44015801600240e381c9187a310c2ef83f4802701e4856400b8072002600f8003000a2ecc04a800b0006004c04a8049020608e40ff8093002e05c40908533000a2ecc00485e1021e017c0f3842b017606840e981b90dd24e5407a81672c620fb43808091033e5ce42518015004a158c0c9809a804b15444a040178006024c22b801700be007c2f081690856025405d86cd3012009c0e981a72cb2064c2ae973903b205f200fc00329e5005e00194f3000600145d98095001709d4234800a8027000c04a800329e600140018bb32b5611a4843800b03da42cc161811e801700145d98009216e) (ReplayFast.packedGroup 5 0x19d439985cd017e006a00fc001013a1f9c78780192f3a000c00785e7002d00660078003129a11bc0ee81e1014900563a783690371002e00580050532006400887e703fe001ca598014803300443f38007001e279c205401180161f9c12980111cb2094c3f38005053229bc5c540118fce002c0038239001e003401e803f044e004400c836f06da164c33b80d300d206b2008c001001608e4006803f00320db41b7822d0022003c00e859304c2028c0c59108803b000404e800f03c6076c78782c08033000404e8253001e043c3f3816303c6077c0dc81db00463c3c0db979d0581002e00287e700ea10ec30f861b000e0064005800d02d2011c12c872f00371f9c3bb801480331f9c0028075000e003c21d8105105a011c02980e106d6102a005c005053201d421d861b0fce002c0238b5f115e00641298a6e80331f9c0038015801e102a005c00500ea10ec08587e70c36187c02e833503fa05a401587770016108c00a400b8fce001403a8007001e0a6421d80cd00160bcc15782ff043100563508170802710ec0cb8046801f004c007907300021f9c0a64013855e0012007c7e70002024c4e187c30d4608a2002c7e7000a003c012801f004e1f9c001825314de007400785e7002a04c4049801307e23964005836f0582076c05d809d0032003400d80e900c2047421f802904c2303c93c4029860e09f2013c00f003a000c2f380050fce009a007c005005a1abc0078028805b1f9c1fa80010fce1f0c014c0290fce0074016851f000e005a016c7e7000e102a014c001003a00143f38029039600bc016852322c2005a016c001002a000c00e801300521f9c0e5802f005a0014004815d07d241cc00f80170a2a00c445786e3014d00c60008015000602ac00e801301ce03a40ab800d007e5e940b4884b058a22ac17d825b2f86472437181d4805f1f9c01740298fce00a4017c0cf005b000cab9801c8053000400287e722c21f9c010c3f50815004e11e8012802b00143f3801f000200543f3802107ea007425e818b019e000c2e68216802b00043f3802107ea12f40c580148043007400280030fce179c0108027803e009400b402381261d440114021804200143f3800304a600742f383f11cb2007c1b78025196e00040ba85e70a0a0c1c130812f06b5009604980ce80430004001825307be00740ba85e7012600143f381db03ca0fc472c801f01760274050836f001a006c1628061087e0084937924924e2098417c88a311960c9c06780af061a09f2010c003003a179c04981db013a006c0f287e704a600141f8836f01760034030843f0142007c72c81750042166c93c87a504c2))) (q (ReplayFast.packedGroup 3 0x62006c0090016001414c810f0472040c006874f002a06e41b98230801b1f9c003800f0816002c00282990fce0034a5186552ac6001414c800b001a40dc3f397be801b1f9c0ff80070012002c04e801d03c6077c0ed803f0f621242004c00f0fce002400380208013002c002829900061f9c006801103fe00241194011853201d421d8009022500363f381cb000a003401e803f02d2027400b80750876001c0858259027e004200bc10f0fce08e4003811b0023000400780170016001414c80030fce0024237823102ba22bc17a86e301ad002e001800f0fce001c008800b001a00f401f8227013a007c20580172f3a) (q (ReplayFast.packedGroup 1 0x42ba003c0011e1a0016002909d0002001414c80030fce002c004800d00ea10ec3718007032e004c0b4809d02f6041414b8231007a00fc4578f0f003a) (ReplayFast.packedGroup 0 0xc232800308d20002001c0950006001c00290b880071b9400140018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39503 : (runProg 6 (evenMask 217) (s39503,get4 s39503 0) p39503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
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
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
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
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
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
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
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
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h24 h30 h34 h38 h70 h72 h77 h88 h94 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39503 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3290 u56 56),(R (R Z6783 u34 34) u98 98),(R u1 Z3 1)⟩,⟨(R u65 Z866 65),Z4164,Z7475,(R u65 Z866 65)⟩,⟨Z1765,(R (R Z4767 u8 8) u72 72),Z1765,Z1765⟩,⟨(R u121 Z2532 121),Z5405,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z188 u72 72),Z3471,(R Z6943 u70 70),(R Z188 u72 72)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4324,(R (R Z7763 u34 34) u98 98),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u121 Z2109 121),(R (R Z4849 u8 8) u72 72),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2691 120),Z5599,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3758,(R Z7061 u77 77),(R u91 Z550 91)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z4478,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2251,Z5029,Z2251,Z2251⟩,⟨(R u121 Z2932 121),Z5840,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z710,(R (R Z4012 u8 8) u72 72),Z7283,Z710⟩,⟨(R (R Z1494 u77 77) u94 94),Z4640,(R (R Z1494 u77 77) u94 94),(R (R Z1494 u77 77) u94 94)⟩,⟨Z2418,Z5159,Z2418,Z2418⟩,⟨(R u57 Z3106 57),(R (R Z6534 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u120 Z3307 120),(R (R Z6845 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z922,Z4206,Z7553,Z922⟩,⟨Z1824,(R (R Z4787 u8 8) u72 72),Z1824,Z1824⟩,⟨(R Z2588 u98 98),Z5446,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3525,(R Z6967 u70 70),(R (R Z350 u72 72) u103 103)⟩,⟨(R u24 Z1099 24),Z4362,Z7803,(R u24 Z1099 24)⟩,⟨Z2166,(R (R Z4867 u8 8) u72 72),Z2166,Z2166⟩,⟨(R u120 Z2780 120),Z5656,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z591,Z3811,(R (R Z7132 u34 34) u98 98),Z591⟩,⟨(R Z1356 u94 94),Z4520,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2267,Z5078,Z2267,Z2267⟩,⟨(R u57 Z2949 57),Z6014,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z755,(R (R Z4048 u8 8) u72 72),(R (R (R Z7358 u34 34) u77 77) u98 98),Z755⟩,⟨(R u30 Z1512 30),Z4676,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2441,Z5186,Z2441,Z2441⟩,⟨Z3172,(R (R Z6566 u34 34) u98 98),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3359,(R Z6895 u70 70),(R (R Z87 u70 70) u98 98)⟩,⟨(R u91 Z964 91),Z4252,Z7617,(R u91 Z964 91)⟩,⟨Z1862,(R (R Z4805 u8 8) u72 72),Z1862,Z1862⟩,⟨Z2641,Z5487,Z2641,Z2641⟩⟩,⟨⟨Z482,Z3598,(R Z7004 u70 70),Z482⟩,⟨(R (R Z1146 u70 70) u94 94),Z4394,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2207,(R (R Z4888 u8 8) u72 72),Z2207,Z2207⟩,⟨(R u120 Z2833 120),Z5727,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z613,Z3863,(R Z7173 u77 77),Z613⟩,⟨(R u91 Z1387 91),Z4556,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,Z5103,Z2342,Z2342⟩,⟨(R u121 Z2981 121),(R Z6086 u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z783,Z4088,(R Z7392 u77 77),Z783⟩,⟨(R u27 Z1565 27),Z4732,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2460,Z5333,Z2460,Z2460⟩,⟨(R Z3209 u94 94),Z6706,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3417,(R (R Z6924 u70 70) u77 77),(R u65 Z129 65)⟩,⟨(R u24 Z1008 24),Z4286,(R (R Z7747 u34 34) u98 98),(R u24 Z1008 24)⟩,⟨(R u38 (R u37 Z1908 37) 38),(R (R Z4825 u8 8) u72 72),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R Z2670 u56 56),Z5535,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z504,Z3696,(R Z7024 u70 70),Z504⟩,⟨Z1194,Z4438,Z1194,Z1194⟩,⟨Z2230,Z4963,Z2230,Z2230⟩,⟨(R u120 Z2896 120),Z5771,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z676,(R (R Z3980 u8 8) u72 72),Z7211,Z676⟩,⟨(R u27 Z1404 27),Z4592,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2380 u102 102),Z5132,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3076,(R Z6282 u77 77),Z3076,Z3076⟩⟩,⟨⟨Z810,Z4130,(R (R Z7448 u34 34) u98 98),Z810⟩,⟨(R u24 Z1614 24),(R (R Z4750 u8 8) u72 72),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2476,Z5375,Z2476,Z2476⟩,⟨Z3260,Z6731,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3294,Z6802,(R u1 Z10 1)⟩,⟨Z894,Z4178,Z7493,Z894⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z4773 u8 8) u72 72),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2556,Z5416,Z2556,Z2556⟩⟩,⟨⟨(R Z192 u72 72),Z3488,(R Z6950 u70 70),(R Z192 u72 72)⟩,⟨Z1072,Z4332,(R (R Z7767 u34 34) u98 98),Z1072⟩,⟨(R Z2138 u34 34),(R (R Z4853 u8 8) u72 72),(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u101 Z2729 101),Z5606,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3763,Z7069,(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4488,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2255,Z5039,Z2255,Z2255⟩,⟨(R u121 Z2937 121),Z5850,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R (R Z4020 u8 8) u72 72),(R Z7300 u77 77),(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨(R Z1499 u77 77),Z4648,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2427,Z5164,Z2427,Z2427⟩,⟨(R u121 Z3136 121),(R (R Z6539 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3320,Z6856,(R u65 Z33 65)⟩,⟨Z926,Z4214,(R (R Z7591 u34 34) u98 98),Z926⟩,⟨Z1828,(R (R Z4791 u8 8) u72 72),Z1828,Z1828⟩,⟨(R Z2593 u98 98),Z5457,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u1 Z411 1),Z3548,(R (R (R Z6992 u34 34) u70 70) u98 98),(R u1 Z411 1)⟩,⟨(R u30 (R u24 Z1106 24) 30),Z4370,Z7818,(R u30 (R u24 Z1106 24) 30)⟩,⟨Z2170,(R (R Z4873 u8 8) u72 72),Z2170,Z2170⟩,⟨Z2788,Z5670,Z2788,Z2788⟩⟩,⟨⟨Z598,Z3822,(R (R Z7136 u34 34) u98 98),Z598⟩,⟨(R u27 Z1365 27),Z4528,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2272,Z5083,Z2272,Z2272⟩,⟨(R u57 Z2953 57),Z6026,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z760,Z4060,(R Z7364 u77 77),Z760⟩,⟨(R u30 Z1517 30),Z4690,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2445,Z5207,Z2445,Z2445⟩,⟨Z3179,Z6588,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3376,(R (R Z6901 u70 70) u77 77),(R u1 Z99 1)⟩,⟨(R u91 Z973 91),Z4260,(R (R Z7735 u34 34) u98 98),(R u91 Z973 91)⟩,⟨(R Z1866 u98 98),(R (R Z4810 u8 8) u72 72),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2646,Z5493,Z2646,Z2646⟩⟩,⟨⟨Z488,Z3620,(R Z7010 u70 70),Z488⟩,⟨(R u24 Z1152 24),Z4410,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2217,(R (R Z4895 u8 8) u72 72),Z2217,Z2217⟩,⟨(R u120 Z2839 120),Z5735,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z617,Z3874,(R Z7182 u77 77),Z617⟩,⟨(R u91 Z1391 91),Z4564,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2358,Z5109,Z2358,Z2358⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6118,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z790,Z4096,Z7405,Z790⟩,⟨(R u91 Z1580 91),(R (R Z4736 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2464,Z5339,Z2464,Z2464⟩,⟨Z3232,(R (R Z6715 u70 70) u77 77),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z161,Z3437,(R (R Z6928 u70 70) u77 77),Z161⟩,⟨Z1025,Z4294,(R (R Z7751 u34 34) u98 98),Z1025⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R Z4831 u8 8) u72 72),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2677,Z5548,Z2677,Z2677⟩⟩,⟨⟨Z509,Z3716,(R Z7028 u70 70),Z509⟩,⟨(R Z1198 u88 88),Z4446,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2234,Z4994,Z2234,Z2234⟩,⟨(R u120 (R Z2907 u88 88) 120),Z5776,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z680,(R (R Z3988 u8 8) u72 72),(R (R Z7248 u34 34) u98 98),Z680⟩,⟨(R u91 Z1424 91),Z4600,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2389,Z5138,Z2389,Z2389⟩,⟨Z3092,Z6324,Z3092,Z3092⟩⟩,⟨⟨Z819,Z4140,(R (R Z7452 u34 34) u98 98),Z819⟩,⟨(R u24 Z1626 24),(R (R Z4754 u8 8) u72 72),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2480,Z5382,Z2480,Z2480⟩,⟨Z3265,Z6749,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3299 120),Z6811,(R u65 Z21 65)⟩,⟨Z906,Z4186,(R (R Z7524 u34 34) u98 98),Z906⟩,⟨Z1811,(R (R Z4777 u8 8) u72 72),Z1811,Z1811⟩,⟨(R Z2566 u34 34),Z5421,(R Z2566 u34 34),(R Z2566 u34 34)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3508,(R Z6955 u70 70),(R (R Z268 u5 5) u8 8)⟩,⟨Z1091,Z4342,Z7775,Z1091⟩,⟨Z2147,(R (R Z4858 u8 8) u72 72),Z2147,Z2147⟩,⟨(R u101 Z2740 101),Z5633,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z576,Z3780,(R (R Z7085 u34 34) u98 98),Z576⟩,⟨Z1307,Z4502,Z1307,Z1307⟩,⟨Z2259,Z5065,Z2259,Z2259⟩,⟨(R u121 Z2941 121),Z5867,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z728,(R (R Z4028 u8 8) u72 72),(R (R (R Z7310 u34 34) u77 77) u98 98),Z728⟩,⟨(R u30 Z1504 30),Z4656,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2433 u103 103),Z5173,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3143 121),(R (R Z6548 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3337,Z6878,(R u1 Z37 1)⟩,⟨Z931,Z4226,(R (R Z7595 u34 34) u98 98),Z931⟩,⟨Z1838,(R (R Z4796 u8 8) u72 72),Z1838,Z1838⟩,⟨Z2616,Z5466,Z2616,Z2616⟩⟩,⟨⟨(R Z455 u77 77),Z3564,(R (R (R Z6996 u34 34) u70 70) u98 98),(R Z455 u77 77)⟩,⟨(R u30 (R u24 Z1110 24) 30),Z4378,Z7835,(R u30 (R u24 Z1110 24) 30)⟩,⟨Z2193,(R (R Z4878 u8 8) u72 72),Z2193,Z2193⟩,⟨Z2797,Z5710,Z2797,Z2797⟩⟩,⟨⟨Z604,Z3830,Z7153,Z604⟩,⟨(R u91 Z1378 91),Z4536,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),Z5089,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2973 121),(R (R (R Z6061 u34 34) u70 70) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z772 u77 77),Z4072,(R Z7371 u77 77),(R Z772 u77 77)⟩,⟨(R u30 Z1521 30),Z4704,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2449,Z5221,Z2449,Z2449⟩,⟨Z3195,Z6650,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3384,(R Z6910 u70 70),(R u1 Z104 1)⟩,⟨(R u91 Z982 91),Z4270,(R (R Z7739 u34 34) u98 98),(R u91 Z982 91)⟩,⟨(R Z1870 u98 98),(R (R Z4815 u8 8) u72 72),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2651,Z5506,Z2651,Z2651⟩⟩,⟨⟨Z495,Z3647,(R Z7016 u70 70),Z495⟩,⟨Z1164,Z4420,Z1164,Z1164⟩,⟨Z2222,(R (R Z4902 u8 8) u72 72),Z2222,Z2222⟩,⟨Z2850,Z5752,Z2850,Z2850⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3883,Z7194,(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1395 27),Z4572,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2365,Z5115,Z2365,Z2365⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6166,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4104,Z7416,(R Z799 u8 8)⟩,⟨(R u91 Z1590 91),(R (R Z4740 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2468,Z5350,Z2468,Z2468⟩,⟨Z3240,(R Z6722 u70 70),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3445,(R Z6932 u70 70),(R Z166 u8 8)⟩,⟨(R Z1036 u88 88),Z4308,(R (R Z7755 u34 34) u98 98),(R Z1036 u88 88)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z4838 u8 8) u72 72),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2681,Z5572,Z2681,Z2681⟩⟩,⟨⟨(R u27 Z518 27),Z3722,Z7038,(R u27 Z518 27)⟩,⟨(R u24 Z1203 24),Z4458,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2239,Z5010,Z2239,Z2239⟩,⟨(R u120 (R Z2911 u88 88) 120),Z5790,(R u120 (R Z2911 u88 88) 120),(R u120 (R Z2911 u88 88) 120)⟩⟩,⟨⟨Z684,(R (R Z3996 u8 8) u72 72),(R (R Z7252 u34 34) u98 98),Z684⟩,⟨(R u91 Z1428 91),Z4614,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z5146,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3096,(R (R Z6364 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨Z826,Z4148,Z7467,Z826⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z4758 u8 8) u72 72),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2486,Z5390,Z2486,Z2486⟩,⟨Z3271,Z6758,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3303,(R (R Z6841 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z914,Z4198,(R (R Z7528 u34 34) u98 98),Z914⟩,⟨Z1815,(R (R Z4783 u8 8) u72 72),Z1815,Z1815⟩,⟨Z2578,Z5432,Z2578,Z2578⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3517,(R Z6962 u70 70),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1095,Z4350,Z7797,Z1095⟩,⟨Z2159,(R (R Z4862 u8 8) u72 72),Z2159,Z2159⟩,⟨Z2748,Z5645,Z2748,Z2748⟩⟩,⟨⟨Z587,Z3787,(R (R Z7128 u34 34) u98 98),Z587⟩,⟨Z1348,Z4510,Z1348,Z1348⟩,⟨Z2263,Z5072,Z2263,Z2263⟩,⟨(R u121 Z2945 121),(R Z5968 u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z737,(R (R Z4040 u8 8) u72 72),(R (R (R Z7354 u34 34) u77 77) u98 98),Z737⟩,⟨(R u30 Z1508 30),Z4668,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2437,Z5178,Z2437,Z2437⟩,⟨Z3155,(R (R Z6558 u34 34) u98 98),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,(R Z6887 u70 70),(R u1 Z43 1)⟩,⟨Z935,Z4236,Z7605,Z935⟩,⟨Z1852,(R (R Z4800 u8 8) u72 72),Z1852,Z1852⟩,⟨Z2627,Z5474,Z2627,Z2627⟩⟩,⟨⟨Z475,Z3575,(R (R (R Z7000 u34 34) u70 70) u98 98),Z475⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z4386,Z7845,(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z2198,(R (R Z4883 u8 8) u72 72),Z2198,Z2198⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),Z5720,(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z609,Z3859,Z7166,Z609⟩,⟨(R u91 Z1382 91),Z4548,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),Z5095,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2977 121),(R Z6068 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z776 u77 77),Z4080,(R Z7383 u77 77),(R Z776 u77 77)⟩,⟨(R u27 Z1554 27),Z4724,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2454,Z5317,Z2454,Z2454⟩,⟨Z3205,Z6690,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3390,(R Z6916 u70 70),(R u65 Z118 65)⟩,⟨(R u24 Z1000 24),Z4278,(R (R Z7743 u34 34) u98 98),(R u24 Z1000 24)⟩,⟨(R u101 Z1902 101),(R (R Z4819 u8 8) u72 72),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2661,Z5510,Z2661,Z2661⟩⟩,⟨⟨Z499,Z3690,(R Z7020 u70 70),Z499⟩,⟨Z1188,Z4430,Z1188,Z1188⟩,⟨Z2226,Z4951,Z2226,Z2226⟩,⟨(R u120 Z2888 120),Z5763,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z672,Z3891,Z7198,Z672⟩,⟨(R u27 Z1400 27),Z4584,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2374,Z5127,Z2374,Z2374⟩,⟨Z3069,(R Z6268 u77 77),Z3069,Z3069⟩⟩,⟨⟨Z804,Z4120,(R (R Z7444 u34 34) u98 98),Z804⟩,⟨(R u91 Z1597 91),(R (R Z4744 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2472,Z5366,Z2472,Z2472⟩,⟨Z3252,(R Z6727 u70 70),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z181,Z3460,(R Z6939 u70 70),Z181⟩,⟨(R Z1041 u88 88),Z4316,(R (R Z7759 u34 34) u98 98),(R Z1041 u88 88)⟩,⟨(R u121 Z2096 121),(R (R Z4844 u8 8) u72 72),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2686 120),Z5588,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3754,Z7052,(R u91 Z541 91)⟩,⟨(R (R u24 Z1223 24) u56 56),Z4468,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2243,Z5021,Z2243,Z2243⟩,⟨(R u57 Z2926 57),Z5817,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4004 u8 8) u72 72),(R (R Z7256 u34 34) u98 98),(R u30 Z688 30)⟩,⟨Z1447,Z4626,Z1447,Z1447⟩,⟨Z2411,Z5152,Z2411,Z2411⟩,⟨Z3101,Z6434,Z3101,Z3101⟩⟩,⟨⟨Z830,Z4156,Z7471,Z830⟩,⟨(R (R Z1658 u88 88) u94 94),(R (R Z4762 u8 8) u72 72),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R u121 Z2516 121),Z5400,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3280,(R Z6772 u77 77),Z3280,Z3280⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3291,Z6787,(R u1 Z5 1)⟩,⟨(R u65 Z868 65),Z4168,Z7476,(R u65 Z868 65)⟩,⟨Z1773,(R (R Z4768 u8 8) u72 72),Z1773,Z1773⟩,⟨Z2537,Z5409,Z2537,Z2537⟩⟩,⟨⟨(R Z189 u72 72),Z3472,(R Z6945 u70 70),(R Z189 u72 72)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4326,(R (R Z7764 u34 34) u98 98),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2112,(R (R Z4850 u8 8) u72 72),Z2112,Z2112⟩,⟨(R u120 Z2692 120),Z5600,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3759,(R Z7062 u77 77),(R u91 Z554 91)⟩,⟨Z1254,Z4482,Z1254,Z1254⟩,⟨Z2252,Z5030,Z2252,Z2252⟩,⟨(R u121 Z2933 121),Z5844,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R (R Z4014 u8 8) u72 72),(R Z7294 u77 77),(R (R (R Z718 u70 70) u77 77) u94 94)⟩,⟨(R Z1495 u94 94),Z4642,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2420,Z5160,Z2420,Z2420⟩,⟨(R u57 Z3112 57),(R (R Z6536 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u120 Z3308 120),(R (R Z6846 u34 34) u98 98),(R u65 Z30 65)⟩,⟨Z923,Z4208,(R (R Z7588 u34 34) u98 98),Z923⟩,⟨Z1825,(R (R Z4788 u8 8) u72 72),Z1825,Z1825⟩,⟨(R Z2590 u98 98),Z5447,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R Z352 u103 103),Z3545,(R Z6968 u70 70),(R Z352 u103 103)⟩,⟨(R u30 Z1100 30),Z4364,Z7804,(R u30 Z1100 30)⟩,⟨(R Z2167 u98 98),(R (R Z4868 u8 8) u72 72),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u120 Z2781 120),Z5660,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z592,Z3818,(R (R Z7133 u34 34) u98 98),Z592⟩,⟨Z1357,Z4522,Z1357,Z1357⟩,⟨Z2268,Z5079,Z2268,Z2268⟩,⟨(R u57 Z2950 57),Z6016,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z757,Z4054,(R (R (R Z7359 u34 34) u77 77) u98 98),Z757⟩,⟨(R u30 Z1513 30),Z4684,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2442,Z5190,Z2442,Z2442⟩,⟨(R u30 Z3173 30),(R (R Z6568 u34 34) u98 98),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨Z88,Z3372,(R Z6896 u70 70),Z88⟩,⟨(R u91 Z967 91),Z4254,Z7629,(R u91 Z967 91)⟩,⟨Z1863,(R (R Z4806 u8 8) u72 72),Z1863,Z1863⟩,⟨Z2642,Z5488,Z2642,Z2642⟩⟩,⟨⟨Z484,Z3601,(R Z7005 u70 70),Z484⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),Z4396,(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2209,(R (R Z4889 u8 8) u72 72),Z2209,Z2209⟩,⟨(R u120 Z2834 120),Z5730,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z614,Z3864,(R Z7174 u77 77),Z614⟩,⟨(R u91 Z1388 91),Z4558,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,Z5106,Z2345,Z2345⟩,⟨(R u121 Z2982 121),(R Z6090 u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z784,Z4090,(R Z7394 u77 77),Z784⟩,⟨(R u27 Z1566 27),(R (R Z4733 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2461,Z5335,Z2461,Z2461⟩,⟨(R Z3210 u94 94),Z6710,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3425,(R (R Z6925 u70 70) u77 77),(R u65 Z130 65)⟩,⟨Z1013,Z4288,(R (R Z7748 u34 34) u98 98),Z1013⟩,⟨(R u38 (R u37 Z1909 37) 38),(R (R Z4826 u8 8) u72 72),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R Z2672 u56 56),Z5540,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z506,Z3708,(R Z7025 u70 70),Z506⟩,⟨(R Z1195 u88 88),Z4440,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2231,Z4980,Z2231,Z2231⟩,⟨(R u120 Z2897 120),Z5772,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z3982 u8 8) u72 72),(R (R Z7217 u34 34) u98 98),(R u30 Z677 30)⟩,⟨(R u91 Z1421 91),Z4594,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2381 u102 102),Z5135,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3077,(R (R Z6312 u34 34) u98 98),Z3077,Z3077⟩⟩,⟨⟨Z813,Z4132,(R (R Z7449 u34 34) u98 98),Z813⟩,⟨(R u30 (R u24 Z1620 24) 30),(R (R Z4751 u8 8) u72 72),(R u30 (R u24 Z1620 24) 30),(R u30 (R u24 Z1620 24) 30)⟩,⟨Z2477,Z5376,Z2477,Z2477⟩,⟨Z3262,(R (R Z6738 u34 34) u98 98),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3295 120),Z6803,(R u1 Z15 1)⟩,⟨Z896,Z4180,Z7498,Z896⟩,⟨Z1799,(R (R Z4774 u8 8) u72 72),Z1799,Z1799⟩,⟨(R Z2562 u34 34),Z5417,(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R Z193 u72 72),Z3489,(R Z6952 u70 70),(R Z193 u72 72)⟩,⟨Z1081,Z4334,(R (R Z7768 u34 34) u98 98),Z1081⟩,⟨Z2140,(R (R Z4854 u8 8) u72 72),Z2140,Z2140⟩,⟨(R u101 Z2732 101),Z5607,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z560,Z3764,(R (R Z7072 u34 34) u98 98),Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4492,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2256,Z5058,Z2256,Z2256⟩,⟨(R u121 Z2938 121),Z5851,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z4022 u8 8) u72 72),(R Z7301 u77 77),(R (R Z723 u70 70) u94 94)⟩,⟨(R u30 Z1501 30),Z4650,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2429 u103 103),Z5165,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3137 121),(R (R Z6540 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3326,Z6869,(R u65 Z34 65)⟩,⟨Z927,Z4218,(R (R Z7592 u34 34) u98 98),Z927⟩,⟨Z1835,(R (R Z4792 u8 8) u72 72),Z1835,Z1835⟩,⟨Z2594,Z5461,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z434 65),Z3550,(R (R (R Z6993 u34 34) u70 70) u98 98),(R u65 Z434 65)⟩,⟨(R u24 Z1107 24),Z4372,Z7822,(R u24 Z1107 24)⟩,⟨Z2175,(R (R Z4874 u8 8) u72 72),Z2175,Z2175⟩,⟨(R u120 Z2790 120),Z5679,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z600,Z3823,Z7147,Z600⟩,⟨(R u27 Z1371 27),Z4530,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2273,Z5085,Z2273,Z2273⟩,⟨(R u57 Z2954 57),(R Z6030 u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z768,Z4066,(R Z7366 u77 77),Z768⟩,⟨(R u30 Z1518 30),Z4692,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2446,Z5211,Z2446,Z2446⟩,⟨Z3186,Z6598,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3378,(R Z6902 u70 70),(R u1 Z100 1)⟩,⟨(R u91 Z977 91),Z4262,(R (R Z7736 u34 34) u98 98),(R u91 Z977 91)⟩,⟨(R Z1867 u98 98),(R (R Z4811 u8 8) u72 72),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2647,Z5496,Z2647,Z2647⟩⟩,⟨⟨Z489,Z3642,(R Z7011 u70 70),Z489⟩,⟨(R u24 Z1155 24),Z4412,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2219,(R (R Z4896 u8 8) u72 72),Z2219,Z2219⟩,⟨(R u120 Z2841 120),Z5736,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z621,Z3875,(R Z7183 u77 77),Z621⟩,⟨(R u91 Z1392 91),Z4566,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2359,Z5112,Z2359,Z2359⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6130 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z793,Z4098,Z7408,Z793⟩,⟨(R u91 Z1584 91),(R (R Z4737 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2465,Z5340,Z2465,Z2465⟩,⟨Z3233,(R Z6717 u70 70),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3439,(R (R Z6929 u70 70) u77 77),(R Z162 u8 8)⟩,⟨Z1029,Z4296,(R (R Z7752 u34 34) u98 98),Z1029⟩,⟨Z2011,(R (R Z4833 u8 8) u72 72),Z2011,Z2011⟩,⟨(R u120 Z2678 120),Z5552,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z510,Z3718,(R Z7029 u70 70),Z510⟩,⟨(R Z1199 u88 88),Z4448,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2235,Z4995,Z2235,Z2235⟩,⟨(R u120 (R Z2908 u88 88) 120),Z5778,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R u30 Z681 30),(R (R Z3990 u8 8) u72 72),(R (R Z7249 u34 34) u98 98),(R u30 Z681 30)⟩,⟨(R u91 Z1425 91),Z4602,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2392,Z5139,Z2392,Z2392⟩,⟨Z3093,Z6334,Z3093,Z3093⟩⟩,⟨⟨Z822,Z4142,Z7454,Z822⟩,⟨Z1642,(R (R Z4755 u8 8) u72 72),Z1642,Z1642⟩,⟨Z2481,Z5383,Z2481,Z2481⟩,⟨Z3267,Z6750,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3300,Z6814,(R u65 Z22 65)⟩,⟨Z910,Z4188,(R (R Z7525 u34 34) u98 98),Z910⟩,⟨(R Z1812 u103 103),(R (R Z4779 u8 8) u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2567 u34 34),Z5426,(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨Z300,Z3509,(R Z6956 u70 70),Z300⟩,⟨Z1092,Z4344,Z7782,Z1092⟩,⟨Z2150,(R (R Z4859 u8 8) u72 72),Z2150,Z2150⟩,⟨(R u101 Z2742 101),Z5636,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z578,Z3783,(R (R Z7097 u34 34) u98 98),Z578⟩,⟨(R u30 Z1324 30),Z4504,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2260,Z5066,Z2260,Z2260⟩,⟨(R u121 Z2942 121),Z5868,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z731,(R (R Z4030 u8 8) u72 72),(R Z7324 u77 77),Z731⟩,⟨(R u30 Z1505 30),Z4662,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2434 u103 103),Z5175,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3144 121),(R (R Z6552 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,(R Z6884 u70 70),(R u1 Z38 1)⟩,⟨Z932,Z4228,(R (R Z7596 u34 34) u98 98),Z932⟩,⟨Z1849,(R (R Z4797 u8 8) u72 72),Z1849,Z1849⟩,⟨Z2618,Z5467,Z2618,Z2618⟩⟩,⟨⟨Z459,Z3569,(R (R (R Z6997 u34 34) u70 70) u98 98),Z459⟩,⟨(R u24 Z1111 24),Z4380,Z7836,(R u24 Z1111 24)⟩,⟨Z2194,(R (R Z4880 u8 8) u72 72),Z2194,Z2194⟩,⟨(R Z2804 u102 102),Z5711,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z605,Z3840,Z7157,Z605⟩,⟨(R u91 Z1379 91),Z4542,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),Z5090,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2974 121),(R (R (R Z6062 u34 34) u70 70) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z773 u77 77),Z4074,(R Z7377 u77 77),(R Z773 u77 77)⟩,⟨(R u30 Z1524 30),Z4706,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2451,Z5261,Z2451,Z2451⟩,⟨Z3196,Z6656,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3385,(R Z6911 u70 70),(R u65 Z115 65)⟩,⟨Z985,Z4272,(R (R Z7740 u34 34) u98 98),Z985⟩,⟨(R u101 Z1898 101),(R (R Z4816 u8 8) u72 72),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2655,Z5507,Z2655,Z2655⟩⟩,⟨⟨Z496,Z3649,(R Z7017 u70 70),Z496⟩,⟨Z1167,Z4422,Z1167,Z1167⟩,⟨Z2223,(R (R Z4903 u8 8) u72 72),Z2223,Z2223⟩,⟨(R Z2858 u103 103),Z5754,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3885,Z7195,(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1396 27),Z4578,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2367,Z5116,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6204,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4112,Z7418,(R Z801 u8 8)⟩,⟨(R u91 Z1591 91),(R (R Z4741 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2469,Z5351,Z2469,Z2469⟩,⟨Z3245,(R Z6724 u70 70),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3446,(R (R (R Z6936 u34 34) u70 70) u98 98),(R Z167 u8 8)⟩,⟨(R Z1037 u88 88),Z4310,(R (R Z7756 u34 34) u98 98),(R Z1037 u88 88)⟩,⟨Z2064,(R (R Z4839 u8 8) u72 72),Z2064,Z2064⟩,⟨Z2683,Z5574,Z2683,Z2683⟩⟩,⟨⟨(R u27 Z522 27),Z3727,(R (R Z7043 u34 34) u98 98),(R u27 Z522 27)⟩,⟨(R u24 Z1206 24),Z4460,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2240,Z5013,Z2240,Z2240⟩,⟨(R u57 Z2916 57),Z5793,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u30 Z685 30),(R (R Z3998 u8 8) u72 72),(R (R Z7253 u34 34) u98 98),(R u30 Z685 30)⟩,⟨(R u91 Z1429 91),Z4618,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2406 u39 39) u45 45),Z5147,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3097,Z6390,Z3097,Z3097⟩⟩,⟨⟨(R Z827 u72 72),Z4150,Z7468,(R Z827 u72 72)⟩,⟨(R Z1655 u94 94),(R (R Z4759 u8 8) u72 72),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2487,Z5394,Z2487,Z2487⟩,⟨Z3274,Z6759,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z3304 120),(R (R Z6842 u34 34) u98 98),(R u65 Z26 65)⟩,⟨Z918,Z4200,(R (R Z7529 u34 34) u98 98),Z918⟩,⟨(R Z1817 u103 103),(R (R Z4784 u8 8) u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2580,Z5438,Z2580,Z2580⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3519,(R Z6964 u70 70),(R (R Z326 u5 5) u39 39)⟩,⟨(R u24 Z1096 24),Z4352,Z7798,(R u24 Z1096 24)⟩,⟨Z2162,(R (R Z4863 u8 8) u72 72),Z2162,Z2162⟩,⟨Z2753,Z5646,Z2753,Z2753⟩⟩,⟨⟨Z588,Z3789,(R (R Z7129 u34 34) u98 98),Z588⟩,⟨Z1353,Z4514,Z1353,Z1353⟩,⟨Z2264,Z5073,Z2264,Z2264⟩,⟨Z2946,Z5974,Z2946,Z2946⟩⟩,⟨⟨Z739,(R (R Z4042 u8 8) u72 72),(R (R (R Z7355 u34 34) u77 77) u98 98),Z739⟩,⟨(R u30 Z1509 30),Z4670,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2438,Z5180,Z2438,Z2438⟩,⟨Z3158,(R (R Z6560 u34 34) u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,(R Z6888 u70 70),(R u65 Z63 65)⟩,⟨(R u27 Z941 27),Z4246,Z7607,(R u27 Z941 27)⟩,⟨Z1853,(R (R Z4801 u8 8) u72 72),Z1853,Z1853⟩,⟨Z2630,Z5478,Z2630,Z2630⟩⟩,⟨⟨Z478,Z3578,(R Z7001 u70 70),Z478⟩,⟨(R (R Z1143 u88 88) u94 94),Z4388,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2201,(R (R Z4884 u8 8) u72 72),Z2201,Z2201⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),Z5722,(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z610,Z3860,Z7169,Z610⟩,⟨(R u91 Z1383 91),Z4550,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2325 u77 77),Z5099,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 Z2978 121),(R Z6070 u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z777,Z4082,(R Z7385 u77 77),Z777⟩,⟨(R u27 Z1559 27),Z4726,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2455,Z5320,Z2455,Z2455⟩,⟨(R Z3206 u94 94),Z6698,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3412,(R (R Z6917 u70 70) u77 77),(R u65 Z125 65)⟩,⟨(R u24 Z1001 24),Z4280,(R (R Z7744 u34 34) u98 98),(R u24 Z1001 24)⟩,⟨(R u101 Z1903 101),(R (R Z4820 u8 8) u72 72),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2662,Z5519,Z2662,Z2662⟩⟩,⟨⟨Z500,Z3691,(R Z7021 u70 70),Z500⟩,⟨Z1189,Z4432,Z1189,Z1189⟩,⟨Z2227,Z4954,Z2227,Z2227⟩,⟨(R u120 Z2890 120),Z5765,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z673,(R (R Z3974 u8 8) u72 72),(R (R Z7205 u34 34) u98 98),Z673⟩,⟨(R u27 Z1401 27),Z4586,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2376 u102 102),Z5128,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3073,(R Z6272 u77 77),Z3073,Z3073⟩⟩,⟨⟨Z806,Z4122,(R (R Z7445 u34 34) u98 98),Z806⟩,⟨(R u91 Z1598 91),(R (R Z4745 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2473,Z5370,Z2473,Z2473⟩,⟨Z3257,(R Z6728 u70 70),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z182,Z3463,(R Z6940 u70 70),Z182⟩,⟨Z1042,Z4318,(R (R Z7760 u34 34) u98 98),Z1042⟩,⟨(R u121 Z2100 121),(R (R Z4846 u8 8) u72 72),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2687,Z5591,Z2687,Z2687⟩⟩,⟨⟨(R u91 Z544 91),Z3755,(R Z7053 u77 77),(R u91 Z544 91)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z4470,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨Z2245,Z5022,Z2245,Z2245⟩,⟨(R u57 Z2929 57),Z5820,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z689,(R (R Z4006 u8 8) u72 72),Z7265,Z689⟩,⟨(R u30 Z1455 30),Z4628,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2412,Z5154,Z2412,Z2412⟩,⟨Z3102,Z6438,Z3102,Z3102⟩⟩,⟨⟨(R u1 Z836 1),Z4158,Z7472,(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4763 u8 8) u72 72),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2519 121),Z5401,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3283,(R Z6773 u77 77),Z3283,Z3283⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z3292 120),(R (R Z6796 u34 34) u98 98),(R u1 Z6 1)⟩,⟨(R u65 Z875 65),Z4170,Z7485,(R u65 Z875 65)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z4769 u8 8) u72 72),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2541,Z5411,Z2541,Z2541⟩⟩,⟨⟨(R Z190 u72 72),Z3473,(R Z6946 u70 70),(R Z190 u72 72)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4328,(R (R Z7765 u34 34) u98 98),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2117,(R (R Z4851 u8 8) u72 72),Z2117,Z2117⟩,⟨Z2693,Z5601,Z2693,Z2693⟩⟩,⟨⟨(R u91 Z555 91),Z3760,(R Z7066 u77 77),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4484,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2253,Z5033,Z2253,Z2253⟩,⟨(R u121 Z2934 121),Z5845,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u77 77),(R (R Z4016 u8 8) u72 72),(R (R (R Z7297 u34 34) u77 77) u98 98),(R (R Z719 u70 70) u77 77)⟩,⟨(R (R Z1496 u77 77) u94 94),Z4644,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2421,Z5162,Z2421,Z2421⟩,⟨(R u57 Z3118 57),(R (R Z6537 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z3310 120),(R (R Z6847 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z924,Z4210,(R (R Z7589 u34 34) u98 98),Z924⟩,⟨Z1826,(R (R Z4789 u8 8) u72 72),Z1826,Z1826⟩,⟨(R Z2591 u98 98),Z5448,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z406,Z3546,(R Z6969 u70 70),Z406⟩,⟨Z1101,Z4366,Z7807,Z1101⟩,⟨(R Z2168 u98 98),(R (R Z4869 u8 8) u72 72),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 Z2783 120),Z5661,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z593,Z3820,(R (R Z7134 u34 34) u98 98),Z593⟩,⟨(R Z1358 u94 94),Z4524,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2269,Z5081,Z2269,Z2269⟩,⟨(R u57 Z2951 57),Z6018,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z758,Z4056,(R (R (R Z7360 u34 34) u77 77) u98 98),Z758⟩,⟨(R u30 Z1515 30),Z4686,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2443,Z5191,Z2443,Z2443⟩,⟨(R u30 Z3174 30),Z6570,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3373,(R Z6897 u70 70),(R u1 Z89 1)⟩,⟨(R u91 Z970 91),Z4256,(R (R Z7733 u34 34) u98 98),(R u91 Z970 91)⟩,⟨Z1864,(R (R Z4807 u8 8) u72 72),Z1864,Z1864⟩,⟨Z2644,Z5489,Z2644,Z2644⟩⟩,⟨⟨Z485,Z3603,(R Z7008 u70 70),Z485⟩,⟨Z1148,Z4400,Z1148,Z1148⟩,⟨Z2211,(R (R Z4891 u8 8) u72 72),Z2211,Z2211⟩,⟨(R u120 Z2836 120),Z5731,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z615,Z3866,(R (R (R Z7178 u34 34) u77 77) u98 98),Z615⟩,⟨(R u91 Z1389 91),Z4560,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,Z5107,Z2348,Z2348⟩,⟨Z2998,(R Z6092 u70 70),Z2998,Z2998⟩⟩,⟨⟨Z787,Z4092,Z7398,Z787⟩,⟨(R u27 Z1571 27),(R (R Z4734 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2462,Z5337,Z2462,Z2462⟩,⟨Z3211,(R Z6713 u70 70),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z139,Z3432,(R (R Z6926 u70 70) u77 77),Z139⟩,⟨Z1018,Z4290,(R (R Z7749 u34 34) u98 98),Z1018⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z4827 u8 8) u72 72),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u120 Z2674 120),Z5545,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z507,Z3710,(R Z7026 u70 70),Z507⟩,⟨(R Z1196 u88 88),Z4442,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2232,Z4986,Z2232,Z2232⟩,⟨(R u120 Z2899 120),Z5773,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z678,(R (R Z3984 u8 8) u72 72),Z7219,Z678⟩,⟨(R u91 Z1422 91),Z4596,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z5136,Z2382,Z2382⟩,⟨Z3090,Z6316,Z3090,Z3090⟩⟩,⟨⟨Z815,Z4134,(R (R Z7450 u34 34) u98 98),Z815⟩,⟨(R u30 (R u24 Z1621 24) 30),(R (R Z4752 u8 8) u72 72),(R u30 (R u24 Z1621 24) 30),(R u30 (R u24 Z1621 24) 30)⟩,⟨Z2478,Z5377,Z2478,Z2478⟩,⟨Z3263,Z6744,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3297,Z6805,(R u65 Z19 65)⟩,⟨Z898,Z4182,(R (R Z7522 u34 34) u98 98),Z898⟩,⟨Z1800,(R (R Z4775 u8 8) u72 72),Z1800,Z1800⟩,⟨Z2563,Z5419,Z2563,Z2563⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3493,(R Z6953 u70 70),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1083,Z4338,Z7770,Z1083⟩,⟨(R Z2141 u34 34),(R (R Z4856 u8 8) u72 72),(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u101 Z2734 101),Z5612,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z565,Z3775,Z7075,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4494,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2257,Z5059,Z2257,Z2257⟩,⟨(R u121 Z2939 121),Z5852,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z724,(R (R Z4024 u8 8) u72 72),(R Z7302 u77 77),Z724⟩,⟨(R u30 Z1502 30),Z4652,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2430 u103 103),Z5171,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3138 121),(R (R Z6542 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z35,Z3331,Z6870,Z35⟩,⟨Z929,Z4222,(R (R Z7593 u34 34) u98 98),Z929⟩,⟨Z1836,(R (R Z4793 u8 8) u72 72),Z1836,Z1836⟩,⟨Z2600,Z5462,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z441 65),Z3551,(R (R (R Z6994 u34 34) u70 70) u98 98),(R u65 Z441 65)⟩,⟨(R u24 Z1108 24),Z4374,Z7824,(R u24 Z1108 24)⟩,⟨Z2188,(R (R Z4876 u8 8) u72 72),Z2188,Z2188⟩,⟨(R u120 Z2792 120),Z5691,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z602,Z3824,Z7150,Z602⟩,⟨(R u27 Z1372 27),Z4532,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2274,Z5086,Z2274,Z2274⟩,⟨(R u57 Z2955 57),(R (R Z6038 u70 70) u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z770,Z4068,(R Z7367 u77 77),Z770⟩,⟨(R u30 Z1519 30),Z4700,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2447,Z5214,Z2447,Z2447⟩,⟨Z3187,Z6624,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3380,(R Z6903 u70 70),(R u1 Z101 1)⟩,⟨(R u91 Z979 91),Z4264,(R (R Z7737 u34 34) u98 98),(R u91 Z979 91)⟩,⟨(R Z1868 u98 98),(R (R Z4812 u8 8) u72 72),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2649,Z5497,Z2649,Z2649⟩⟩,⟨⟨Z491,Z3644,(R Z7014 u70 70),Z491⟩,⟨(R u24 Z1158 24),Z4414,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2220,(R (R Z4897 u8 8) u72 72),Z2220,Z2220⟩,⟨Z2845,Z5737,Z2845,Z2845⟩⟩,⟨⟨(R Z639 u5 5),Z3880,(R Z7187 u77 77),(R Z639 u5 5)⟩,⟨(R u91 Z1393 91),Z4568,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2361,Z5113,Z2361,Z2361⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6158,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z796,Z4100,(R (R Z7413 u34 34) u98 98),Z796⟩,⟨(R u91 Z1585 91),(R (R Z4738 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2466,Z5341,Z2466,Z2466⟩,⟨Z3234,(R Z6718 u70 70),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3441,(R (R Z6930 u70 70) u77 77),(R Z163 u8 8)⟩,⟨Z1031,Z4304,(R (R Z7753 u34 34) u98 98),Z1031⟩,⟨(R (R (R Z2036 u8 8) u39 39) u56 56),(R (R Z4836 u8 8) u72 72),(R (R (R Z2036 u8 8) u39 39) u56 56),(R (R (R Z2036 u8 8) u39 39) u56 56)⟩,⟨(R u120 Z2679 120),Z5558,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z511,Z3719,(R Z7030 u70 70),Z511⟩,⟨Z1200,Z4450,Z1200,Z1200⟩,⟨Z2236,Z4999,Z2236,Z2236⟩,⟨(R u120 (R Z2909 u88 88) 120),Z5780,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨Z682,(R (R Z3992 u8 8) u72 72),(R (R Z7250 u34 34) u98 98),Z682⟩,⟨(R u91 Z1426 91),Z4604,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2401,Z5141,Z2401,Z2401⟩,⟨Z3094,Z6338,Z3094,Z3094⟩⟩,⟨⟨(R Z824 u72 72),Z4144,Z7457,(R Z824 u72 72)⟩,⟨Z1651,(R (R Z4756 u8 8) u72 72),Z1651,Z1651⟩,⟨Z2482,Z5387,Z2482,Z2482⟩,⟨Z3268,(R (R Z6754 u34 34) u98 98),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3301 120),(R (R Z6839 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z911,Z4190,(R (R Z7526 u34 34) u98 98),Z911⟩,⟨(R Z1813 u103 103),(R (R Z4781 u8 8) u72 72),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2568,Z5428,Z2568,Z2568⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3512,(R Z6958 u70 70),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1093,Z4346,Z7783,Z1093⟩,⟨Z2155,(R (R Z4860 u8 8) u72 72),Z2155,Z2155⟩,⟨(R u101 Z2745 101),Z5638,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z580,Z3784,Z7099,Z580⟩,⟨Z1331,Z4506,Z1331,Z1331⟩,⟨Z2261,Z5067,Z2261,Z2261⟩,⟨(R u121 Z2943 121),(R Z5954 u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z733,(R (R Z4032 u8 8) u72 72),(R Z7325 u77 77),Z733⟩,⟨(R u30 Z1506 30),Z4664,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2435,Z5176,Z2435,Z2435⟩,⟨(R u121 Z3149 121),(R (R Z6554 u34 34) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3341,(R (R Z6885 u70 70) u77 77),(R u1 Z40 1)⟩,⟨Z933,Z4230,Z7599,Z933⟩,⟨Z1850,(R (R Z4798 u8 8) u72 72),Z1850,Z1850⟩,⟨Z2623,Z5470,Z2623,Z2623⟩⟩,⟨⟨Z471,Z3570,(R (R (R Z6998 u34 34) u70 70) u98 98),Z471⟩,⟨(R u30 Z1112 30),Z4382,Z7839,(R u30 Z1112 30)⟩,⟨Z2195,(R (R Z4881 u8 8) u72 72),Z2195,Z2195⟩,⟨Z2806,Z5714,Z2806,Z2806⟩⟩,⟨⟨Z606,Z3854,Z7159,Z606⟩,⟨(R u91 Z1380 91),Z4544,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),Z5091,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2975 121),(R (R (R Z6063 u34 34) u70 70) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z774 u77 77),Z4076,(R Z7378 u77 77),(R Z774 u77 77)⟩,⟨(R u30 Z1526 30),Z4708,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2452,Z5297,Z2452,Z2452⟩,⟨Z3198,Z6664,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3386,(R Z6913 u70 70),(R u65 Z116 65)⟩,⟨Z989,Z4274,(R (R Z7741 u34 34) u98 98),Z989⟩,⟨(R u101 Z1899 101),(R (R Z4817 u8 8) u72 72),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2656,Z5508,Z2656,Z2656⟩⟩,⟨⟨Z497,Z3651,(R Z7018 u70 70),Z497⟩,⟨Z1186,Z4426,Z1186,Z1186⟩,⟨Z2224,Z4909,Z2224,Z2224⟩,⟨(R u120 Z2886 120),Z5760,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3887,Z7196,(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1397 27),Z4580,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2368,Z5117,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6244 u77 77),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4114,Z7419,(R Z802 u8 8)⟩,⟨(R u91 Z1592 91),(R (R Z4742 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2470,Z5352,Z2470,Z2470⟩,⟨Z3247,(R Z6725 u70 70),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z175,Z3447,(R Z6937 u70 70),Z175⟩,⟨(R Z1038 u88 88),Z4312,(R (R Z7757 u34 34) u98 98),(R Z1038 u88 88)⟩,⟨(R u57 Z2067 57),(R (R Z4840 u8 8) u72 72),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2684 120),Z5578,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3750,Z7045,(R u27 Z531 27)⟩,⟨(R u24 Z1212 24),Z4462,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2241,Z5014,Z2241,Z2241⟩,⟨(R u57 Z2917 57),Z5796,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z686,(R (R Z4000 u8 8) u72 72),(R (R Z7254 u34 34) u98 98),Z686⟩,⟨(R u91 Z1430 91),Z4622,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2407 u39 39),Z5150,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3099,Z6420,Z3099,Z3099⟩⟩,⟨⟨(R Z828 u72 72),Z4152,Z7469,(R Z828 u72 72)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z4760 u8 8) u72 72),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2488,Z5397,Z2488,Z2488⟩,⟨Z3276,Z6760,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z3305 120),(R (R Z6843 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z920,Z4202,(R (R Z7530 u34 34) u98 98),Z920⟩,⟨Z1818,(R (R Z4785 u8 8) u72 72),Z1818,Z1818⟩,⟨Z2582,Z5441,Z2582,Z2582⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3522,(R Z6965 u70 70),(R (R Z348 u72 72) u103 103)⟩,⟨(R u30 (R u24 Z1097 24) 30),Z4358,Z7799,(R u30 (R u24 Z1097 24) 30)⟩,⟨(R Z2164 u98 98),(R (R Z4865 u8 8) u72 72),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z2771,Z5654,Z2771,Z2771⟩⟩,⟨⟨Z589,Z3799,(R (R Z7130 u34 34) u98 98),Z589⟩,⟨(R Z1354 u94 94),Z4516,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2265,Z5074,Z2265,Z2265⟩,⟨(R u57 Z2947 57),(R (R Z5990 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z747,(R (R Z4044 u8 8) u72 72),(R (R (R Z7356 u34 34) u77 77) u98 98),Z747⟩,⟨(R u30 Z1510 30),Z4672,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2439,Z5182,Z2439,Z2439⟩,⟨(R u30 Z3162 30),(R (R Z6562 u34 34) u98 98),(R u30 Z3162 30),(R u30 Z3162 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,(R (R (R Z6891 u34 34) u70 70) u98 98),(R u65 Z64 65)⟩,⟨(R u27 Z945 27),Z4248,Z7614,(R u27 Z945 27)⟩,⟨Z1854,(R (R Z4802 u8 8) u72 72),Z1854,Z1854⟩,⟨Z2632,Z5481,Z2632,Z2632⟩⟩,⟨⟨Z480,Z3579,(R Z7002 u70 70),Z480⟩,⟨(R (R Z1144 u70 70) u88 88),Z4390,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2203,(R (R Z4886 u8 8) u72 72),Z2203,Z2203⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),Z5723,(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z611,Z3861,Z7171,Z611⟩,⟨(R u91 Z1384 91),Z4552,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,Z5100,Z2329,Z2329⟩,⟨(R u121 Z2979 121),(R Z6080 u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z778,Z4084,(R Z7387 u77 77),Z778⟩,⟨(R u27 Z1560 27),Z4728,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2458,Z5321,Z2458,Z2458⟩,⟨(R Z3207 u94 94),Z6702,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,(R (R (R (R Z6922 u34 34) u70 70) u77 77) u98 98),(R u65 Z126 65)⟩,⟨(R u24 Z1002 24),Z4282,(R (R Z7745 u34 34) u98 98),(R u24 Z1002 24)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z4823 u8 8) u72 72),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2663,Z5521,Z2663,Z2663⟩⟩,⟨⟨Z501,Z3692,(R Z7022 u70 70),Z501⟩,⟨Z1190,Z4434,Z1190,Z1190⟩,⟨Z2228,Z4957,Z2228,Z2228⟩,⟨(R u120 Z2891 120),Z5767,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u30 Z674 30),(R (R Z3976 u8 8) u72 72),Z7209,(R u30 Z674 30)⟩,⟨(R u27 Z1402 27),Z4588,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2377 u102 102),Z5129,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3074,(R Z6276 u77 77),Z3074,Z3074⟩⟩,⟨⟨Z807,Z4124,(R (R Z7446 u34 34) u98 98),Z807⟩,⟨Z1603,(R (R Z4748 u8 8) u72 72),Z1603,Z1603⟩,⟨Z2474,Z5371,Z2474,Z2474⟩,⟨Z3258,(R Z6729 u70 70),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z183,Z3469,(R Z6941 u70 70),Z183⟩,⟨Z1044,Z4320,(R (R Z7761 u34 34) u98 98),Z1044⟩,⟨(R u121 Z2102 121),(R (R Z4847 u8 8) u72 72),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2688,Z5596,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z546 91),Z3756,(R (R (R Z7058 u34 34) u77 77) u98 98),(R u91 Z546 91)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z4472,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2248,Z5023,Z2248,Z2248⟩,⟨(R u121 Z2930 121),Z5822,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4008 u8 8) u72 72),Z7279,(R u30 Z690 30)⟩,⟨Z1461,Z4630,Z1461,Z1461⟩,⟨Z2414,Z5155,Z2414,Z2414⟩,⟨Z3103,Z6442,Z3103,Z3103⟩⟩,⟨⟨(R u65 Z859 65),Z4160,Z7473,(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4765 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2525 121),Z5402,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3288 u56 56),(R Z6774 u77 77),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3293,Z6798,(R u1 Z9 1)⟩,⟨Z883,Z4172,(R (R Z7491 u34 34) u98 98),Z883⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z4772 u8 8) u72 72),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2554,Z5415,Z2554,Z2554⟩⟩,⟨⟨Z191,Z3475,(R (R (R Z6949 u34 34) u70 70) u98 98),Z191⟩,⟨Z1070,Z4330,(R (R Z7766 u34 34) u98 98),Z1070⟩,⟨Z2130,(R (R Z4852 u8 8) u72 72),Z2130,Z2130⟩,⟨Z2697,Z5605,Z2697,Z2697⟩⟩,⟨⟨(R u91 Z557 91),Z3762,(R Z7067 u77 77),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4486,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2254,Z5036,Z2254,Z2254⟩,⟨(R u121 Z2935 121),Z5846,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R (R Z4018 u8 8) u72 72),(R Z7299 u77 77),(R (R (R Z721 u70 70) u77 77) u94 94)⟩,⟨(R (R Z1498 u77 77) u94 94),Z4646,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2424,Z5163,Z2424,Z2424⟩,⟨(R u121 Z3132 121),(R (R Z6538 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3313,Z6852,(R u65 Z32 65)⟩,⟨Z925,Z4212,(R (R Z7590 u34 34) u98 98),Z925⟩,⟨Z1827,(R (R Z4790 u8 8) u72 72),Z1827,Z1827⟩,⟨(R Z2592 u98 98),Z5452,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u1 Z408 1),Z3547,(R Z6970 u70 70),(R u1 Z408 1)⟩,⟨(R u30 Z1103 30),Z4368,Z7811,(R u30 Z1103 30)⟩,⟨(R Z2169 u98 98),(R (R Z4870 u8 8) u72 72),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z2784,Z5662,Z2784,Z2784⟩⟩,⟨⟨Z596,Z3821,(R (R Z7135 u34 34) u98 98),Z596⟩,⟨(R u27 Z1364 27),Z4526,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2271,Z5082,Z2271,Z2271⟩,⟨(R u57 Z2952 57),Z6022,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z759,Z4058,(R (R (R Z7361 u34 34) u77 77) u98 98),Z759⟩,⟨(R u30 Z1516 30),Z4688,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2444,Z5192,Z2444,Z2444⟩,⟨(R u30 Z3178 30),Z6572,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3375,(R Z6900 u70 70),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z4258,(R (R Z7734 u34 34) u98 98),(R u91 Z971 91)⟩,⟨(R Z1865 u98 98),(R (R Z4808 u8 8) u72 72),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2645,Z5491,Z2645,Z2645⟩⟩,⟨⟨Z486,Z3613,(R Z7009 u70 70),Z486⟩,⟨(R u24 Z1151 24),Z4402,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2214,(R (R Z4892 u8 8) u72 72),Z2214,Z2214⟩,⟨(R u120 Z2837 120),Z5733,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z616,Z3868,(R Z7181 u77 77),Z616⟩,⟨(R u91 Z1390 91),Z4562,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2356,Z5108,Z2356,Z2356⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6094 u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z789,Z4094,(R (R Z7401 u34 34) u98 98),Z789⟩,⟨(R u27 Z1572 27),(R (R Z4735 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2463,Z5338,Z2463,Z2463⟩,⟨Z3219,(R Z6714 u70 70),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z141,Z3433,(R (R Z6927 u70 70) u77 77),Z141⟩,⟨Z1019,Z4292,(R (R Z7750 u34 34) u98 98),Z1019⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R Z4828 u8 8) u72 72),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2675,Z5546,Z2675,Z2675⟩⟩,⟨⟨Z508,Z3713,(R Z7027 u70 70),Z508⟩,⟨(R Z1197 u88 88),Z4444,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2233,Z4991,Z2233,Z2233⟩,⟨(R u120 Z2902 120),Z5774,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u30 Z679 30),(R (R Z3986 u8 8) u72 72),Z7221,(R u30 Z679 30)⟩,⟨(R u91 Z1423 91),Z4598,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2388,Z5137,Z2388,Z2388⟩,⟨Z3091,Z6320,Z3091,Z3091⟩⟩,⟨⟨Z816,Z4138,(R (R Z7451 u34 34) u98 98),Z816⟩,⟨(R u30 Z1622 30),(R (R Z4753 u8 8) u72 72),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2479,Z5379,Z2479,Z2479⟩,⟨Z3264,(R Z6748 u77 77),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z3298 120),(R (R Z6808 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z904,Z4184,(R (R Z7523 u34 34) u98 98),Z904⟩,⟨Z1801,(R (R Z4776 u8 8) u72 72),Z1801,Z1801⟩,⟨(R Z2564 u34 34),Z5420,(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3495,(R Z6954 u70 70),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1089,Z4340,Z7772,Z1089⟩,⟨Z2144,(R (R Z4857 u8 8) u72 72),Z2144,Z2144⟩,⟨(R u101 Z2736 101),Z5615,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z566,Z3776,Z7076,Z566⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4496,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2258,Z5064,Z2258,Z2258⟩,⟨(R u121 Z2940 121),Z5854,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z726,(R (R Z4026 u8 8) u72 72),(R Z7303 u77 77),Z726⟩,⟨(R u30 Z1503 30),Z4654,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2432 u103 103),Z5172,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3142 121),(R (R Z6544 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,Z6874,(R u1 Z36 1)⟩,⟨Z930,Z4224,(R (R Z7594 u34 34) u98 98),Z930⟩,⟨Z1837,(R (R Z4794 u8 8) u72 72),Z1837,Z1837⟩,⟨Z2606,Z5463,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z447 65),Z3563,(R (R (R Z6995 u34 34) u70 70) u98 98),(R u65 Z447 65)⟩,⟨(R u30 (R u24 Z1109 24) 30),Z4376,Z7826,(R u30 (R u24 Z1109 24) 30)⟩,⟨Z2191,(R (R Z4877 u8 8) u72 72),Z2191,Z2191⟩,⟨(R u120 Z2794 120),Z5708,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z603,Z3825,Z7152,Z603⟩,⟨(R u27 Z1377 27),Z4534,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2275,Z5087,Z2275,Z2275⟩,⟨(R u57 Z2956 57),(R (R Z6040 u70 70) u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z771 u77 77),Z4070,(R Z7370 u77 77),(R Z771 u77 77)⟩,⟨(R u30 Z1520 30),Z4702,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2448,Z5215,Z2448,Z2448⟩,⟨Z3192,Z6636,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3382,(R (R (R Z6907 u34 34) u70 70) u98 98),(R u1 Z103 1)⟩,⟨(R u91 Z980 91),Z4266,(R (R Z7738 u34 34) u98 98),(R u91 Z980 91)⟩,⟨Z1869,(R (R Z4814 u8 8) u72 72),Z1869,Z1869⟩,⟨Z2650,Z5498,Z2650,Z2650⟩⟩,⟨⟨Z492,Z3645,(R Z7015 u70 70),Z492⟩,⟨Z1160,Z4416,Z1160,Z1160⟩,⟨Z2221,(R (R Z4901 u8 8) u72 72),Z2221,Z2221⟩,⟨Z2847,Z5746,Z2847,Z2847⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3881,(R (R Z7192 u34 34) u98 98),(R (R Z640 u5 5) u45 45)⟩,⟨Z1394,Z4570,Z1394,Z1394⟩,⟨Z2362,Z5114,Z2362,Z2362⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6162,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4102,Z7415,(R Z798 u8 8)⟩,⟨(R u91 Z1586 91),(R (R Z4739 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2467,Z5347,Z2467,Z2467⟩,⟨Z3236,(R (R (R Z6721 u34 34) u70 70) u98 98),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3443,(R (R Z6931 u70 70) u77 77),(R Z164 u8 8)⟩,⟨Z1035,Z4306,(R (R Z7754 u34 34) u98 98),Z1035⟩,⟨(R u120 Z2054 120),(R (R Z4837 u8 8) u72 72),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2680 120),Z5569,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z512,Z3721,(R Z7033 u70 70),Z512⟩,⟨(R u24 Z1202 24),Z4452,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2237,Z5003,Z2237,Z2237⟩,⟨(R u120 (R Z2910 u88 88) 120),Z5789,(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨(R u30 Z683 30),(R (R Z3994 u8 8) u72 72),(R (R Z7251 u34 34) u98 98),(R u30 Z683 30)⟩,⟨(R u91 Z1427 91),Z4612,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z5145,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3095,Z6340,Z3095,Z3095⟩⟩,⟨⟨(R Z825 u72 72),Z4146,Z7466,(R Z825 u72 72)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z4757 u8 8) u72 72),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2485,Z5389,Z2485,Z2485⟩,⟨Z3270,Z6756,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3302,(R (R Z6840 u34 34) u98 98),(R u65 Z24 65)⟩,⟨Z913,Z4192,(R (R Z7527 u34 34) u98 98),Z913⟩,⟨(R Z1814 u103 103),(R (R Z4782 u8 8) u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2574,Z5431,Z2574,Z2574⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3515,(R (R (R Z6961 u34 34) u70 70) u98 98),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1094,Z4348,Z7787,Z1094⟩,⟨Z2156,(R (R Z4861 u8 8) u72 72),Z2156,Z2156⟩,⟨(R u101 Z2746 101),Z5644,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z583,Z3786,Z7100,Z583⟩,⟨Z1347,Z4508,Z1347,Z1347⟩,⟨Z2262,Z5071,Z2262,Z2262⟩,⟨(R u121 Z2944 121),Z5958,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z734,(R (R Z4038 u8 8) u72 72),(R (R (R Z7353 u34 34) u77 77) u98 98),Z734⟩,⟨(R u30 Z1507 30),Z4666,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2436,Z5177,Z2436,Z2436⟩,⟨(R u121 Z3150 121),(R (R Z6556 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,(R Z6886 u70 70),(R u1 Z41 1)⟩,⟨Z934,Z4234,Z7601,Z934⟩,⟨Z1851,(R (R Z4799 u8 8) u72 72),Z1851,Z1851⟩,⟨Z2626,Z5472,Z2626,Z2626⟩⟩,⟨⟨Z472,Z3572,(R (R (R Z6999 u34 34) u70 70) u98 98),Z472⟩,⟨Z1128,Z4384,Z7844,Z1128⟩,⟨Z2197,(R (R Z4882 u8 8) u72 72),Z2197,Z2197⟩,⟨Z2824,Z5718,Z2824,Z2824⟩⟩,⟨⟨Z608,Z3858,Z7161,Z608⟩,⟨(R u91 Z1381 91),Z4546,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),Z5093,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2976 121),(R (R (R Z6064 u34 34) u70 70) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z775,Z4078,(R Z7382 u77 77),Z775⟩,⟨Z1553,Z4722,Z1553,Z1553⟩,⟨Z2453,Z5313,Z2453,Z2453⟩,⟨Z3201,Z6676,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3388,(R Z6915 u70 70),(R u65 Z117 65)⟩,⟨Z999,Z4276,(R (R Z7742 u34 34) u98 98),Z999⟩,⟨(R u101 Z1901 101),(R (R Z4818 u8 8) u72 72),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2657,Z5509,Z2657,Z2657⟩⟩,⟨⟨Z498,Z3689,(R Z7019 u70 70),Z498⟩,⟨Z1187,Z4428,Z1187,Z1187⟩,⟨Z2225,Z4910,Z2225,Z2225⟩,⟨(R u120 Z2887 120),Z5761,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z671,Z3890,Z7197,Z671⟩,⟨(R u27 Z1398 27),Z4582,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,Z5125,Z2371,Z2371⟩,⟨Z3052,(R Z6264 u77 77),Z3052,Z3052⟩⟩,⟨⟨(R Z803 u8 8),Z4118,Z7421,(R Z803 u8 8)⟩,⟨(R u91 Z1596 91),(R (R Z4743 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2471,Z5361,Z2471,Z2471⟩,⟨Z3251,(R Z6726 u70 70),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z176,Z3449,(R Z6938 u70 70),Z176⟩,⟨(R Z1040 u88 88),Z4314,(R (R Z7758 u34 34) u98 98),(R Z1040 u88 88)⟩,⟨(R u121 Z2093 121),(R (R Z4842 u8 8) u72 72),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2685 120),Z5587,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z534,Z3752,Z7046,Z534⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4466,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2242,Z5018,Z2242,Z2242⟩,⟨(R u57 Z2924 57),Z5799,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u30 Z687 30),(R (R Z4002 u8 8) u72 72),(R (R Z7255 u34 34) u98 98),(R u30 Z687 30)⟩,⟨Z1446,Z4624,Z1446,Z1446⟩,⟨Z2409,Z5151,Z2409,Z2409⟩,⟨Z3100,Z6432,Z3100,Z3100⟩⟩,⟨⟨(R Z829 u72 72),Z4154,Z7470,(R Z829 u72 72)⟩,⟨(R Z1657 u88 88),(R (R Z4761 u8 8) u72 72),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u57 Z2490 57),Z5398,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3277,(R (R (R Z6769 u34 34) u77 77) u98 98),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3306,(R (R Z6844 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z921,Z4204,Z7533,Z921⟩,⟨Z1823,(R (R Z4786 u8 8) u72 72),Z1823,Z1823⟩,⟨Z2585,Z5443,Z2585,Z2585⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3524,(R Z6966 u70 70),(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 Z1098 24),Z4360,Z7802,(R u24 Z1098 24)⟩,⟨(R Z2165 u98 98),(R (R Z4866 u8 8) u72 72),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R (R Z2775 u53 53) u56 56),Z5655,(R (R Z2775 u53 53) u56 56),(R (R Z2775 u53 53) u56 56)⟩⟩,⟨⟨Z590,Z3800,(R (R Z7131 u34 34) u98 98),Z590⟩,⟨(R Z1355 u94 94),Z4518,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2266,Z5076,Z2266,Z2266⟩,⟨(R u57 Z2948 57),(R (R Z5992 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z749,(R (R Z4046 u8 8) u72 72),(R (R (R Z7357 u34 34) u77 77) u98 98),Z749⟩,⟨(R u30 Z1511 30),Z4674,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2440,Z5184,Z2440,Z2440⟩,⟨(R u30 Z3171 30),(R (R Z6564 u34 34) u98 98),(R u30 Z3171 30),(R u30 Z3171 30)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,(R Z6894 u70 70),(R u65 Z69 65)⟩,⟨(R u27 Z954 27),Z4250,Z7616,(R u27 Z954 27)⟩,⟨Z1861,(R (R Z4803 u8 8) u72 72),Z1861,Z1861⟩,⟨Z2639,Z5482,Z2639,Z2639⟩⟩,⟨⟨Z481,Z3589,(R Z7003 u70 70),Z481⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),Z4392,(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2205,(R (R Z4887 u8 8) u72 72),Z2205,Z2205⟩,⟨(R (R Z2831 u39 39) u56 56),Z5724,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z612,Z3862,Z7172,Z612⟩,⟨(R u91 Z1385 91),Z4554,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2341,Z5101,Z2341,Z2341⟩,⟨(R u121 Z2980 121),(R Z6084 u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z780,Z4086,(R Z7389 u77 77),Z780⟩,⟨(R u27 Z1564 27),Z4730,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2459,Z5325,Z2459,Z2459⟩,⟨(R Z3208 u94 94),Z6704,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3415,(R (R Z6923 u70 70) u77 77),(R u65 Z127 65)⟩,⟨Z1005,Z4284,(R (R Z7746 u34 34) u98 98),Z1005⟩,⟨(R u38 (R u37 Z1907 37) 38),(R (R Z4824 u8 8) u72 72),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2667,Z5530,Z2667,Z2667⟩⟩,⟨⟨Z503,Z3694,(R Z7023 u70 70),Z503⟩,⟨Z1193,Z4436,Z1193,Z1193⟩,⟨Z2229,Z4959,Z2229,Z2229⟩,⟨(R u120 Z2893 120),Z5769,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z675,(R (R Z3978 u8 8) u72 72),Z7210,Z675⟩,⟨(R u27 Z1403 27),Z4590,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2379 u102 102),Z5131,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3075,(R Z6280 u77 77),Z3075,Z3075⟩⟩,⟨⟨Z809,Z4126,(R (R Z7447 u34 34) u98 98),Z809⟩,⟨Z1606,(R (R Z4749 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2475,Z5372,Z2475,Z2475⟩,⟨Z3259,(R Z6730 u70 70),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z187,Z3470,(R Z6942 u70 70),Z187⟩,⟨(R Z1063 u5 5),Z4322,(R (R Z7762 u34 34) u98 98),(R Z1063 u5 5)⟩,⟨(R u121 Z2106 121),(R (R Z4848 u8 8) u72 72),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2690 120),Z5598,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3757,(R Z7060 u77 77),(R u91 Z548 91)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4474,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2250,Z5026,Z2250,Z2250⟩,⟨(R u121 Z2931 121),Z5829,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z4010 u8 8) u72 72),Z7282,(R u30 Z691 30)⟩,⟨Z1473,Z4632,Z1473,Z1473⟩,⟨Z2415,Z5158,Z2415,Z2415⟩,⟨Z3105,Z6446,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z862 65),Z4162,Z7474,(R u65 Z862 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4766 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2529 121),Z5403,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3289 u56 56),(R Z6775 u77 77),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39503 ok39503)
