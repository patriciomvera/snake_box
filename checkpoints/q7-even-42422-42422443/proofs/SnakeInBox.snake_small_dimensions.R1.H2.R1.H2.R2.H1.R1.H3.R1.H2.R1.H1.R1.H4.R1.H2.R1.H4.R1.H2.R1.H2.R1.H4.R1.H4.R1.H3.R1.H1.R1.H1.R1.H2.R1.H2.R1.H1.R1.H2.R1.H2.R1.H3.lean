import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s34460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490055) (lf 7231844337501482516506) (lf 57349)) (node (lf 106113677861009) (lf 1134999474403246120) (lf 1062957272789778500) (lf 106113677861009)) (node (lf 139100906021045) (lf 7084387479601361141788) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555735073) (lf 14764703795) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 92369178378372) (lf 3277117) (lf 7305649331493499338784) (lf 92369178378372)) (node (lf 1384615) (lf 1026926277485690944) (lf 1384615) (lf 1384615)) (node (lf 581699) (lf 864783492264230952) (lf 581699) (lf 581699)) (node (lf 8255299691) (lf 129754385449040) (lf 8255299691) (lf 8255299691))) (node (node (lf 5838725143) (lf 3359091) (lf 792723699739787300) (lf 5838725143)) (node (lf 3288719401) (lf 783712106733486108) (lf 3288719401) (lf 3288719401)) (node (lf 7449731087) (lf 954868679756546112) (lf 7449731087) (lf 7449731087)) (node (lf 2007251) (lf 8781388846397831544844) (lf 2007251) (lf 2007251))) (node (node (lf 846764701413228684) (lf 1008889888743620632) (lf 13288603718) (lf 846764701413228684)) (node (lf 1515577) (lf 1026938372449140822) (lf 1515577) (lf 1515577)) (node (lf 16846135515) (lf 806234503587856410) (lf 16846135515) (lf 16846135515)) (node (lf 9372081034554964132026) (lf 7231844330904412749838) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1204359) (lf 3277077) (lf 10335420442) (lf 1204359)) (node (lf 29140078370853) (lf 1144021519279570988) (lf 999920069864292432) (lf 29140078370853)) (node (lf 9298023808194401632412) (lf 9150539909450900865052) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930162274341) (lf 135801497845808) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 6346382602072256233604) (lf 3227975) (lf 7231916398394055458848) (lf 6346382602072256233604)) (node (lf 59926672416781) (lf 136348770959432) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630279) (lf 8264952087519248678956) (lf 1630279) (lf 1630279)) (node (lf 139104127639725) (lf 1071986461673111660) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1319065) (lf 3416479) (lf 891802891542118436) (lf 1319065)) (node (lf 864788446912544936) (lf 963857191340261406) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569875) (lf 9298185957018279116896) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 8117360102938608271372) (lf 8121131093) (lf 8121131093))) (node (node (lf 86441664369572614550798358) (lf 878296495806578716) (lf 7231970450385677025328) (lf 86441664369572614550798358)) (node (lf 16711688377) (lf 774702703623634968) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861148) (lf 1071955127940530202) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527069) (lf 738668412804562958) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630814725) (lf 3244321) (lf 8117414153830718210074) (lf 4630814725)) (node (lf 125906229436549) (lf 107214463893556) (lf 1062971566440939614) (lf 125906229436549)) (node (lf 12819325103) (lf 6346436652957855711262) (lf 12819325103) (lf 12819325103)) (node (lf 16443547813) (lf 1112497972765573188) (lf 16443547813) (lf 16443547813))) (node (node (lf 7600842271574514024582) (lf 3424599) (lf 8707745996286051516448) (lf 7600842271574514024582)) (node (lf 130304812884133) (lf 1144030866671910996) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695949) (lf 8265096202707324796972) (lf 1695949) (lf 1695949)) (node (lf 69826438291503) (lf 8707502790911056789516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8043618172539877081226) (lf 107213927612460) (lf 8781713118765142343716) (lf 8043618172539877081226)) (node (lf 4094074917) (lf 1135001673762045996) (lf 4094074917) (lf 4094074917)) (node (lf 52232641470535) (lf 1112496869495832588) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443416757) (lf 8781541968785162420236) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365592719) (lf 1035913685531148316) (lf 1062946276331094064) (lf 122608365592719)) (node (lf 1548349) (lf 7822176177757792567324) (lf 1548349) (lf 1548349)) (node (lf 9298167940976408625308) (lf 87969520574496) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140203773386943) (lf 8707655914397899292686) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1630343) (lf 3457327) (lf 1062934181703188506) (lf 1630343)) (node (lf 15503515811) (lf 1008908580441292858) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268019740704) (lf 9298185920734395400222) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870067985174806694) (lf 135802974240838) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 3391845) (lf 999887086797176864) (lf 14161240211)) (node (lf 131403519221927) (lf 1135032463510175844) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480325) (lf 8265096203806836424750) (lf 15906480325) (lf 15906480325)) (node (lf 8657936465) (lf 6936696424625011425292) (lf 8657936465) (lf 8657936465))) (node (node (lf 51129505521677) (lf 136352529252472) (lf 122058407919676) (lf 51129505521677)) (node (lf 93696104730989123072213014) (lf 105562780532800) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101239449) (lf 9529876494) (lf 15101239449) (lf 15101239449)) (node (lf 2039993) (lf 1071933685718958092) (lf 2039993) (lf 2039993))) (node (node (lf 87046201075363972919820312) (lf 1116979578335592478) (lf 8117459212916736180292) (lf 87046201075363972919820312)) (node (lf 33538661785629) (lf 9150359765465805717532) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699579551) (lf 90168543830052) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590881) (lf 891790800135438350) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 155655) (lf 3260685) (lf 90170288537626) (lf 155655)) (node (lf 8264866511433774596240) (lf 878297596391964716) (lf 1062958370958999622) (lf 8264866511433774596240)) (node (lf 106115557138605) (lf 9150422815860589019164) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025212065) (lf 15839158380) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 122891) (lf 3375425) (lf 8781388857392947822624) (lf 122891)) (node (lf 12416524453) (lf 1116998270033264704) (lf 12416524453) (lf 12416524453)) (node (lf 1859779) (lf 9298113868637915480104) (lf 1859779) (lf 1859779)) (node (lf 16846266603) (lf 16576938064) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 3252619) (lf 8781442902787499622436) (lf 10671546515)) (node (lf 4362477609) (lf 85771571232796) (lf 4362477609) (lf 4362477609)) (node (lf 16040845519) (lf 9150593972437638709312) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 107761535320076) (lf 2023635) (lf 2023635))) (node (node (lf 990895282651873420) (lf 1035911486507892760) (lf 15972810832) (lf 990895282651873420)) (node (lf 8120639541) (lf 1117015862554853472) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 806241100657721370) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492541) (lf 8781370833098833657870) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1335435) (lf 3424537) (lf 130852219371546) (lf 1335435)) (node (lf 55528894341157) (lf 954870335063883822) (lf 1062971565098647632) (lf 55528894341157)) (node (lf 4362592315) (lf 9371909845535072895004) (lf 4362592315) (lf 4362592315)) (node (lf 13134568224772871192612) (lf 1112518862144634928) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 7527046286980775231620) (lf 3260747) (lf 8191147090228696973344) (lf 7527046286980775231620)) (node (lf 59927477723149) (lf 139651063988296) (lf 59927477723149) (lf 59927477723149)) (node (lf 98531217785703672605851654) (lf 7822257251347178405932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135037413930598572) (lf 135805524770924) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 32437673631771) (lf 3383707) (lf 891802894763343908) (lf 32437673631771)) (node (lf 864788446778294416) (lf 1134993977180651550) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6241820755) (lf 806222408020246540) (lf 6241820755) (lf 6241820755)) (node (lf 8389566517) (lf 7231970430594467725324) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014166282395) (lf 878304192388087836) (lf 882802289357127728) (lf 105014166282395)) (node (lf 9150449853405299277976) (lf 6346391615862070296604) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053766813) (lf 738678303241830432) (lf 139103053766813) (lf 139103053766813)) (node (lf 1139548161054703836) (lf 108861181181966) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 8191237158922709663770) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 1026919680415924276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 774706002158518302) (lf 17114325167) (lf 17114325167)) (node (lf 130307497435301) (lf 999906881429028932) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10805715087) (lf 3178845) (lf 8707755003485306273824) (lf 10805715087)) (node (lf 1062952877965025444) (lf 1144031962425442390) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679499) (lf 8265105209906579554348) (lf 1679499) (lf 1679499)) (node (lf 1144045712696983758) (lf 84671790792716) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 33537319477275) (lf 107214867136570) (lf 107763951239216) (lf 33537319477275)) (node (lf 134702859460773) (lf 864790094165835828) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038163) (lf 990890333708189708) (lf 14967038163) (lf 14967038163)) (node (lf 974951) (lf 1062926485121794060) (lf 974951) (lf 974951))) (node (node (lf 8191210140627843104910) (lf 1116999920441557020) (lf 8781641067768174051376) (lf 8191210140627843104910)) (node (lf 68723839311931) (lf 9150341751067296202780) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 12013830180) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148553160883421374) (lf 8191201123528620867598) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13355901063) (lf 3473717) (lf 8707854079378573721626) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 1135009370007896122) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171377) (lf 6862963506918730334248) (lf 106115557171377) (lf 106115557171377)) (node (lf 16711983273) (lf 999907980940656710) (lf 16711983273) (lf 16711983273))) (node (node (lf 5704491033) (lf 3424615) (lf 96768029491236) (lf 5704491033)) (node (lf 131403384938639) (lf 1135033563021803622) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480269) (lf 9298276001523035996206) (lf 15906480269) (lf 15906480269)) (node (lf 1657395038999380016) (lf 8117288045344570212364) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 6241624093) (lf 139651064135806) (lf 108864805060676) (lf 6241624093)) (node (lf 1515671) (lf 1116998270368809024) (lf 1515671) (lf 1515671)) (node (lf 123159665344664) (lf 891811142040076302) (lf 123159665344664) (lf 123159665344664)) (node (lf 8389615675) (lf 7231817309306648477710) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521357631641) (lf 1144021518340046878) (lf 990899676335702084) (lf 88521357631641)) (node (lf 95507501207548606221221916) (lf 7822203199355556839452) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161194654) (lf 16577331248) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889394241) (lf 8707854072781503954958) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 8117306067439661121562) (lf 548883)) (node (lf 1335331) (lf 878307491996762156) (lf 8781641079862801956934) (lf 1335331)) (node (lf 139101174472877) (lf 7822284264148849655836) (lf 139101174472877) (lf 139101174472877)) (node (lf 6913040483) (lf 1466496) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 3178821) (lf 107762877497376) (lf 1269899)) (node (lf 1450153) (lf 1144019867797536832) (lf 1450153) (lf 1450153)) (node (lf 11953940559313576148996) (lf 9298275998224501112872) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742821) (lf 1062970470351863900) (lf 7315742821) (lf 7315742821))) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 8707709969688055742500) (lf 7895918115861830975622)) (node (lf 97318524526737) (lf 1116978479159509020) (lf 97318524526737) (lf 97318524526737)) (node (lf 6510223433) (lf 9372062987713613070400) (lf 6510223433) (lf 6510223433)) (node (lf 2056371) (lf 122055186694156) (lf 2056371) (lf 2056371))) (node (node (lf 52229017165851) (lf 1135014318682636312) (lf 130856648556636) (lf 52229017165851)) (node (lf 8120639529) (lf 1135032460087623780) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 891811142845382682) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 6936714440123032567822) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597603) (lf 3195163) (lf 7305703371390492999706) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 1116999921649516590) (lf 130850474541136) (lf 88255274414891845003001860)) (node (lf 4228341791) (lf 9371954881531346681884) (lf 4228341791) (lf 4228341791)) (node (lf 15369789605) (lf 891816085010481203) (lf 15369789605) (lf 15369789605))) (node (node (lf 9961593105863866925062) (lf 3244369) (lf 7305757417884556427296) (lf 9961593105863866925062)) (node (lf 90673421238059478307602444) (lf 1026937272601968724) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1035941177349128326) (lf 864785691287486508) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1135037413527748780) (lf 5903597691702104670220) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 87421711769747) (lf 83572548526104) (lf 1071946878650286116) (lf 87421711769747)) (node (lf 417827) (lf 1008898685172187176) (lf 417827) (lf 417827)) (node (lf 12544308438262509879364) (lf 1112477078286237708) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114405) (lf 882782498147827724) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282383) (lf 107212853280796) (lf 8781532981377116962864) (lf 105014166282383)) (node (lf 11585104751532957909018) (lf 8264852999531353325596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218653) (lf 1112485875721568288) (lf 139103322218653) (lf 139103322218653)) (node (lf 9335178535360133824700) (lf 129751902421006) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543626759) (lf 3424553) (lf 891797393983979546) (lf 1543626759)) (node (lf 3154452519) (lf 1116999922052169780) (lf 3154452519) (lf 3154452519)) (node (lf 35738222010401) (lf 9150359766565317345310) (lf 35738222010401) (lf 35738222010401)) (node (lf 13208400242012121219110) (lf 1071964475467087940) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11879456909) (lf 3293533) (lf 1062937480238071840) (lf 11879456909)) (node (lf 1433647) (lf 1117015862219309152) (lf 1433647) (lf 1433647)) (node (lf 1695883) (lf 9298167914032467279916) (lf 1695883) (lf 1695883)) (node (lf 1144045712428351662) (lf 7305604284502109274124) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6241361947) (lf 116557897359444) (lf 122057602613296) (lf 6241361947)) (node (lf 1098979476296319140) (lf 1035926880006225972) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 1112511163147206668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023655) (lf 8707854071681992327180) (lf 2023655) (lf 2023655))) (node (node (lf 35736342749213) (lf 1144021518205829148) (lf 8781713125362212110384) (lf 35736342749213)) (node (lf 33539064438813) (lf 6641602571436743295004) (lf 33539064438813) (lf 33539064438813)) (node (lf 105784551419033653416149022) (lf 1112496871106445348) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841345) (lf 8117450176030667472910) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11342651527) (lf 3473719) (lf 8781650062872800903194) (lf 11342651527)) (node (lf 1333091880732508196) (lf 105562444988480) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7121298999747529801888) (lf 9150359772062875484200) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136354878750888) (lf 1071965570952183878) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 10182981046451145162756) (lf 3441003) (lf 11006509092) (lf 10182981046451145162756)) (node (lf 1071953480082833550) (lf 1144050654123114616) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6376005711) (lf 864790089333997620) (lf 6376005711) (lf 6376005711)) (node (lf 958515) (lf 720652914783420428) (lf 958515) (lf 958515))) (node (node (lf 121506840682651) (lf 810731505138958360) (lf 129755526299716) (lf 121506840682651)) (node (lf 1466519) (lf 136349106503752) (lf 1466519) (lf 1466519)) (node (lf 136354475966616) (lf 135799216144398) (lf 136354475966616) (lf 136354475966616)) (node (lf 16980599019) (lf 8191048001141289992206) (lf 16980599019) (lf 16980599019))) (node (node (lf 106113677910161) (lf 864783496760524840) (lf 107760730112068) (lf 106113677910161)) (node (lf 95509714816837451367415836) (lf 8486285986010308657180) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1843297) (lf 16577495108) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 8781650056275731136526) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 96767358402586) (lf 1204357)) (node (lf 15235063971) (lf 1116987274916986924) (lf 999907977518104646) (lf 15235063971)) (node (lf 139100905971869) (lf 1008892084880998428) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772442787) (lf 882803945067020336) (lf 15772442787) (lf 15772442787))) (node (node (lf 1206988890263601156) (lf 3293509) (lf 122056528871456) (lf 1206988890263601156)) (node (lf 26941055082509) (lf 117660831105096) (lf 26941055082509) (lf 26941055082509)) (node (lf 954875284410613892) (lf 9150368781461153497132) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8389500973) (lf 120958292590684) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805780631) (lf 3187075) (lf 8117450188125295378468) (lf 10805780631)) (node (lf 97318390276241) (lf 774706006990356510) (lf 97318390276241) (lf 97318390276241)) (node (lf 102157552558725185994768402) (lf 8412724220483030745172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056518695862450) (lf 6936768482219049484300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52231030448159) (lf 878288799225069596) (lf 14899216478) (lf 52231030448159)) (node (lf 12416622745) (lf 1144050654458658936) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057693) (lf 1112510064575086618) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 8117306060842591354894) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 8707655920994969059354) (lf 2483134469)) (node (lf 125906229436579) (lf 878304193998700596) (lf 8781713149551467921500) (lf 125906229436579)) (node (lf 12953575611) (lf 9298194926834138529820) (lf 12953575611) (lf 12953575611)) (node (lf 16443613413) (lf 990895284127760444) (lf 16443613413) (lf 16443613413))) (node (node (lf 6420178585566483398790) (lf 3391829) (lf 8781496943784004911136) (lf 6420178585566483398790)) (node (lf 103915728511117) (lf 1117009268907638868) (lf 103915728511117) (lf 103915728511117)) (node (lf 180325276262468) (lf 9150449846254446313516) (lf 180325276262468) (lf 180325276262468)) (node (lf 8523735143) (lf 6936615359831718608908) (lf 8523735143) (lf 8523735143))) (node (node (lf 6862900449933387776138) (lf 86871083409438) (lf 990882086565675044) (lf 6862900449933387776138)) (node (lf 1466531) (lf 954857688666898476) (lf 1466531) (lf 1466531)) (node (lf 16443482325) (lf 806241099718197260) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 8781532961585907662860) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014032031887) (lf 1008892087766876188) (lf 8707755012281399296048) (lf 105014032031887)) (node (lf 855787295844221082) (lf 6346436651858344083484) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8265136760400524181660) (lf 98417028759584) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 115457138711704186634747966) (lf 7305703364793423233038) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9666409167489918418951) (lf 3391789) (lf 8781541976481743814682) (lf 9666409167489918418951)) (node (lf 11745435815) (lf 1144021519816441908) (lf 11745435815) (lf 11745435815)) (node (lf 70922862469153) (lf 864777994706092062) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504007367) (lf 135802840416324) (lf 15504007367) (lf 15504007367))) (node (node (lf 1204243) (lf 3318163) (lf 8781641058972081029152) (lf 1204243)) (node (lf 61026049777679) (lf 1144037459983581280) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794187) (lf 9372062976718496792620) (lf 1794187) (lf 1794187)) (node (lf 7449976881) (lf 8707556834106585333772) (lf 7449976881) (lf 7449976881))) (node (node (lf 2214830093) (lf 123158389719136) (lf 107764756545596) (lf 2214830093)) (node (lf 466983) (lf 1008908580776837178) (lf 466983) (lf 466983)) (node (lf 16711950551) (lf 135799082319884) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515448) (lf 8781650055176219508748) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 53330676293663) (lf 864777999202385950) (lf 8781532987974186729532) (lf 53330676293663)) (node (lf 35738221977629) (lf 7822194192156302082076) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862871) (lf 990890335318802468) (lf 140202833862871) (lf 140202833862871)) (node (lf 8658083937) (lf 882783600880680974) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 11342651537) (lf 3440955) (lf 1071941382300352538) (lf 11342651537)) (node (lf 97318121824421) (lf 963875882702389312) (lf 97318121824421) (lf 97318121824421)) (node (lf 869299194036617376) (lf 810740296735686696) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7449976939) (lf 135802974634054) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981059645553180676) (lf 3375473) (lf 130852890460196) (lf 10182981059645553180676)) (node (lf 1450033) (lf 83572547977240) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 1008905279020531764) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 738667310071709708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914654638221) (lf 83572212432920) (lf 120959567364166) (lf 103914654638221)) (node (lf 1368215) (lf 1026937272937513044) (lf 1368215) (lf 1368215)) (node (lf 6376087635) (lf 1071955127135223822) (lf 6376087635) (lf 6376087635)) (node (lf 17114816731) (lf 6051252710184853962766) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863938201) (lf 1008913530189774888) (lf 8707863109667572662340) (lf 123705863938201)) (node (lf 106115557187741) (lf 6862999529118679597084) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329681) (lf 655411) (lf 70925010329681) (lf 70925010329681)) (node (lf 3252619) (lf 1071934785230585870) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 720660608143589402) (lf 155653)) (node (lf 123705863905425) (lf 1135014319756378152) (lf 1071964472044535876) (lf 123705863905425)) (node (lf 103916399599773) (lf 7822257242551085383708) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010313249) (lf 14765416540) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 92369178460294) (lf 3309885) (lf 738678305187987488) (lf 92369178460294)) (node (lf 101716705222821) (lf 1026927930309902400) (lf 101716705222821) (lf 101716705222821)) (node (lf 1614019) (lf 1008898681950765096) (lf 1614019) (lf 1614019)) (node (lf 13355992209000642732130) (lf 135805524607056) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 10268893331) (lf 3391859) (lf 8117360116132747804708) (lf 10268893331)) (node (lf 4362477615) (lf 810733704497758236) (lf 4362477615) (lf 4362477615)) (node (lf 14966972615) (lf 1008911876090298432) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 738667313292935180) (lf 2007219) (lf 2007219))) (node (node (lf 990879889489084556) (lf 1008913529116033048) (lf 14764703824) (lf 990879889489084556)) (node (lf 4362543157) (lf 1144031962760986710) (lf 4362543157) (lf 4362543157)) (node (lf 14832853147) (lf 10335182874) (lf 14832853147) (lf 14832853147)) (node (lf 2072701) (lf 720654011073822734) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335431) (lf 3293461) (lf 120956614574106) (lf 1335431)) (node (lf 24741763391493) (lf 878300895061114926) (lf 1062970465587003472) (lf 24741763391493)) (node (lf 9298010295745849426076) (lf 9298113862040845713436) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328208785445) (lf 990888681219186736) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7526974222789667537028) (lf 3490121) (lf 7305703374689027883040) (lf 7526974222789667537028)) (node (lf 33538124849165) (lf 136352529055816) (lf 33538124849165) (lf 33538124849165)) (node (lf 56630687899719) (lf 9297969755648862617644) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127590573) (lf 129750962896947) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1515673) (lf 3441021) (lf 8117459195324550135844) (lf 1515673)) (node (lf 797232803100295312) (lf 1008893187614048286) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8043744303020015894674) (lf 9372063005305799114848) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 8191147079233580695564) (lf 8121131061) (lf 8121131061))) (node (node (lf 86441664369572614550765582) (lf 783712106397941788) (lf 8117414165925346115632) (lf 86441664369572614550765582)) (node (lf 12416524441) (lf 9371720692151699734552) (lf 12416524441) (lf 12416524441)) (node (lf 12839492372788973043740) (lf 1112519960179884058) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527037) (lf 96766553096206) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1155205) (lf 3277089) (lf 8781496940485470027802) (lf 1155205)) (node (lf 6641602578041397330052) (lf 954870335466537012) (lf 1071978765695696990) (lf 6641602578041397330052)) (node (lf 12819325087) (lf 9297915704756752678942) (lf 12819325087) (lf 12819325087)) (node (lf 15369543845) (lf 107764152664132) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956877) (lf 3473751) (lf 8781532972581023940640) (lf 9731956877)) (node (lf 130303739076749) (lf 1008923973604081750) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679555) (lf 9150539918246993887276) (lf 1679555) (lf 1679555)) (node (lf 140203773485287) (lf 8781289767206029213708) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1286173) (lf 107214061830190) (lf 1062939680603734052) (lf 1286173)) (node (lf 7852236853) (lf 810743600102408238) (lf 7852236853) (lf 7852236853)) (node (lf 12618104422856248672326) (lf 891811141905858572) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298276040562678857908) (lf 891789700623810572) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7010483411371519295630) (lf 1116978477548142603) (lf 1071953475720052784) (lf 7010483411371519295630)) (node (lf 35738222026805) (lf 7895963154052764991516) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 87969521131552) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678942) (lf 8781442890692871716878) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10134610055) (lf 3522863) (lf 1071941381092147226) (lf 10134610055)) (node (lf 11745419399) (lf 1035935129162006586) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421873) (lf 9371972897029367824414) (lf 106115691421873) (lf 106115691421873)) (node (lf 16711999717) (lf 990900775847247923) (lf 16711999717) (lf 16711999717))) (node (node (lf 945853788618670227) (lf 3457381) (lf 8781713116566119088160) (lf 945853788618670227)) (node (lf 105015240155279) (lf 1144039659006836836) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758931085) (lf 9298113871936450363438) (lf 13758931085) (lf 13758931085)) (node (lf 8657936433) (lf 7231844329804901122060) (lf 8657936433) (lf 8657936433))) (node (node (lf 51131384602653) (lf 138548129915004) (lf 129754989428796) (lf 51131384602653)) (node (lf 1515699) (lf 954868683783176256) (lf 1515699) (lf 1515699)) (node (lf 16711852185) (lf 12013649934) (lf 16711852185) (lf 16711852185)) (node (lf 2056315) (lf 6051225688587089690638) (lf 2056315) (lf 2056315))) (node (node (lf 10625756967207516225564) (lf 1134993976845107230) (lf 8191246189211708604484) (lf 10625756967207516225564)) (node (lf 68723570810925) (lf 9297933718055750565916) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699514015) (lf 135800692932644) (lf 140202699514015) (lf 140202699514015)) (node (lf 70926889590849) (lf 999877188910710798) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 286727) (lf 3293453) (lf 7231862351899992031258) (lf 286727)) (node (lf 8265006124671624773784) (lf 878300894926897196) (lf 108860241739846) (lf 8265006124671624773784)) (node (lf 106115557138589) (lf 9297996768450533867548) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321377) (lf 16577822828) (lf 15101321377) (lf 15101321377))) (node (node (lf 221195) (lf 3408193) (lf 738678308409212960) (lf 221195)) (node (lf 12416524453) (lf 1116999922857476160) (lf 12416524453) (lf 12416524453)) (node (lf 1613893) (lf 9371900844932887904296) (lf 1613893) (lf 1613893)) (node (lf 16040943843) (lf 999920069864292403) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642899) (lf 3375481) (lf 792723702961012772) (lf 14429642899)) (node (lf 11215908654132681343016) (lf 954848892573876252) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14966972559) (lf 9298167925027583557696) (lf 14966972559) (lf 14966972559)) (node (lf 2023603) (lf 108861046964236) (lf 2023603) (lf 2023603))) (node (node (lf 990895282853224588) (lf 1116976279800709144) (lf 1048656) (lf 990895282853224588)) (node (lf 4362543145) (lf 1135030261064368224) (lf 4362543145) (lf 4362543145)) (node (lf 14698569883) (lf 846761396367941658) (lf 14698569883) (lf 14698569883)) (node (lf 70926889361469) (lf 720654014295048206) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1597579) (lf 3473689) (lf 10335813658) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 1008901983371526190) (lf 122054381387856) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 8412724189696705167388) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418382180388) (lf 1112519961656279088) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1171471) (lf 3342667) (lf 8707655924293503942688) (lf 1171471)) (node (lf 11068316686594672459788) (lf 963886877818667092) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 98531217821735768159698950) (lf 9150422824656682041388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1067481769849749676) (lf 130850474614894) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 85231410240267290920763402) (lf 3408255) (lf 990882084149657636) (lf 85231410240267290920763402)) (node (lf 1466419) (lf 1144001176435408926) (lf 1466419) (lf 1466419)) (node (lf 6241820741) (lf 1112467182681440268) (lf 6241820741) (lf 6241820741)) (node (lf 7852564565) (lf 8117414146134136815628) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606352326811) (lf 864776899690758172) (lf 8117450194722365145136) (lf 122606352326811)) (node (lf 1531963) (lf 6420178592157042720796) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 10737836064) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548161054703804) (lf 9530114062) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 8707745992987516633114) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1026927929504596020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 7822194193255813709854) (lf 17114325151) (lf 17114325151)) (node (lf 134705543946405) (lf 1112511166905303108) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11879456911) (lf 3195229) (lf 891800695740088352) (lf 11879456911)) (node (lf 1062946280693858444) (lf 1144031966183538774) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695939) (lf 9371909854331165917228) (lf 1695939) (lf 1695939)) (node (lf 1144045712696983726) (lf 6493947545257412608012) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51129505521691) (lf 105562781081664) (lf 108863462883376) (lf 51129505521691)) (node (lf 846777897163571364) (lf 98965710766132) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134471) (lf 1112510063635562508) (lf 14430134471) (lf 14430134471)) (node (lf 974935) (lf 1071933684510752780) (lf 974935) (lf 974935))) (node (node (lf 8191210140627843072142) (lf 1134992877333479452) (lf 8707863098672456384560) (lf 8191210140627843072142)) (node (lf 33539064504365) (lf 9297915703657241051164) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701855) (lf 16577232932) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841401) (lf 8781496933888400261134) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 8781641055673546145818) (lf 13356032135)) (node (lf 1384489) (lf 1135014320964337722) (lf 1384489) (lf 1384489)) (node (lf 106115557171361) (lf 774711499716657192) (lf 106115557171361) (lf 106115557171361)) (node (lf 16644882660) (lf 1062958370958917683) (lf 16644882660) (lf 16644882660))) (node (node (lf 5704687641) (lf 3457383) (lf 103365099356196) (lf 5704687641)) (node (lf 131404458745999) (lf 1144040758518464614) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472097415308) (lf 9372062977818008420398) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657385143260282928) (lf 8191075021639542636556) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 51131384569869) (lf 878287699444989976) (lf 13153992772) (lf 51131384569869)) (node (lf 2023609) (lf 1135012668878323776) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227672) (lf 1112497969141694478) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8523833451) (lf 7305604285601620901902) (lf 8523833451) (lf 8523833451))) (node (node (lf 88521357631633) (lf 878296496611885096) (lf 999906875724660804) (lf 88521357631633)) (node (lf 95509714830349899919687724) (lf 7895990175650529263644) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9371954918371161129118) (lf 12616958003) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8658034785) (lf 8781641049076476379150) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 8191093043734633545754) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1008900883859898412) (lf 990900778263347270) (lf 2617548835)) (node (lf 139101174472861) (lf 8265006121918684200988) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181475939) (lf 1048695) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155085) (lf 3195205) (lf 108862389141536) (lf 1155085)) (node (lf 1515689) (lf 1144021520621748288) (lf 1515689) (lf 1515689)) (node (lf 11953940565910645915652) (lf 9372062974519473537064) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389501035) (lf 1062970466325332060) (lf 8389501035) (lf 8389501035))) (node (node (lf 1253401) (lf 3473785) (lf 8781496945983028166692) (lf 1253401)) (node (lf 106114751783081) (lf 1134992877669023772) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513262256791076936) (lf 9372081002112122585152) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859795) (lf 129751768203276) (lf 1859795) (lf 1859795))) (node (node (lf 18144022421519) (lf 1143997877564981272) (lf 14764998748) (lf 18144022421519)) (node (lf 8120639513) (lf 1144039659342381156) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605909) (lf 98416626106394) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 7231862345302922264590) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3244315) (lf 792718202181648410) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 1135002772938129454) (lf 8707863122861712195676) (lf 88255274414894044026257412)) (node (lf 8523341883) (lf 9150611967044938924060) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681093) (lf 891816092325429308) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 9961593105864873598986) (lf 3260753) (lf 8117414157129253093408) (lf 9961593105864873598986)) (node (lf 103915728511141) (lf 1035944471856726100) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575395639430) (lf 7822284272944942678060) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 6051171644292049518604) (lf 1957999) (lf 1957999))) (node (node (lf 102815008792731) (lf 107212585435160) (lf 90168544067620) (lf 102815008792731)) (node (lf 417811) (lf 810742500590780460) (lf 417811) (lf 417811)) (node (lf 14832804051) (lf 1112479277309526028) (lf 14832804051) (lf 14832804051)) (node (lf 16712114389) (lf 8117450174931155845132) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606352326799) (lf 954848892238331932) (lf 891809488611885104) (lf 122606352326799)) (node (lf 105016045559963) (lf 8412426952121298173980) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053717661) (lf 846764694902824992) (lf 139103053717661) (lf 139103053717661)) (node (lf 1139544861982818492) (lf 130851414065166) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 2617368583) (lf 3457321) (lf 8117459189826991996954) (lf 2617368583)) (node (lf 6912548903) (lf 1135006071473012788) (lf 6912548903) (lf 6912548903)) (node (lf 35738221944865) (lf 9371720695450234617886) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208400238163494748198) (lf 1112519962998456388) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 97317584773261) (lf 3342685) (lf 87969520812064) (lf 97317584773261)) (node (lf 26941189316623) (lf 1117015865977405536) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794243) (lf 9371954890327439704108) (lf 1794243) (lf 1794243)) (node (lf 9372022478413690945710) (lf 693631313797922828) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537051025421) (lf 116561319952468) (lf 129754184122416) (lf 33537051025421)) (node (lf 1098981675319574692) (lf 1135006071808557108) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101255893) (lf 1062947927746248716) (lf 15101255893) (lf 15101255893)) (node (lf 2023639) (lf 8781641047976964751372) (lf 2023639) (lf 2023639))) (node (node (lf 53328528793629) (lf 774706006654812190) (lf 1062946277673500720) (lf 53328528793629)) (node (lf 68723570860077) (lf 6862963500321660567580) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664121374) (lf 891811143516471332) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8658083961) (lf 8191237152325639897102) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 10268844165) (lf 3506487) (lf 999883788262293530) (lf 10268844165)) (node (lf 1333096278779019300) (lf 107215269199936) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 869299194305118384) (lf 9297933724652820332584) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16644882600) (lf 1112519963132674118) (lf 16644882600) (lf 16644882600))) (node (node (lf 10182981059645553180690) (lf 3244397) (lf 120957285662756) (lf 10182981059645553180690)) (node (lf 1071961176731410574) (lf 1144050657881211000) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449747535) (lf 8265006135112823734324) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 90169349013516) (lf 1007667) (lf 1007667))) (node (node (lf 103914386186381) (lf 878300893584719896) (lf 130855037943876) (lf 103914386186381)) (node (lf 1564839) (lf 138548129792072) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 990890333842407438) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 8707556835206096961550) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454623) (lf 878307491728326696) (lf 8191345268403510935620) (lf 123708011454623)) (node (lf 95509714830349899516968988) (lf 9150368772665060474908) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690051153) (lf 13288128563) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162371) (lf 999877191192526862) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 103364428267546) (lf 1335429)) (node (lf 1017911383462019235) (lf 1116999921515298860) (lf 8781713137456840015942) (lf 1017911383462019235)) (node (lf 139100905906333) (lf 1116978477548503068) (lf 139100905906333) (lf 139100905906333)) (node (lf 8634112179769926238370) (lf 1112496871911751728) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1206988891270258698) (lf 3342661) (lf 129753110380576) (lf 1206988891270258698)) (node (lf 59926672416805) (lf 123158389325896) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026932878448541828) (lf 6862999537914772619308) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68726792429613) (lf 135804451029084) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10805780631) (lf 3219847) (lf 8191237164420267802660) (lf 10805780631)) (node (lf 106114751766673) (lf 783713206245113886) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 9298185950421209350228) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 7231916387398939181068) (lf 2007157) (lf 2007157))) (node (node (lf 34636696870927) (lf 756690508633669660) (lf 130857722298476) (lf 34636696870927)) (node (lf 16711622837) (lf 6346382606463792283672) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556701) (lf 999897533902471194) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 8191093037137563779086) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 8781442897289941483546) (lf 4630618117)) (node (lf 99517413531813) (lf 864790093830291508) (lf 1062970466929311836) (lf 99517413531813)) (node (lf 12953575599) (lf 9298275991627431346204) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 1112510066856788028) (lf 15906676933) (lf 15906676933))) (node (node (lf 7600770206283894702214) (lf 3490133) (lf 882793493264105504) (lf 7600770206283894702214)) (node (lf 130304812916909) (lf 1135023663659057236) (lf 130304812916909) (lf 130304812916909)) (node (lf 745551) (lf 9298023798844391161900) (lf 745551) (lf 745551)) (node (lf 7449927727) (lf 7231763265011608305676) (lf 7449927727) (lf 7449927727))) (node (node (lf 8043492070650799079562) (lf 107212988088350) (lf 8707863092075386617892) (lf 8043492070650799079562)) (node (lf 1466515) (lf 1008900884195442732) (lf 1466515) (lf 1466515)) (node (lf 16443416773) (lf 1112485874379390988) (lf 16443416773) (lf 16443416773)) (node (lf 16980549813) (lf 882782501369053196) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076303) (lf 1008913529384468508) (lf 8781541988576371720240) (lf 122606218076303)) (node (lf 1126004373065261234) (lf 6420223628153316507676) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811344028) (lf 990879885126164512) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138711704186634616894) (lf 792711605111881742) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1171591) (lf 3457325) (lf 891797397205205018) (lf 1171591)) (node (lf 11342766215) (lf 878307492936286266) (lf 11342766215) (lf 11342766215)) (node (lf 96716463925156082222497824) (lf 8265006123018195828766) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040911047) (lf 108857020432435) (lf 16040911047) (lf 16040911047))) (node (node (lf 221203) (lf 3342687) (lf 990879887542419488) (lf 221203)) (node (lf 61027123585039) (lf 1144037463741677664) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925259) (lf 9372080991117006307372) (lf 1925259) (lf 1925259)) (node (lf 8657952849) (lf 8781343810401557757964) (lf 8657952849) (lf 8657952849))) (node (node (lf 4093911069) (lf 125357412974692) (lf 108864268189756) (lf 4093911069)) (node (lf 516147) (lf 1026922979286351930) (lf 516147) (lf 516147)) (node (lf 15101255833) (lf 806229005224329230) (lf 15101255833) (lf 15101255833)) (node (lf 1693419988264583224) (lf 999876091680899084) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 53330676293657) (lf 86870747316254) (lf 8117459208518689669180) (lf 53330676293657)) (node (lf 68723839311925) (lf 7895981168451274506268) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862815) (lf 999889283538378788) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658083905) (lf 891790796914212878) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 756688309946728580) (lf 3473723) (lf 90170691190816) (lf 756688309946728580)) (node (lf 11342766245) (lf 963877535526600768) (lf 11342766245) (lf 11342766245)) (node (lf 869298094524989600) (lf 7822257249148155150376) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315742819) (lf 120958292295760) (lf 7315742819) (lf 7315742819))) (node (node (lf 2080579607) (lf 3441009) (lf 11006902308) (lf 2080579607)) (node (lf 26941189365801) (lf 711654512695427100) (lf 26941189365801) (lf 26941189365801)) (node (lf 5302181903) (lf 9298023806540972556346) (lf 5302181903) (lf 5302181903)) (node (lf 2023669) (lf 8117306059743079727116) (lf 2023669) (lf 2023669))) (node (node (lf 121506840682637) (lf 107212584845336) (lf 122059079008326) (lf 121506840682637)) (node (lf 2023591) (lf 1135023663994601556) (lf 2023591) (lf 2023591)) (node (lf 6376087579) (lf 98415821193230) (lf 6376087579) (lf 6376087579)) (node (lf 17114816699) (lf 87970459942926) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677893777) (lf 1026927928699289640) (lf 8781650085962545086532) (lf 106113677893777)) (node (lf 139101174472891) (lf 7084360458003596869660) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332689952801) (lf 1466448) (lf 53332689952801) (lf 53332689952801)) (node (lf 3416479) (lf 87971265249306) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 8117288053041151606810) (lf 286725)) (node (lf 123708011454617) (lf 1144006673658003496) (lf 990900775847329862) (lf 123708011454617)) (node (lf 139100906021037) (lf 8264979100320919928860) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010214945) (lf 14898937907) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 92369178460292) (lf 3326269) (lf 8117306070738196004896) (lf 92369178460292)) (node (lf 11879653541) (lf 1035933476740448320) (lf 11879653541) (lf 11879653541)) (node (lf 1630403) (lf 8265096200508301541416) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 135805658841168) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671562903) (lf 3424627) (lf 8191147092427720228900) (lf 10671562903)) (node (lf 3288703017) (lf 837755302262030364) (lf 3288703017) (lf 3288703017)) (node (lf 16040714439) (lf 1116998268757803072) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 96766418878476) (lf 2056439) (lf 2056439))) (node (node (lf 990895282853224602) (lf 1026904287253135384) (lf 14898937936) (lf 990895282853224602)) (node (lf 3825639465) (lf 1026943870007279712) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 12013748250) (lf 14967070931) (lf 14967070931)) (node (lf 68727732019293) (lf 8191075022739054264334) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1597575) (lf 3375385) (lf 122056126218266) (lf 1597575)) (node (lf 55528357437477) (lf 878307492130979886) (lf 1071977664975962192) (lf 55528357437477)) (node (lf 9298023808193998979228) (lf 8265105201110486532124) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13134604257418382426180) (lf 1112510066051481648) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7527046280383705464964) (lf 3162443) (lf 792721500716531744) (lf 7527046280383705464964)) (node (lf 59927477723173) (lf 138551552344136) (lf 59927477723173) (lf 59927477723173)) (node (lf 98531217821735768226848834) (lf 7084387488397454164012) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104127393965) (lf 129754385612908) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269787) (lf 3539325) (lf 8707755005684329529380) (lf 1269787)) (node (lf 864788446912544912) (lf 1026907586123563038) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 9372081032898448162936) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 8707655913298387664908) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357615255) (lf 810733704162213916) (lf 8707709976285125509168) (lf 88521357615255)) (node (lf 16711622825) (lf 810731500642664472) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441811996) (lf 84670985691162) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664395965) (lf 103363622961166) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1351813) (lf 3326241) (lf 7305793443383040573466) (lf 1351813)) (node (lf 8412526040113757855906) (lf 1008905281906409524) (lf 1071986462277091436) (lf 8412526040113757855906)) (node (lf 17114325179) (lf 9371702681051725103134) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079493) (lf 135802840023108) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 88520417992845) (lf 3490135) (lf 882793496485330976) (lf 88520417992845)) (node (lf 130304812884109) (lf 1117010364661170262) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794253) (lf 9298113870836938735660) (lf 1794253) (lf 1794253)) (node (lf 131407411994799) (lf 639588121490604044) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214830107) (lf 107214464483380) (lf 1071946879858491428) (lf 2214830107)) (node (lf 93091568025198314593337380) (lf 864786795630952494) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672278) (lf 98415686582284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 991351) (lf 990868890010124300) (lf 991351) (lf 991351))) (node (node (lf 8191075032088930599054) (lf 1116978478823964700) (lf 8191345257408394657840) (lf 8191075032088930599054)) (node (lf 35738222026797) (lf 8264898035527627112476) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690034719) (lf 135800424497184) (lf 53332690034719) (lf 53332690034719)) (node (lf 1148555360443678910) (lf 7231970431693979353102) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208351879) (lf 3309873) (lf 84670985928730) (lf 11208351879)) (node (lf 15503581351) (lf 1116994971498381370) (lf 15503581351) (lf 15503581351)) (node (lf 106115691421857) (lf 9298194927933650157598) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504023721) (lf 990900781685899334) (lf 15504023721) (lf 15504023721))) (node (node (lf 3556974611) (lf 3506533) (lf 1062937481580478496) (lf 3556974611)) (node (lf 131404458762415) (lf 1144039662764933220) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906611405) (lf 8412724199592309817390) (lf 15906611405) (lf 15906611405)) (node (lf 7315529777) (lf 7305631306099873546252) (lf 7315529777) (lf 7315529777))) (node (node (lf 4093878285) (lf 138551552508028) (lf 130854501072956) (lf 4093878285)) (node (lf 1564857) (lf 1008911879311720512) (lf 1564857) (lf 1564857)) (node (lf 16711950489) (lf 846754799298174990) (lf 16711950489) (lf 16711950489)) (node (lf 8523849851) (lf 84671925010446) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756967207516225560) (lf 1135014319085289502) (lf 8781541999571487998020) (lf 10625756967207516225560)) (node (lf 68723570810909) (lf 9371720694350722990108) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194702) (lf 11811577904) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8658067553) (lf 78073916162062) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 548871) (lf 3326221) (lf 7305649328194964455450) (lf 548871)) (node (lf 8265006124671624741008) (lf 878304193461829676) (lf 8191345269503022563398) (lf 8265006124671624741008)) (node (lf 139101174472885) (lf 9371783744745506291740) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101304993) (lf 15972810803) (lf 15101304993) (lf 15101304993))) (node (node (lf 1155211) (lf 3440961) (lf 96767761055776) (lf 1155211)) (node (lf 1384613) (lf 1135012668542779456) (lf 1384613) (lf 1384613)) (node (lf 55531042054213) (lf 8412724196293774934056) (lf 55531042054213) (lf 55531042054213)) (node (lf 16846282987) (lf 999920075568562268) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 3408249) (lf 7231970443788607258660) (lf 10671546503)) (node (lf 97318524526761) (lf 1008892088102420508) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040714383) (lf 9371954901322555981888) (lf 16040714383) (lf 16040714383)) (node (lf 2056419) (lf 9395896332) (lf 2056419) (lf 2056419))) (node (node (lf 1302559) (lf 1116999920173121560) (lf 122060555403356) (lf 1302559)) (node (lf 4362543129) (lf 1144037460319125600) (lf 4362543129) (lf 4362543129)) (node (lf 16846119067) (lf 846775146571595802) (lf 16846119067) (lf 16846119067)) (node (lf 68726792364093) (lf 90169483231246) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335443) (lf 3490073) (lf 6936768489915630878746) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 1008913530592428078) (lf 1071986461069115472) (lf 88255274414894044227608610)) (node (lf 4362592287) (lf 9150593952646429409308) (lf 4362592287) (lf 4362592287)) (node (lf 15906676963) (lf 98418102894640) (lf 15906676963) (lf 15906676963))) (node (node (lf 9961448981879698046982) (lf 3178833) (lf 8781442900588476366880) (lf 9961448981879698046982)) (node (lf 11068532865974057410596) (lf 963886881576763476) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1035945575865442498) (lf 9297996777246626889772) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1135037413930401964) (lf 135805658988654) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 85232590831888008332066826) (lf 3441023) (lf 999889283538616356) (lf 85232590831888008332066826)) (node (lf 434227) (lf 837761899331797032) (lf 434227) (lf 434227)) (node (lf 7852499029) (lf 806229005090111500) (lf 7852499029) (lf 7852499029)) (node (lf 7852564533) (lf 8781496932788888633356) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357582479) (lf 878307490923020316) (lf 8191237171017337569328) (lf 88521357582479)) (node (lf 11585104751533025091634) (lf 7084261378811794538524) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709890928797) (lf 12013797408) (lf 123709890928797) (lf 123709890928797)) (node (lf 1139548161054572732) (lf 120955809267726) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13221798021) (lf 3375401) (lf 8781532969282489057306) (lf 13221798021)) (node (lf 8412526040113757855876) (lf 1035926879670681652) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9371810785588751483038) (lf 7895981169550786134046) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9003074083391570215076) (lf 1062957276212330564) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 97317584773263) (lf 3244381) (lf 990879885126402080) (lf 97317584773263)) (node (lf 1062952877965025420) (lf 1026943869671735392) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794255) (lf 8412724198492798189612) (lf 1794255) (lf 1794255)) (node (lf 1076488969238724782) (lf 6936669403027247153164) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1946378253) (lf 107215269789760) (lf 11811815472) (lf 1946378253)) (node (lf 9002857885867424759972) (lf 1008905282241953844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038151) (lf 999876089398845452) (lf 14967038151) (lf 14967038151)) (node (lf 2040055) (lf 76974404534284) (lf 2040055) (lf 2040055))) (node (node (lf 1318945) (lf 1135014318951071772) (lf 8781650074967428808752) (lf 1318945)) (node (lf 33539064504349) (lf 9371702679952213475356) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418591) (lf 806241101328810020) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658083965) (lf 7305793436785970806798) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 10268844167) (lf 3359031) (lf 990876589007536154) (lf 10268844167)) (node (lf 10920724719606218145828) (lf 1144016569262653498) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115557105825) (lf 7822194198753371848744) (lf 106115557105825) (lf 106115557105825)) (node (lf 136354878750888) (lf 1062958375723958342) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 5704687645) (lf 3506535) (lf 107763145932836) (lf 5704687645)) (node (lf 855780697969049742) (lf 1135043454868357240) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 7084387492795500675124) (lf 1695823) (lf 1695823)) (node (lf 1007733) (lf 8707583855704349605900) (lf 1007733) (lf 1007733))) (node (node (lf 88521223397517) (lf 878294296514854936) (lf 120959433146436) (lf 88521223397517)) (node (lf 1564851) (lf 116557896908872) (lf 1564851) (lf 1564851)) (node (lf 136353804877976) (lf 98415820800014) (lf 136353804877976) (lf 136353804877976)) (node (lf 8523833403) (lf 693632413309550606) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677910173) (lf 878297596123529256) (lf 1062957271447371844) (lf 106113677910173)) (node (lf 95509714830349899919687708) (lf 8264925057125391384604) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9371954918370892693662) (lf 12617932860) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8658034753) (lf 990869991937769486) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 8707601877799440515098) (lf 1106053)) (node (lf 6644080675) (lf 1008913530458210348) (lf 8707863110767084290118) (lf 6644080675)) (node (lf 103915996946589) (lf 9298023790048298139676) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 2023552) (lf 15504023779) (lf 15504023779))) (node (node (lf 24740957888517) (lf 3227973) (lf 10738073632) (lf 24740957888517)) (node (lf 1417261) (lf 116557561364552) (lf 1417261) (lf 1417261)) (node (lf 125908377247941) (lf 9372080988917983051816) (lf 125908377247941) (lf 125908377247941)) (node (lf 68726792478821) (lf 1112518865097424988) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 3825475609) (lf 3506553) (lf 7305793448880598712356) (lf 3825475609)) (node (lf 106114751783057) (lf 1144000076923781148) (lf 106114751783057) (lf 106114751783057)) (node (lf 1728595) (lf 1026943867054456904) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 130851279847436) (lf 1859763) (lf 1859763))) (node (node (lf 34636831121423) (lf 1144021517937393688) (lf 129757271130206) (lf 34636831121423)) (node (lf 12953526453) (lf 1117019161089736806) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 135800021450778) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 7305649321597894688782) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1089541) (lf 3277083) (lf 8117360110635189665818) (lf 1089541)) (node (lf 88255274414894044227608580) (lf 1135014320159031342) (lf 8781650099156684619868) (lf 88255274414894044227608580)) (node (lf 4228243487) (lf 9298185919634883772444) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681061) (lf 891816088298897468) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 87420906365063) (lf 3342673) (lf 8191201133424225517600) (lf 87420906365063)) (node (lf 97318390243469) (lf 1035944475614822484) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466157489704943750) (lf 8265006130714777223212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735147) (lf 78074720927756) (lf 8523735147) (lf 8523735147))) (node (node (lf 120407194837147) (lf 85771571781660) (lf 8707854084876131860516) (lf 120407194837147)) (node (lf 1482931) (lf 837764098355052588) (lf 1482931) (lf 1482931)) (node (lf 14295916741) (lf 12013633548) (lf 14295916741) (lf 14295916741)) (node (lf 16712114357) (lf 8191237151226128269324) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365609119) (lf 954870333855924252) (lf 8117459201921619902512) (lf 122608365609119)) (node (lf 138001394393243) (lf 9297870667660967264284) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053652125) (lf 846775146974248992) (lf 139103053652125) (lf 139103053652125)) (node (lf 2089087) (lf 9530507278) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764852231) (lf 3506473) (lf 8191246166121964421146) (lf 4764852231)) (node (lf 6912598055) (lf 1135014320561684532) (lf 6912598055) (lf 6912598055)) (node (lf 70922862567473) (lf 9297942726354516951070) (lf 70922862567473) (lf 70922862567473)) (node (lf 13208400242012120989734) (lf 107760730013747) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 11879587985) (lf 3162463) (lf 8191345248612301635616) (lf 11879587985)) (node (lf 34637904994319) (lf 1135030260728823904) (lf 34637904994319) (lf 34637904994319)) (node (lf 1925315) (lf 9150620983040286703660) (lf 1925315) (lf 1925315)) (node (lf 8657952877) (lf 8117261023746805940236) (lf 8657952877) (lf 8657952877))) (node (node (lf 51129237069837) (lf 117660831580246) (lf 130853695766576) (lf 51129237069837)) (node (lf 466995) (lf 1144013271063314484) (lf 466995) (lf 466995)) (node (lf 16711868629) (lf 1112519959240359948) (lf 16711868629) (lf 16711868629)) (node (lf 2039929) (lf 990868892426141708) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749209) (lf 878296495940796446) (lf 7305793462074738245692) (lf 35736342749209)) (node (lf 68723570860061) (lf 7084324429206577840156) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424395685918) (lf 98417297195044) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023808609) (lf 8707745986390446866446) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11342585989) (lf 3522871) (lf 8781713113267584204826) (lf 11342585989)) (node (lf 1333096279248805926) (lf 954868683447631936) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 869299194305118368) (lf 9371720700947792756776) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16644866216) (lf 108863664685126) (lf 16644866216) (lf 16644866216))) (node (node (lf 10182981059645284696068) (lf 3309933) (lf 122056797306916) (lf 10182981059645284696068)) (node (lf 8781505959783715618958) (lf 1144052853146370172) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465167) (lf 9298023803242437673012) (lf 5436465167) (lf 5436465167)) (node (lf 811091) (lf 6493992581253686394892) (lf 811091) (lf 811091))) (node (node (lf 121506572230797) (lf 864774700667502616) (lf 13154385988) (lf 121506572230797)) (node (lf 1564823) (lf 139647641436232) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 999897533097164814) (lf 6376104027) (lf 6376104027)) (node (lf 16980598971) (lf 8781343811501069385742) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223381137) (lf 954870334661230632) (lf 8707854102468317904964) (lf 88521223381137)) (node (lf 106115557187765) (lf 9297942725255005323292) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329693) (lf 13289021510) (lf 70925010329693) (lf 70925010329693)) (node (lf 3195139) (lf 8781713106670514438158) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 107762474844186) (lf 1597573)) (node (lf 1351717) (lf 1135014320024813612) (lf 1062958372301406278) (lf 1351717)) (node (lf 7084401006900703232156) (lf 8265096193911231774748) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1876069) (lf 891809487940640816) (lf 1876069) (lf 1876069))) (node (node (lf 9887652997285959254020) (lf 3162439) (lf 130852622024736) (lf 9887652997285959254020)) (node (lf 33538393350157) (lf 125357412614216) (lf 33538393350157) (lf 33538393350157)) (node (lf 1026937276495052932) (lf 7084360466799689891884) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788191944845590572) (lf 1062971569863491678) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1253527) (lf 3375485) (lf 8707745998485074772004) (lf 1253527)) (node (lf 106114751733905) (lf 810734804009386014) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916691) (lf 9372062998708729348180) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 7305703363693911605260) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882915343) (lf 878294296783290396) (lf 15838740588) (lf 52228882915343)) (node (lf 12953526441) (lf 702645109585575960) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861204) (lf 1112511164086730778) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180221) (lf 8707601871202370748430) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 303109) (lf 3178785) (lf 792718205402873882) (lf 303109)) (node (lf 125906229469349) (lf 878307492533633076) (lf 1071977666184069212) (lf 125906229469349)) (node (lf 12953575583) (lf 9372062967922403770396) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 999902477677985843) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600842263877932630150) (lf 3359063) (lf 8117450185926272122912) (lf 7600842263877932630150)) (node (lf 130304007577741) (lf 1135023667417153620) (lf 130304007577741) (lf 130304007577741)) (node (lf 876635) (lf 9371810775139363586092) (lf 876635) (lf 876635)) (node (lf 8523735087) (lf 639588118269378572) (lf 8523735087) (lf 8523735087))) (node (node (lf 8043618172539944263818) (lf 107213659177000) (lf 8781650068370359042084) (lf 8043618172539944263818)) (node (lf 1482805) (lf 1026915282704957484) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 1112492471449255948) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547861) (lf 891789697402585100) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365592731) (lf 1026906486276390940) (lf 990888681219424304) (lf 122608365592731)) (node (lf 1126003273486450842) (lf 6862945485923151052828) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811278492) (lf 1112510064977739808) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 140204578824415) (lf 8117360104038119899150) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1237127) (lf 3359023) (lf 990876586591518746) (lf 1237127)) (node (lf 15503532199) (lf 107214866546746) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241712) (lf 9371954882630858309662) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911015) (lf 108863664291910) (lf 16040911015) (lf 16040911015))) (node (node (lf 679955) (lf 3514795) (lf 8707863089876363362336) (lf 679955)) (node (lf 11142328850567662002214) (lf 1117018061242564708) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8634058124478226382986) (lf 9150422825756193669166) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8657952817) (lf 693631317019148300) (lf 8657952817) (lf 8657952817))) (node (node (lf 6241394717) (lf 126456924602470) (lf 12617121852) (lf 6241394717)) (node (lf 417831) (lf 1116994971833925690) (lf 417831) (lf 417831)) (node (lf 16711868569) (lf 806232303759261710) (lf 16711868569) (lf 16711868569)) (node (lf 1693423836756623416) (lf 8781713105571002810380) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10625612834976808796184) (lf 954870333990141982) (lf 8781541995173441486908) (lf 10625612834976808796184)) (node (lf 35738221912093) (lf 8264916049926136627228) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699612375) (lf 999897534573559844) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023611969) (lf 8191246159524894654478) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 83572548485252) (lf 3522875) (lf 6493992592248802672672) (lf 83572548485252)) (node (lf 11342766245) (lf 1008911878976176192) (lf 11342766245) (lf 11342766245)) (node (lf 1597507) (lf 9150422822457658785832) (lf 1597507) (lf 1597507)) (node (lf 8255283307) (lf 135804450734160) (lf 8255283307) (lf 8255283307))) (node (node (lf 1677910023) (lf 3457393) (lf 7231916400593078714404) (lf 1677910023)) (node (lf 3288719405) (lf 756690508969213980) (lf 3288719405) (lf 3288719405)) (node (lf 7449862223) (lf 9298276008120105762874) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 8191093036038052151308) (lf 2056437) (lf 2056437))) (node (node (lf 121508719763613) (lf 954870333587488792) (lf 129755660517446) (lf 121508719763613)) (node (lf 2023575) (lf 1144030863249358932) (lf 2023575) (lf 2023575)) (node (lf 14967087323) (lf 720660606197432346) (lf 14967087323) (lf 14967087323)) (node (lf 16846250171) (lf 6493974567954688507918) (lf 16846250171) (lf 16846250171))) (node (node (lf 123705863938193) (lf 1116985075893731368) (lf 999906878006476868) (lf 123705863938193)) (node (lf 103916399665325) (lf 810733699665920028) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329633) (lf 974928) (lf 70925010329633) (lf 70925010329633)) (node (lf 3514795) (lf 6493974574551758274586) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3244301) (lf 8707583863400931000346) (lf 548869)) (node (lf 123708011454609) (lf 1144021519011135528) (lf 999907975236288582) (lf 123708011454609)) (node (lf 139100906021021) (lf 8412553052910864777244) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101321437) (lf 14899634270) (lf 15101321437) (lf 15101321437))) (node (node (lf 106507) (lf 3350935) (lf 8707601881097975398432) (lf 106507)) (node (lf 11879653541) (lf 1035935129564659776) (lf 11879653541) (lf 11879653541)) (node (lf 1728707) (lf 9150539916047970631720) (lf 1728707) (lf 1728707)) (node (lf 15906726115) (lf 12013535312) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893319) (lf 3473779) (lf 8707655926492527198244) (lf 10268893319)) (node (lf 4362477613) (lf 864776900026302492) (lf 4362477613) (lf 4362477613)) (node (lf 13893165199) (lf 8412724209487914467392) (lf 13893165199) (lf 13893165199)) (node (lf 2023651) (lf 103363488743436) (lf 2023651) (lf 2023651))) (node (node (lf 8117414157133615939724) (lf 1026927927625547800) (lf 15838576720) (lf 8117414157133615939724)) (node (lf 3825639449) (lf 1035951069262037088) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 792718200235491354) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492573) (lf 8707583856803861233678) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1204363) (lf 3408153) (lf 129752707727386) (lf 1204363)) (node (lf 55528894308389) (lf 107214061240366) (lf 120954869743696) (lf 55528894308389)) (node (lf 1564735) (lf 9298122869240100470812) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426148) (lf 1062947930162167856) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7527046286980976582794) (lf 3195211) (lf 8117360113933724549152) (lf 7527046286980976582794)) (node (lf 59926403915789) (lf 139647305891912) (lf 59926403915789) (lf 59926403915789)) (node (lf 98530627489893313900199942) (lf 837764093523214380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1135037413930598604) (lf 129750962987116) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 17044376608787) (lf 3359103) (lf 8781541981979301953572) (lf 17044376608787)) (node (lf 864788446912512144) (lf 1116979578671136798) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 51132995625029) (lf 135802974158899) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566549) (lf 8781442889593360089100) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357615247) (lf 878300893853155356) (lf 7305793455477668479024) (lf 88521357615247)) (node (lf 16711622809) (lf 6198817663272125448220) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218715) (lf 98416626499610) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 107761669537806) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1613957) (lf 3195173) (lf 8117450182627737239578) (lf 1613957)) (node (lf 8412490009117514285188) (lf 1008913530995081268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 7084324430306089467934) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 990899682174271556) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 97316511015053) (lf 3539287) (lf 8117459193125526880288) (lf 97316511015053)) (node (lf 846773498580074636) (lf 1135024766928781398) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925325) (lf 9371900847131911159852) (lf 1925325) (lf 1925325)) (node (lf 140203773452463) (lf 5903651734897633214476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888236557) (lf 102264246198330) (lf 103365904662576) (lf 18143888236557)) (node (lf 103916265447589) (lf 837768496401563700) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419007622332438) (lf 135799081926668) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1040503) (lf 999876089399083020) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140627843104918) (lf 1116978477548462108) (lf 8707854091473201627184) (lf 8191210140627843104918)) (node (lf 35738222026781) (lf 8412471988117571960860) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701911) (lf 11006271524) (lf 69825498701911) (lf 69825498701911)) (node (lf 1148555360443547838) (lf 8117414147233648443406) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 8191345245313766752282) (lf 13355835527)) (node (lf 15503515783) (lf 1116999922454822970) (lf 15503515783) (lf 15503515783)) (node (lf 106115691323553) (lf 9372080983420424912926) (lf 106115691323553) (lf 106115691323553)) (node (lf 16711999657) (lf 999907975236206643) (lf 16711999657) (lf 16711999657))) (node (node (lf 3557007385) (lf 3359079) (lf 1071944680835235872) (lf 3557007385)) (node (lf 131403519221903) (lf 1117019164512288870) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832738445) (lf 9298167915131978907694) (lf 14832738445) (lf 14832738445)) (node (lf 8657707057) (lf 720652911562194956) (lf 8657707057) (lf 8657707057))) (node (node (lf 6241361933) (lf 139647641542782) (lf 12617515068) (lf 6241361933)) (node (lf 1515687) (lf 1026926277821235264) (lf 1515687) (lf 1515687)) (node (lf 136354475983060) (lf 882803942785318926) (lf 136354475983060) (lf 136354475983060)) (node (lf 8389615723) (lf 6493947546356924235790) (lf 8389615723) (lf 8389615723))) (node (node (lf 10625756967207516209176) (lf 1144001176099864606) (lf 891820486949388356) (lf 10625756967207516209176)) (node (lf 68723570745373) (lf 6862972507520915324956) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265145767599913156766) (lf 12013928496) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8658067521) (lf 8191345238716696985614) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 738675006653104154) (lf 286739)) (node (lf 8265006124671490523280) (lf 864785695783780396) (lf 8707854103567829532742) (lf 8265006124671490523280)) (node (lf 106115557073053) (lf 864776895194464284) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709958095008) (lf 1048627) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1171595) (lf 3547567) (lf 103364830920736) (lf 1171595)) (node (lf 12416589993) (lf 1135014321366990912) (lf 12416589993) (lf 12416589993)) (node (lf 11953868501719538221060) (lf 9298167911833444024360) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1941613) (lf 1062970465587003443) (lf 1941613) (lf 1941613))) (node (node (lf 14429708439) (lf 3424633) (lf 7305757420083579682852) (lf 14429708439)) (node (lf 106114751783085) (lf 1026906486611935260) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978770998018190) (lf 9298276011418640646208) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2056403) (lf 120955675049996) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454287) (lf 1134990678310223896) (lf 129757136912476) (lf 18144022454287)) (node (lf 3825541145) (lf 1117018061578109028) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 882803943590625306) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 6493992582353198022670) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597587) (lf 3162395) (lf 7231916395095520575514) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1116988374428614702) (lf 129750962896976) (lf 88255274378863047984037892)) (node (lf 4228341807) (lf 9298167905236374257692) (lf 4228341807) (lf 4228341807)) (node (lf 15369789637) (lf 882808893070671932) (lf 15369789637) (lf 15369789637))) (node (node (lf 9961593097067773902854) (lf 3211601) (lf 7231970441589584003104) (lf 9961593097067773902854)) (node (lf 11068532865974057410572) (lf 1008922877850550356) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 963883583311200390) (lf 9371783753541599313964) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9298226494919463764140) (lf 5682236762817187397644) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85232590957988797898440714) (lf 3539327) (lf 1062939679261327396) (lf 85232590957988797898440714)) (node (lf 483379) (lf 92368640999464) (lf 483379) (lf 483379)) (node (lf 7852433477) (lf 1112473779751305228) (lf 7852433477) (lf 7852433477)) (node (lf 16980582645) (lf 7305793435686459179020) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606352326807) (lf 85771235688476) (lf 8707746005082144538672) (lf 122606352326807)) (node (lf 94905178124558541550665754) (lf 7895918118056491204636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218701) (lf 16577200160) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548160517701820) (lf 122055320911886) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1105927) (lf 3408169) (lf 882790197950447642) (lf 1105927)) (node (lf 1368103) (lf 1116991672963498036) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 8264916051025648255006) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1112518863486812228) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 3277149) (lf 999887084515360800) (lf 10805715085)) (node (lf 1062952877763625100) (lf 1026943873429831776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925327) (lf 9150593961442522431532) (lf 1925327) (lf 1925327)) (node (lf 1144045712696787118) (lf 7231817308207136849932) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 4093878299) (lf 13087408200) (lf 120958090969136) (lf 4093878299)) (node (lf 1098981675520925874) (lf 1026919680751468596) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967038103) (lf 999897532962947084) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 8191345237617185357836) (lf 2089207) (lf 2089207))) (node (node (lf 18144022470681) (lf 1144000076588236828) (lf 999895882890199088) (lf 18144022470681)) (node (lf 68723570860085) (lf 6420241642551826022428) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 846766893926080548) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023841377) (lf 882783597659455502) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11342585991) (lf 3424567) (lf 8707863086577828479002) (lf 11342585991)) (node (lf 10920724719606218145828) (lf 1144021520219095098) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115288670369) (lf 8264916056523206393896) (lf 106115288670369) (lf 106115288670369)) (node (lf 15436906664) (lf 1062958371697426502) (lf 15436906664) (lf 15436906664))) (node (node (lf 10182836931263069306884) (lf 3539303) (lf 108862657576996) (lf 10182836931263069306884)) (node (lf 1071961176731410598) (lf 1135043458626453624) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465223) (lf 9297996781644673400884) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 8781370831999322030092) (lf 958563) (lf 958563))) (node (node (lf 103914654638235) (lf 878297595049787416) (lf 122058944790596) (lf 103914654638235)) (node (lf 1466535) (lf 123154966773832) (lf 1466535) (lf 1466535)) (node (lf 136354475983000) (lf 78073312182286) (lf 136354475983000) (lf 136354475983000)) (node (lf 17114833147) (lf 8117261024846317568014) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910169) (lf 878300894658461736) (lf 1071964470836330564) (lf 106113677910169)) (node (lf 95509714830349899919622172) (lf 8412499009715336232988) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371950412022486253726) (lf 13154803780) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926620958785) (lf 8707863079980758712334) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 8781388854094412939290) (lf 1138821)) (node (lf 11208532131) (lf 1026927928967725100) (lf 8781650087062056714310) (lf 11208532131)) (node (lf 139100905971885) (lf 9371810766343270563868) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789603) (lf 846773490995847216) (lf 15369789603) (lf 15369789603))) (node (node (lf 1206980094170578948) (lf 3260741) (lf 120957017227296) (lf 1206980094170578948)) (node (lf 33538393350181) (lf 116561319460936) (lf 33538393350181) (lf 33538393350181)) (node (lf 1026937276964839618) (lf 8264925065921484406828) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7315693613) (lf 1071977665580089436) (lf 7315693613) (lf 7315693613))) (node (node (lf 1261038684137005078) (lf 3539321) (lf 882795692287361060) (lf 1261038684137005078)) (node (lf 106114751766697) (lf 756691608480841758) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 1144037459110920264) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 9396289548) (lf 1728691) (lf 1728691))) (node (node (lf 52229017165839) (lf 711654512359882780) (lf 130856782774366) (lf 52229017165839)) (node (lf 12416622761) (lf 1135043455203901560) (lf 12416622761) (lf 12416622761)) (node (lf 53332555767837) (lf 990890334647713818) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852565098911132447113276) (lf 738668409583337486) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 106501) (lf 3326235) (lf 8191147086930162090010) (lf 106501)) (node (lf 99517145063587) (lf 1144021519413788718) (lf 999920072146010204) (lf 99517145063587)) (node (lf 8523341871) (lf 9371972895929856196636) (lf 8523341871) (lf 8523341871)) (node (lf 125909316706469) (lf 990895278289027123) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 96217938927759) (lf 3342675) (lf 8707709967489032486944) (lf 96217938927759)) (node (lf 130304007577765) (lf 1117009265149542484) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453701) (lf 8412580083304722071596) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960495) (lf 6493893502061884063756) (lf 7449960495) (lf 7449960495))) (node (node (lf 120407194820755) (lf 107212853870620) (lf 8781641061171104284708) (lf 120407194820755)) (node (lf 1532083) (lf 94567664255020) (lf 1532083) (lf 1532083)) (node (lf 14832804037) (lf 16577036300) (lf 14832804037) (lf 14832804037)) (node (lf 16980549861) (lf 8707745985290935238668) (lf 16980549861) (lf 16980549861))) (node (node (lf 87421577519247) (lf 963856091493089308) (lf 8191246178216592326704) (lf 87421577519247)) (node (lf 138001528610971) (lf 9371657643955939688476) (lf 138001528610971) (lf 138001528610971)) (node (lf 9298167940976811344076) (lf 1112496870838009888) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023726687) (lf 7231916388498450808846) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4765048839) (lf 3522857) (lf 8707755000186771390490) (lf 4765048839)) (node (lf 11342766243) (lf 1144013270727770164) (lf 11342766243) (lf 11342766243)) (node (lf 70922862567457) (lf 9371783745845017919518) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040911075) (lf 107760730431556) (lf 16040911075) (lf 16040911075))) (node (node (lf 792721505079378060) (lf 3211615) (lf 8707854082677108604960) (lf 792721505079378060)) (node (lf 61026184060943) (lf 1135030264486920288) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 9298276000423524368428) (lf 1925339) (lf 1925339)) (node (lf 7449976913) (lf 8191048000041778364428) (lf 7449976913) (lf 7449976913))) (node (node (lf 51131384569883) (lf 123154967126112) (lf 11812208688) (lf 51131384569883)) (node (lf 516153) (lf 864793392700719162) (lf 516153) (lf 516153)) (node (lf 14430150809) (lf 98415686975500) (lf 14430150809) (lf 14430150809)) (node (lf 1693423836756623476) (lf 8707863078881247084556) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 53328528793625) (lf 878297595452440606) (lf 8707746011679214305340) (lf 53328528793625)) (node (lf 35738221977645) (lf 774704902646890524) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025195735) (lf 135800692539428) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023808577) (lf 8781532962685419290638) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11342651525) (lf 3359035) (lf 1062934183045595162) (lf 11342651525)) (node (lf 1333096279248805924) (lf 954870336271843392) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 869299194305052832) (lf 9150368779262130241576) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925227) (lf 108860242059334) (lf 1925227) (lf 1925227))) (node (node (lf 10182981059645553131524) (lf 3285391) (lf 129753378816036) (lf 10182981059645553131524)) (node (lf 1071961176664227982) (lf 1144052856904466556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6375989319) (lf 9371810779537410097204) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 7231862344203410636812) (lf 811059) (lf 811059))) (node (node (lf 121508719730843) (lf 878307490654584856) (lf 13288210502) (lf 121508719730843)) (node (lf 2023615) (lf 1008922874427998292) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 1112518859862933518) (lf 6241869851) (lf 6241869851)) (node (lf 17114816747) (lf 693632416530776078) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677893785) (lf 1008898684836642856) (lf 8781641078763290329156) (lf 106113677893785)) (node (lf 106115557187757) (lf 9371729701549977747484) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690051105) (lf 16577511494) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227907) (lf 1062927585975828494) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 108861986488346) (lf 1138823)) (node (lf 55528894275619) (lf 1144008872681259052) (lf 1071965571556163654) (lf 55528894275619)) (node (lf 9298023808194401697964) (lf 8412670146501176623132) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 55531981545509) (lf 1112497971423395888) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 95118293082253) (lf 3211591) (lf 10738466848) (lf 95118293082253)) (node (lf 59927477755949) (lf 126456924258376) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172895966150788) (lf 810742495758942252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127639781) (lf 135804585246814) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 12416458905) (lf 3391869) (lf 8781532974780047196196) (lf 12416458905)) (node (lf 7084346957107568115856) (lf 864777999537930270) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430134419) (lf 9372081013107238862932) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 792710505600253964) (lf 8121131109) (lf 8121131109))) (node (node (lf 52231030431759) (lf 774704907143184412) (lf 15972958318) (lf 52231030431759)) (node (lf 12953526425) (lf 7084324427007554584600) (lf 12953526425) (lf 12953526425)) (node (lf 12839366271999406669852) (lf 1062947928685772826) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067049149) (lf 8781388847497343172622) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 565253) (lf 3211553) (lf 7305757414586021543962) (lf 565253)) (node (lf 125906229502117) (lf 98965375221812) (lf 8781713150650979549278) (lf 125906229502117)) (node (lf 17114341567) (lf 9372080982320913285148) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 891820490371940420) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600842271574581174410) (lf 3408215) (lf 8191237162221244547104) (lf 7600842271574581174410)) (node (lf 103915460010125) (lf 1144030862913814612) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175328519692063621130) (lf 1135001672419442732) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7449731119) (lf 8117206980551277395980) (lf 7449731119) (lf 7449731119))) (node (node (lf 8043618171440365453450) (lf 94567664803884) (lf 999889285820432420) (lf 8043618171440365453450)) (node (lf 3825639461) (lf 1116987275252531244) (lf 3825639461) (lf 3825639461)) (node (lf 1761367) (lf 882803942651101196) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 8707754992490189996044) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218043535) (lf 1026927927893983260) (lf 999895880608383024) (lf 122606218043535)) (node (lf 1126004372998078618) (lf 756690504137375772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298154428528259072156) (lf 1062947929088426016) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 140204578824383) (lf 8191147080333092323342) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1368199) (lf 3440943) (lf 999883785980477466) (lf 1368199)) (node (lf 11745419427) (lf 963877535123947578) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288241696) (lf 9150611968144450551838) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407143297191) (lf 108859637760070) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403111059) (lf 3375461) (lf 8781650066171335786528) (lf 10403111059)) (node (lf 97318524477583) (lf 1117018065000661092) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738501) (lf 8265006131814288850990) (lf 14832738501) (lf 14832738501)) (node (lf 7449747505) (lf 87970325725196) (lf 7449747505) (lf 7449747505))) (node (node (lf 33537319477261) (lf 136349106659448) (lf 120958896275516) (lf 33537319477261)) (node (lf 417815) (lf 1135009370343440442) (lf 417815) (lf 417815)) (node (lf 16711950549) (lf 738668407637180430) (lf 16711950549) (lf 16711950549)) (node (lf 2040053) (lf 1062926486464200716) (lf 2040053) (lf 2040053))) (node (node (lf 10625756950164884652056) (lf 1008893187278503966) (lf 8781641074365243818044) (lf 10625756950164884652056)) (node (lf 68723839311917) (lf 8412490002516081475612) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699612319) (lf 1112518861339328548) (lf 140202699612319) (lf 140202699612319)) (node (lf 8658067577) (lf 8707754993589701623822) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 92368641507460) (lf 3195197) (lf 7231862355198526914592) (lf 92368641507460)) (node (lf 11879653543) (lf 1008913531800387648) (lf 11879653543) (lf 11879653543)) (node (lf 565315) (lf 9297996775047603634216) (lf 565315) (lf 565315)) (node (lf 7449960547) (lf 122057803939920) (lf 7449960547) (lf 7449960547))) (node (node (lf 5838675991) (lf 3482023) (lf 7305703376888051138596) (lf 5838675991)) (node (lf 35737416622121) (lf 774704907478728732) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989263) (lf 9372062984415078187066) (lf 6375989263) (lf 6375989263)) (node (lf 2007267) (lf 8707601870102859120652) (lf 2007267) (lf 2007267))) (node (node (lf 121508719730829) (lf 963853892469833752) (lf 130855172161606) (lf 121508719730829)) (node (lf 9076653869361316282518) (lf 1008923973939626070) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 1112477079225761818) (lf 14832853203) (lf 14832853203)) (node (lf 16846119099) (lf 6936696425724523053070) (lf 16846119099) (lf 16846119099))) (node (node (lf 123708011454621) (lf 1116999921246863400) (lf 8781713136357328388164) (lf 123708011454621)) (node (lf 103916399665309) (lf 8264952078723155656732) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010313297) (lf 2023504) (lf 70925010313297) (lf 70925010313297)) (node (lf 3383707) (lf 6936696432321592819738) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p34460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c9698607038a158400b84c9005612642ad84d1003e12bc046931b1d8e3b5c7578ed11da63b3c0cb9321896e276a98dc12101224c3e0ac8ffaa60b4b342b08385260a0814101930ea60b132426c85bf260a4b4e048808d25a60244046931aa63f0544800531d812202340ff840b03014b462d881ff25a14c6e0ac814502ba3b5298cc335081a0e5439d834ea5a3024404692d0a62f1f4c4b35313812202340749313031226aa989c0e901d64c4a98ac091011a060c4d581cf25a54b9e0e792e6a62726ac20c8a3aa62324a44854a8d8fbe1fb454652f387221d14979530f92c61f8c4a5485391fe214a436c36110da1ffc986c84d04e94c2e048808f0bb60712984c091260f0cdc3bd83bea60b1f7c4e553038fbe294a500c7df140128ce3ef8a32a6032234487c911121d4bfe22585490bcd4bf63ef87eb15a94bee3f592f98fa62b621a9c33506a54bde97487eb07094bd63f592e8a5e709d43ad92f190a623fc48952ef866a0e541a752ed948a260407389b8a5d7039c4d552e98fda29f2973c1291ff54b9652292e387221d141968723044228ae3ad8345145624320e4c44b038507160e2837503914b4e969816725c3054476352df81da271296ec1df25b7201496cc91b107d4b5e4e28a4f01ce262a96ac73b0f594b4e048808d1dd2053480252b7887e11e2414c829022d4ab646188eb91fe23aa480c7ff12021be2515c92110cd28163bd87c693fb1ffc436836093e32234428c91110a1239e49488e6905320a4488888c870b0e144fe8a0513e24b3247ec8ff11f927c63a685650aba27dc3f887e513e2280421f876f02061f1a502ca050fb24ab44fb4385870a28ac57887d90fb61f345688a8915da257c26c84d10992023c046802b004e007c00b820701ae4b343398675073e15842ad84990a4612bc95b4a2b945641c496987db255a29f2969cad9255b159496650718fe21f645484a2ba59a15942ae856314562b0e4b387d912ad28ae26c84d10bca0244047808d253a080418a811d255a07140c18a2b0fb2273c4f38aa71592074c28885c9219d28ae26d84d10d9e13642f28091011a26e44ef8a2b15b22b0c35e85cd246a3d640aa9070a5a3104c0c34385870a4b32961c71106fd20ae1c78275022e214c47f882aa53f009c00f854f035e04421c2c385253e10fc048808f003e005c1cf811d024201fc0e1847908ea0c6c18a92d125862b443f292d2a5a31d3c26d84d10f8e1f2438892d10d994b4e014801713c22864576840d0826293c12189c50442074c83d410389b21344048808f005600a400f80170bce040c0f781c2870b4a7c21f84d10056007c9668205073e15942b0855b0ce619d42578479158a2adc30a82f924a628bc128874b0e9e0244047811d038627840808385109a1ffc45e925b0b861f1c3e4871125a319741bf438584ea09c41c2821d149e4b3e39f8350a59b007c00b8080a59702440468182a58b103c191529fa58a4a7a964c74f08921f1c3e4871105c20dfa963c56512bd4b1600f8017257f048404052b981ce291294fc74f253e112495c92bb257e1dbc3e392c389b21344048808f003e005c040811d0aba070c2f352b9a53e007c00b92b92583159404052b988921d3c54487e715da1dbc3e286c70ce54a7e95c8327253d4ae6047808d003e005c06b808106424ae495d875f0ac64ab495e92bfa57e1fc43f28a8ca57f29f43f38ad4a57b1dbc3d482bb0f594aee54487f115a14ae6264802b002e15942b086730cea2a2424c86150fce2bb43b787370d461eac159864ca56f1cdc30a875109b613440148017062a0c6c367866106de0dcc38c84750f3a103495ac2430c9920b63fe882ca5670cdc3a7877b0e314ac61b68718a55f0cd41a64351866a0d42956c4d90992024404685b70b72060420d841306414a7e00f8017253e01fa955c599229d4aa68d7878723554a9e04692a5a1d2454c1538f04a5470aa48a352a1885e1da41d6c32f07594a7e040929d811e023409080d685e71dbc3e242f185e20dcc179529b842e09a294cc897104323dc41047b38b0604ea1a5c33506951ebe3d986fd0f5d49c619b87750779222619b83b888f70d84938888888ef11ec1b28476a52f10fc3e352958a9a12ba949c08d058613a402480a491e723cc44ac90911294a461b98472a4ab012c92a528f922221ba258c48509614a36046804b09c60292945c2b50149218647f8860a4af0cec08492568207041408185e709b200ca944c08f01794a1e04780bb017a01fc03e810f088e0e8c92b47f98132201c3fc889509214a1607583f2a5072024940c8f7119d49fe23f86210082124293ec68509b9212e46c884aa4f7161438c527985ae02c293bc58909b9497601c925d0133021c04c40b1811202c293ac023003649ce148807e92070e7c23c48bf8df222fc4908902913b246444e5271925221b2937c43b05ed49b6142807ea4d701540585269851a01fa933c44b0ede4962932c803101f2464407526382320dfa930c919105d497e418891b102149761178849900e2424424525b8a2e151292cc74f0bb61f1a92bc75104ba0dfa2dac50d0181101e20385b503154956271849aa4a71d3c363925184ca1982927c6bb04aa0b72926c6110c4d492e04f81f5031549261c1832d04520f5c1a2427f851e09fc1bf52478c2219423abc7450ead) (ReplayFast.packedGroup 6 0x29c42578499150a29d453c830d1502128c54885ef091a17348f141d1830e284c1c284db09921f4c548876f08b61ce42b085ab0f5a1ea44ba85150c16074433286ab082e106c9758a3a8a2b15844ba85ab2629116e3b7874f09b61364264802b004e29d422d8a790a46040428a85c30c0e27dc1c48a3b0e761eb43d484170d560cd4298c62d0e31145653a845b14f2145c015802709b2148c39087550e8a024404681d1117a199439d8a8114e215b451d848d07121d6c48687fb117214c42c880ed135607e40c1445b8e421dbc3a787450ab6176453889750f8e27040e8839306ea196c332875b0aa22a044868515091a1fec45c85310b224c4a0c3ca13070a1fb40c387fe870702440468382830f024404681870cd219940e883838c0e182c9698aa683a31dbc3a784db09a24b920c3c4db09b21344264808f005600a4013801f061a199c5508187252a196c4e041879d5e29942148add0992005c015849b0ede29f437f87010e361ce439d9253156e293c517848d07860c0c1c181870c1a16c43d2930b138a42bc0e889e087071d3c2ec87c706ea15420c3c383156e02440468ac50ada145c0c3886710d61fec3fe888b1176116c29881cd02ba2a9e0c189c4830f02440469249143203b44e281f90836061a53ec76f09b6132453e85610b56262c3d687a90d56105c20d8a4f01ce271253ecadd0ede1d3c26c8091011e00ac0138ab7091a29f43e388bd0896148c4f0855b13160754553860d1f0240040ce90be954f2adc26d84c90f5a1ea4355841708364b7c5274a7d89b61324303860b0f5a1ea4355841b25a6271245ec76f0e9e1f1c4e0836d0cae1c62186c76f0e9e186c335872f0abe1564291830d0e321ea41b686070f8d1ffe3ed87ed14260e1426d84d1099200ac00f801715e2199c2b2855f0ab219a424d8aa709621b245758993157e2b2457187490c221cac28b84a301fe12342a391e5117a1b543ff88df0c49284e509907109a20e1450992bb0e9a1cbc333802b09b600a4334861b011e4444366844904b20a441764a13870a284c3348ed109b61344047874f087e0bcc97b8a4584b20c4c1764a1394fa132426d84110d56005c20680290496104c1fd83c101222b0c5098a4515a229944e28a4f15ba08a434b9015225e04a430289e12562421a522c7eb14c22914566832f0e46475a509ca190fd6284a561c38514fa132426d84110d56005c20680290496104c268808f0e9a199c56192f908ca0a0417686cd05e64bf49538a130fb2287a97ec6e70dc61b7491652fb824201f297cc017070a0e7426c84c9011e023400f847901ae10fc03e85630b72255c96987d9139d2b0e26886670e9a136c2318313063a1b341798ac294570cb45154eeb865e10c40948eea94571c8c5154eeb8e8a0e4c07d8eeaa5eb15342f352ed8a661c62974c43d08f14ac60f8895ea3af08a4515c745071228aa888c76f0f8a4ac43b784d909a2270497f87c4951b1c3c3d64a7d870a29f419a83970e760a341a64a7d870a136c26c84d10992023c0158029004e2a3453e872f0cd24ba488891d720e14ba6397874d0cce1dbc3d5830d0a461524972c7c7138249c622486cca3af023418b828d058d444600b84c900561264048927109b600a4355824b0f564bb43b787d9143e2b8c5538a6d14ae2afc1e58697091a475a53ec38525760e7453e8ad10fb24b945784a7d870a4aec1ce8029002e4bec53e843f08e60c5c1259110a5774bd495d5111812249c41c2911114fa2b443ec92e915e129f61c284db09a24bec3f687eb0e9e1dbc53e839d087e1f14239831325ef19943665111a5ee132426d86ab14ca293c56e911114314bde3f592ed8992136c3558a61148a2b34509911184520f2c34b9110a53b0f2c8754a8d8e722a342d987ad0f5e1dbc94e8ed1a5f63b4294ec38509b6132404686690d560a34163831720e341c453e87db15b12a3639c838509b61344264808f005600a4546929d0ede1eb43d58533061a4ba695d839d25cb10fc239831d12bd0c363a786670cd2186c355871906da0dbc3e286cd061a0bb294eced10ac64a743ec92eca53b295c4e780e713253b4656887d915e12a36546876f25f52a3639c92f50f564bec1c2839d09b61344264874f087e1f142398313062e150e36686650d550e161c287eb0a8527de3a2872124b61d6c98888bc8a873b445468543259a0e144fb929d25f20e7c21f84750782104420692e514254a761c2854325d13b462a183851da24bda947c73b06a13bae0d08361251e20ea772ca5701da2afa768d2cd0402150c1c287eb12ad3ac60b48ed4951b150c97e8384946700a400b92ef06a210241234a0193721f844e54543a59a0e14048808d0a8607e40c185b114024c745464a01803e005c03f929d05f24c0c3918a01151a0c54979825114653abe222930893831d3c3b787c28a874b342a18eaf1335150e966855b0ac20e143a28391260a3abc4d989af136e1c843ad890b0ffe22f42a182031269150e28b87450a86128c4e087511d62265c080925b0b8617344e7876f252e1fb44d54eb18122023c0e281050bb6070c4e7843d0fae26aa2a1c091011e151c2a181010b8607144cb4eaf8ac2005c264802b0932156c268801f095e0244047808d02424b4c30381c51d5e05140a68eb11dca3b8c7758ee7033a4c82757c0910242)) (q (ReplayFast.packedGroup 6 0x114c0f14a658906011c24d4a61805e137252bc7c10bd5294e3ba83ba949f122438c487f923621fa526c39f08e129262fa85a0948b0e74239488191ee2202406c887101928fe29b85b8908723dc4214a3b9236232a517d2810b41287e02d80c09433023402d80c30175284e24184e30096190c24d4a05811e016c06480ba940332ec04f8b6a93cf1d4c3a785ee93c7131426089e18ea61d3c2f249df867a09224ecc147131e036c3fd483591ee20d24e7c047010126f617686d2936f23d446849ab86760ce401949978cb612c2432c8d910c91d7601d875c9327009c00c84e90151263e043803702b2025a4c0c1ad03620dfa47ac8d911e917b627180a88bd317b426685e892ff133c26b85e692f31d3c2228a048f8f1d3c3e34971808e12724b3c7650e8e1f3435e87b892c70cd41cc834e87730cdc1dc495f8c1216f24a8c65d04d122ae45584be928f219c45749318076026445dc5131173203444388b489a318342de43b988860ee20e7c4d90992023445c8931040e07ec2de84d1039e22ec4a3815702aa3c624a3cf2102a6468a45dc091011a22ea0e7c4d1117224c40fd820722ae272c49381cf126b0e8421f847289a322e4498820703f6455c26889b90fca272a268c9351172455c232846b099224c410384d903f616f40f882010206024426889470e9e25448a785970bea166455d898f13c629a40948d89206e4a7c2f3837f0aaa093c7758aec92a302444ef896714c1251e49a88b922ae1324498820709b207ec2de81f1128e25443e68ad892a302443e7859913ce29b40949034928f22e4498820709a213640f885eb01222b544f18a6915ea04a42e59036926b22e42648931040e13640fd85bd03e208042688eaf07ea17ac49a89471396263c0738a52928f455c0e785992572260249ac091011a023c7de8f21206a47140ce814d132d24c645c915712c624c40ff81f31272183449a809112e2166c4a8895f128e259e094901892bf3abc4b387cb0abe257a4b8c93501220234790814d206924c64b1915711721364264895712621f3c1d08967087e11cc4b885bd255624d24b8c17d229a17fc8a7493192be1f844ab49279402271245dd02d1d9605ac81a48b9820642323fed311124d040e8ab8103039a116c0c3896288b7023404780d6839f26e43e789ce8207073c0e6808d011e035c4ab845b020624c40eb87fd1171040e45d897108b6073c04681cd0f06136426480910206155c2db8182820713642688103087e179245dc1cd0122023c0e288bb117125c6047808d039a035c0e7878309b2132449a85bd12e1116e0e7808f011a073406b895712961fa48ab41cf839a0234047845b12f2264c45d81cd12fe073c303808d011e035c9658934839f0734046808f039e035c498497f92fe13644c988bb09a207344d58479087e26be2ad85ee9357455c1ce8384932725fc45c498b887e0e8423c4989851a090a4b8c091011a25c4765816120690ebe1978129075d261619783ae92ff0734047845b011a1ff44bcc0d7129525d61b4836503851ff6048808f0ff9116e0e6808d011e455c3e8845b2616035c4b3445b88b622e24b8c14702963c8245ec929124d116e8ab87e3031a0734046808f01ae4b1c22d48b9839a023404788b89177024404788bb206e063c7df48bb8122023c0c881971ecd22e606b8938912715ec0ce812c91170dd423c487783fe11da435c5430131219e48d88928fff14dc24c47fd887a11e41b481c28ff704b43d4d26110051d7604b848f0a872034443889a8a2b2284484881288b724e40ea8930869b24a443b430d8e8a1d720e8c10113ed061e509838509b61344264808f030e07442af87390b560c341a64383887629121a6d2d108b61454969430d8e9e1dbc21f87ad0f52291417984110a8507461c28187073a284c96881d10e9e1dbc21f92970c0e182c23c831d25a624d20e8ca13030e4b441c284db09a2074433486650d920d341c192d70fa60c3228ac207262e257a22dc9c50fa6273a1c1c385030e284c2ad82050706104422d8291040a0e0c1ce84d909a211e421e85ef051a183c3d392fd254d116e50c87d3143d0e0e1488476869b1cdc1ce8335081a08f41a641d1870a061c50992d103a21f4c4e793191dc90c3655f89cf01d2264a0e8d2d109b6134418683830d92116c98c85150ab21ff43fd8ab1157e2a540e88aaa8ffb134426d86c925a226f44d789cf03a226da3fdc0e901da25c228acab70a2a27121c1c02b0992005c24f92d10cce2adc56e89c5154212341c1851581d2262a1c1caf1031a13642688091011a156c1028ac50bde17348248f35028e42fa186c091011e0c343338382861b136c26886c908b64c64186899314ae03ac55f430da5a2116c98c830d0cd6156428a81d114922ac407589848a2b25fc4db80e91555116e2b2866a861b4c64186438393c20e0c0f981c4861b28fc54a80eb12f10746268802b003e14fc25a84c9002e127c968866b0aca4c6418684a30d720742186ca4d156603ac4c441d1812202347a091e520b212340a689b2830f061c509838509b61344264802b003e005c0e889d924ce2a443e98a890cce157c2ac866914e212bc24c8a850d9229d453c8a8109461ae424691e483a3061c509838509b6136426884c9011e00ac0148027003e005c0c681d11512199c2af85590cd2) (ReplayFast.packedGroup 6 0x1454928464794a64d0a31ac4e50c8e18d499e5349885a0c2a9a3c58b0e314d160668a3305ce02f40d881ad130209fc2378326a687139435393418f422afe3cd8af1157e1c6299fc4e50c7218b499ecaf10b7a16e43cd92eca677110444753398d0a0adc355533782ce14ac3ae5335833a02ba37cc50d14311a0e3b386f90d054cce2478af901d62d2a975c04725d54cc6064805b25f54cbe13f807aa65b18ec532532b8a56123a52bc2b714ad4ca631d91a2916f0134324849e8a6318e429848738c4e22dc43953278982133c355480191d62002992c0bb00c60dfa991c0cf01494c8641a84bea63b1874355531b8d0a1aaa98bc5350a761c6252bc04501aa0a141918f8106520b849318a56a62b15d42cf5263823e498a989c89b2623203404b530b9006025a984c63d048d4c1631e86aaa6071ce43d652ff89c218ec35552f980920ad405052f7851a01ea97ac51d01c54bae030807ca5cb036c0a8812c821b0dfc084810d00654b7e41a8815015d4b6606d812ca5af204405752d18d2a168a965c02100f94b1e32d84aca57722442bb886ea4ef142493b52b980c200ca958c557095d4aae26080a2a54f0484041529f8c86299294bc4e30096028a529c21914a54a5606a820ca5171d7c536528785220c9a369c6d30bd249ae32792678a7e12aa497c87d125d496e0b3809a8c9712f42d046378c6e192c38c45418a56124a28cc5290a82037428c52478fea24b2801c57701b604ba7ffc045050a01ea52bd00300f5294e31886570c3528ce06682e70a1a02fa10fc21f0fe5276628380670181265e1468080925317ac490c77b088a0eea48fc2d724a1246e0ce8893123300240574911859a2bfa484c50700ce02ea483c05b250d1d76043875c920b022c4ec47f980761fe23fdc0370ff523fe1ca8a3291e311fc7ff48e38a12295a449c08b11252386281929491bb023494548d98e92491a329c7490ca519563a486548ca31d24328448f88fe123a249c47f0925124623f849087630cbc1d845458e96151246ac74b24b51d663a287588eb71d143ad45478e96151a3ddc7470f751ee63a387b889571204255412b811604aa097c08b025d129624084a489531204254412d811604b2059c08901650d161968344815b022405640af811202ba253c481094d025e04380968137021c04d409d810e0272447c33714a5221e282899690fb223c43e4863911e218a42bc88f10ad1be648886f88feb24443fa4885910e221241bc887106d2066443881890e3246c43840139236004a423c91b108d016646e8058918b237446248a391ba228a45bc8ff11c5216e47f885a9153248448f48a79242238242cc92110b12176494885c907324a441c488391b2220a3fbc9090fed228648488a090df246443747f392321fca452c91911a91be648286f890e7241c37c468391e21a0a28cc8b70a3112fe45484be90e3229c25f486f914a12fa1b0c87306c1200643883608feb21bc1b0405990020162009c7f500251fde3fb80128fe71fcc009525582da028c262813aa4a313ec044926a92e3120c4b845ed811a17b24b3c43712cd0bce3a782f28237046c94f52498e9e4a5a3d9c0910f6504f6048813c8273024409c413f812204fa0a0c091028112d624284b4895b121425640b9811e02e22dac08f0b69030604780c08f871d3c3e143bf866e0efa1dec33707791f163a787c48277024409d4523890e148a053c08d014d02a604680a8814302340504499890612623e4c74f0f91038e19d80e2869f0cd41a751d78ea24942330c7510cc112ce24284b2895f1214257461b8912186a24bc483092d127e241849e893b120c24e449b8906126a10dc339043502fe04780be8177023c05d40a5811a0292051c08d014515463a98550817b143405e51a3890649523fdc087029a036c3fd809ca223183451f50bf8a0a1372578c58115e128fe26f8a3ea10f1824838c50325e940b616f837ea02b18bc31f8718a00711bc7754eaf81aa3aba7ffc03b054e18843fc4eeb80ba3baa7c0c46705ca0c9a78cc64f0cdd3b2e0678eca9dd7017c1bf4ee58a1215f430485e69d970234273817b0086028a763c2a721d53abe09080858522020e0418015010938ee39b87aa9c73120c26f8537009a12626c4c78d0b410936145837e848b093400d8244817b023c03282e901792bd60db837e95e315fc38c49b7936e1a72576c29306fd2a56576815f15292bb6773815320052bae1a080f690eb0d8444788749063246c4184ae3921e1d5a465d2d911952b7633a86730c2a198256cc72f0f552b56022828d04992b46372917c959b1b8c372920a8fff120c26f80470ffd2b265648ee11d9a052c7954ac99592051c0b09040959342cc0aa8ffe958b0a84783480592362012561ce391c760dfa55fc48709b92ade241804d093523de0b4814f1edd233e46788f7112d2ace3bc87c682af055c0af814902c63b520abcab302d6055c7634ab39dd2054c8024ab1813e2532555c6030b412a9e1b382ee91d324444744a0194023052550c023048d2a560a48ed2952328ec4574a898a4a16fa40ec91b10392a1642181e6950303dc40fc909103d20be41789191121230648888c094fb096417743bb866e0eea53cc05b01864a224afc57d12bd29d602d8043018601fa422c887108929b6346868b0e31287e0478a1e94d3))) (q (q (ReplayFast.packedGroup 6 0x144aa63c43d038e0da423a48bb9176025aa62c14728a5530e03394c18a0e12ba963c505258d52fe1cf8474a97b089411383f294c3298409f54bb8086028aa5cc015271952de18d8476a96b242c3ac54b38bf650f2a58c4fb28c552be27a8512a95b002c11554ab8f424672a54c165012d529e26f8496a94b2c24585848d161d528e5b78b77091a2e12a50c7210eb152662ed844b0f913276273817f0151127e59d8511166d013631b804d093d0f761ee83e107a233b21ecc3d9078e2f441e18bd4878f0f641e383cd1939328e1548ca2994b036c01b9499025d326e03384b087b32f4c64d83d9194932ee14e92a322a5328e15190f691df23bc65d8ca3078632b2477c8ef194a0f3c64e48ef87920f6c64d486390c623baa4fc03b0131246e930880f09fe246aa4ec8351165526e3168af0a6bb00ec9ae5499906a202404e54978e820d42495c76508be1e4c454892a93e310ac17f825113e1525627a80b2a92700fc24753cf8e464f3aa48c34d1239523e01d886b091d523626b84cd29171d443a786c895d7036c57547f988fe1fe2a44c14f22b9521e4079250a90b497c44954839dd60202a40c019002a0442a3fc69310dd51f60c685e6a8f7246409654798086033c03e547782ce515ca3ad2830b3d51cea2c84b728e322bc433932aa8df15d42788870a8db201c4028895115e123c28985250be216ea2e0c055095116ee2dd84c50b8151ae01d9414a8d301f403f825927654f0602193c0a8cf05fc15c80a6a8cb05c43d9546380aa129a997d263265d518680180f7079e168a972c57725c9517e2868a04a8bb233c2d14885910a234a41bc83711a5516e24788cf0b3d516625b9406a65f035499748179016205c04c8001015d515e01b8167012d51560aa94538076025a968c47f007614ac0b380971006201c404886f112a4a049688492a557010c9558a7893e30e2c4f854518a1a4a229e0c4e92781513e2868a78a89b02042ae84ae8d631c7c3ab46a98d52131c358544b8bb24922a24c5890279511e01989ab04be0dfa4f8c27513e21182a22c0fb03ae045aa21c7710ee61372a20c4370f7150fe17581b1017d50f625b8512a877120c26f84dca8731c8c3ad54378eda2612a1ac7270b361e4aa19c0670a0e4a2222fc7650f7110b6216845ea86310644b1542f8d0a1ab2a16c76f0f8d29262ba8a48a85715f428484dca85300e41538098a84f000404b5425856a02a2a11c1612806501a474c6770f061ab246ec6e122cd1bd602488dc8a8b23a446086510dea15124bfc97f0bca112c3e2486990a621a2a10c0cd03660832a0fc5ff22cd50762be9400a837135c355541982e24c062c185b888bb1d64980845ca82f14cc29c9358a82b058404b541382aa15dc2cf54118e9a19b29abc6b10d561dc49ab540f850e0adc19447f78fee201aa06c50b036602eaa05c8191169004e06d8012a813063c05754078c02144aa02c8a11161500e45c8096a803142c2f353ff8aee21c2519c1b314654ff640793e6a7f7008404053f98b12072a4efc61d13bd4fde06892f8a7eb219c24753f38d0a1b3a9f8c63b05914f9639f93e4a7df06fc05d53ed8c2a1c62319c5870b0a18ca9f5c58709b94fa6020862109254f9e02a84fb015d4f9611f92aea7c728642238a78a7c3142c0e08a18a7bf174429f84aea7bb0b5c0594443827e110c09d53db851a0922483c50700c212c448384aea7b3018447053d780c2221a93cc50124f14f56273817501454f4e295932b119e4c529e8c7870c0616929e7c3890eb10de61bc82eea79b019c470c48511c14f2e292848ea793036c9ce53c78ef611143e2532b807e4caa5c3cb6f16fe128c5c353c58a1606ec50c53c391521e429e0c0d1277f0af4052447b88f611729dec1970bee4e2a9ddc68b262d18ce31986450e314ee698a938125af206446940138116120402a818f00264b5a9dbc04b09c614dc24c53b58c0e16da576c28115d94ece091811d06fd4ec617180b8a05b02ec8169288a75f123454153ad805a0364124833d01dd4eae17482eb06fd4ea60df93a783820dfa816c44720594e96022805b019649b298ac5f726294e8e24c849b0c5e4c5a9d0c23900654e7e0c8857b12094e760c8857b02594e6e2278320a7330bac50f5397809a13142c6858b0c6e127a57ac1b915e94e569ac84dca7271cd43b092aea71f01f49c78080a72324840a052df8aee063c96f812ca71f0a4406b538d8046092285fc485217d4e2e9c081df2713210c40a5387808a01f4040828501ad4e16035837ea70313fc9c0538381b603c29c0c197015d4dfe04884e50d0a142493b848926854df62a48522a6f7015427d818f028e4de60579265012d4dde3429277812249da221c443111d4d769ae8096a6eb010c06780a2a6e7196c337537189d20b0c02480a8a17f1a1485f536f8a8615029b6c09726d7208440453698532026210fc21f01ed4d9e0ce87faa65b138499652f7808a4bda9b2c735069d08de11b8032a6c706cc2858a04a6c3032428680bd130228129afc09926bb150c248535b9022201404c53598d124d5e3438718a6ab036c0a68892a6a700b406c8243067a03d29a8c4a905a2193c366534f95e21c6434484dca69b023c28686478d0a18f4323534b8906138426e4ab789c22ada99ac4ff26694cf60168246956f192455b45158952) (ReplayFast.packedGroup 6 0xa7422792951c3908c6199832f046236ac329c18f28a61ea40954231828e054c6d9416f9bf205bc413823102b205946d942318156565c6fc816f104e0184250868f0076024c1af833306ba0cc419694531502202c403884b103e03bc08993870462194c6d98da901ae0a8c17c882b045508c6a298805115e202c44184f5065e0cb49ec8231091a144caaa81db1bb638f415183e88463514c405884b00760cc419682311bb6567c71e4231a8a620244218803101e202c42584f500760cc419685fb032e02cc0f182d1089e0c0c6be8231046609ac14a82a30642385a6becdcf08ae3782413d59709ea209c6dd93d902b2263c7458803101217ec0cb880f108602cc0f182d1089e0c0c71182bb2b35209e3d384e5104e056454085252b164f5c6d286db1c19209e2728d7d0122160c85f8e0d0db637020b7ceaf104e360c0b78d8709ca56aa6c3d5971c01209e0e6868f2b2e00ec1af835506661bcc378832f065a361c6c58e37104e388a6c5c4e50c1a4ccc2c181710b79361e01d835f06aa0ccc37986f1065e0cb46c38d8b104f52a40b2829d1016201c441881f07d20fc40778455022e1e3c4548826a66700ec197832d0f064ccc6c38d8b2952059414e9520a6671834272858302e216e42928a81169f05946f5465380760d7c1aa833306ba1bdc19694531502201c40f889501de044c08b807d01062094413804511ce22a4ad69333091a194c5a7866516a156b637986f1065e0e5c1a5928f07821e5c58983ff16bd56ae2c187a709a12a0601d8333065a2a04a2942f588760bd2ad4c7a72b154da69b482992b4f202c4259598ab4b0a3404145d18aea1742ad1c803114a174aad0c6bd0ba5564614e9590ab3f0a8c11947f786660cc401d87f728a549c693886c8aa630114a98559d904220244c7559b85220c82acbc03b06660cb4a2b852b2b2d4dbe01d936f28ad5666198832d007208caacbc16715032a04403559588fe1d72ac9c4e30de917b602585ecab230cbc196815f08a60fa255dc333065a00dc55d558fa8e2501aac6c4e50f4e562c0e393b58afa4ed2ac5c58302ee16fa9e9c15d27a556260b783b3035204e2ac3c2c5014956162fb95838aea51daac0c6850d9949b6022926ca4cf193c93385e6aaff150c92d557d8cc219baabdd3b3010106c60d88aecaaf3011c93954e7858e4c6a955c05b0086028c95584c129cd5276aaa949d279155de164928caaeb140c26e5573896e49faab8c13b099a02eaab7c4e50b71169e2d384dcaadb013c470556b89e217cc28955698a9a4b1aaaac4f12aa9559e2ba85a0aacb1374527c487149d4f260a293c8974b03b45d2556385861abaab0c0c728a14e0e0a29382aabf12042ba84f710dd44462c181712221557631d947ca993167c27892812991556e31d8496aab313fc9ef48b789c222daaabc04709314c062739300aaab17ec28948db832e13fc2fb857511b5554e0c5813caaa313d4a03554f80b6032ca28538b832e4e2a99dc1ef297d1b46202933a8d971b4426786caaa9b13a4054554b81a64a4aaa4c54f0bcd551e3e48979087e10823c9c7690f252b8e0a681511ea12b263928ae282af055c56455458b92536aaa1c74112c5550612a86bb11b123fe3a088feaa7f1c7ca9ec3910eb12b8e34d876907a61e42186c391061920a63b683ac885b2b8c491438d81f60e34414842c88bb0e2c39187ed08b954ee38e8758aa7309441375537872a54d639d92aeaa670d344c25531850a091a3ddc7650f75511639792bc86c30d844169444aa5f22a4486488daa4e2232424c849046554b63b687baaa570e5c39f823d06a154a630e935caa4f014402987f4aa4b10f423a552387360d3a9a8c4fb26a154861f8888191022022a83c74125dd4db63d386ac95774db407749b39366165c2cc8aba936726cc2ca89ca92af25644ab8032a4ab069c0b692550146008426080baa8d3111ca3448dbaa0e174240cc81911b50e8e1d1837eaa3f103c23b551d82c2026aa8dc17f2a2154660ba80a8aa2f0d045a6551580724da23d2c7a50e31544e0338032aa23012415f80a8aa1f0e641a5550d80c201fa548ca910b41542e26a8032aa1301440c980aea8a30b9ca284aa1802a2a82a83c8db103202baa82c17905720282a81c4e702ea52ea056c18f03c620fc41e8831101e02cc05684bb001204b20d2c0df034a04eaa80c397069553fe0bc80a0a9fb019c44354fb850a0354194541b898a506aa7cc32f086221d2a7bc4110f5d53d694981fd26e12986048858d076a2982a31c4fb28c51a0633c868110e553ce31e84e905864c6a9a8c055101e22749a880b0a9e3091c122821906921c62a77c33d07561e0c21154ed89d20b1405354eb8aee052c09654d38086534a6c4c1630bee15d46c454e980b6030c53cca7929cf4f8ca3454a78076123aa3ec537294d4f7e2ba88a5101e17dc9c08197009e4f7aa31c89d101e0154a3180af0a7e51f2a72c63d0d51538e0b093118b424c4446954e18f52025aa6fd4750135537618181e2a9b7040446a538580d24e12a69c4e309314376a6990dd0bf24342a6cc44b02814c060ba9300996f06ec0a04cb39966123465b54d78ae2535603c8674a9a718142fe9228a16f05940ac90b6a9a315f428185e4948b0c7452254cf84de5336978875a981f303ca5b8bd6a99710f4a5f54c99166)) (q (ReplayFast.packedGroup 6 0xba4a08c65d25354e6609193b315ea4e629bed37d2822461aa18c8f50d394c86045857b26424f22a08d14d0db2504298ac15d26295046a7e9188a62b14ac98a53ef8b0604f29d0c6410e314d9e9b38f04a6fb141c53c8f050a0e29e49b3c6e51e2529e602d80c3008629e29a7c5bd0b7614e4578534782be078a99ec60321c3115c0f150df811e016c02289aaa1670b8c05f843d064940160a6815902ce4012844c2412741381600c933c9bf304bc09f80e126b137ce0af816b219937ae15190f09bcb018c9f74dc78aee05542d04dab82be361a212c46d0849369626284d70d5912d63a8875300ce12d26c3c16702ca42ca6c1d0b902d64362693cd2721f13586995882f25c9349e1519164851f11bc1478328994b0aec3fb4b4fa1121b6c845495faafe4caa42ac4e50f4e383c3794839a1ce17e486f478f8be617fc87046f78ea212d2379c2bb1b151bc6272934e8c4f058498a43eb89ca1a9c26b85b686bf36bc6d693b284631304118435d87da55521adc4f10af621ba1aac00901dd0cce2bb857520bd0cc62d085a50976123428941a38c0218148c9416f8c0204aa097c33b066e04fa095c5fb0c0a48da02cc16f1ac2257c02c83eb052a00ec04c880b110604ac6f58783065e0cb40b283f082570fac14a803b01320ccc40192611016220c6c384e50b2205bc1af86f306b61bc4197832d0d1e36940e68b4f1bd60fc41f484550f1e247441c83311b0604bc095857b03450cc60b8934680b300ec1f582950132202c441895f065e0cb46f583310f060fc40a98df91b0e01642c18d828663257c6f28deb1bf20fac15b829500760264405884b1b0e13946e380592b32135c195c61d0d4d01661f5829500760264405884b10aa371cacc868f065a0cc437b86f106ba0d541af816f08fe021c19988030fe601642468525100a22bc4418d8709ca023c19786270f061e6c3d086a107e20cac0a185130be216e2313c3eb052a00ec04c880b109621546e39599100a22bc23f808706620ccc40187f302de0d7c1aa835d0de21bdc196868f0c4e0162195c32b09da13bc26e84851a4e293a313c52509ca16dc2f8862690ab0adc6f246278c3a123428984f30d4e1a1470640598076026440388951016212ca478493096e016442a88e504ea08ac313495f9b0e36ac3d383eb09ca0a540be895f065e37e4702937d1b0615ec6524dab9b0e1e9c1f584e5052a00ec04c880324c20ccc197832d1bf236ac9be8d83028e4d9c9ce812f1c0a12eca0884b727b237caa08c805115e51b428984150806103c0ec8ceca6fb00ec23f808706620ccc04c88030fe6013c2c181772b1616f4292948f096e37cc2a994c09b4b36ac6d28deaa68f160c2684da580764df2440c09d11020fa2144c28900f5209e2c6934687d70fac30e8da5104d383e26b85bc904f209c6f24da59b4a18f46e34a89898a135c35743eb95121aa43c18827065e0cb401d94110132202c4418de51bd60fac70754119bca0a746f5537d853a56444408098a6db142c0d980bea6d300740188242a6cf0ccc197803b028e5384095533b8a160302992c4c1099e1aba6b2c73f255d357e4c0932496ab14cc2df4b518ea6043c1bf441f883e04cc2124b478ea25042596c3952a4920ae27287a702fa257a413c16f165a361c5aa816f165a20ac6b28165104d2cb64158d870196139417c835506ba0cbc1968abb05222d4419183290d120b8c1dd8b2d168e09d49c98db310ae2d745af8917252920ae4158d8696ab2aec6af482b8f4e1394a178e0d105637e25a8c6ad01960cbc1968291210e0c8c19482e31b66223c5a34b4396a22d0c3608b54904f00ec04b880b11060cbc19682a3104e0fc499bc61d0f061aa2009c4fb00254b7e0a592de88bb2704aa343dd861211721c6c1d507190f1e1ee83c6a66713bca2c530580c25132951c57b26cd32960a68ca48a33120428c4abb856e2aea94ac7df2a7532ee1e08cbaa4ab0a849514ec785523b1a843c2b72609400e23f93368a8300fc2a04e8b89d2561a733c43d2675398e06292549c7b034ca8245c189f6170271bc4332a59388e27394669c3b0e24a1c4e17886650da700c50d287d37862c2937c9bb705448014dcf8a16070422480c09b83139ca8d4dbb8816541a6d9c40d2a6d36a61cc949694a71ceca1846538d16294a118c4cf0d5905be01d847f01120ccc198816f04620a5404c88030fe601546f993d71c1a379436e8e0e846305bc32982311513361c3fbc7a70d51194e30e863d1b8e36946f2416f811236a426384d71b0e08c43d382bb0d5218743fb8055052235f46d58df30ca605ba3fbc03b08fe0ccc19887f30fee22440a18a89092536a611882bb1b16361a6d2c03b26d1362e272936c9afb035423683288ca70ccc19781470ca50fae22a83ea87db251c248423187da08c40b78df2957713941488045260a18f499c8247042e08642678023150319bc33a944d0cc120ae36d8e0e904f00ec15195a701310fb61f68dea8f5310eca5f43ed88fe00ec0448333066201543f98803295108c611881531bd508c61188333065e514c4019261123604ac097818d0ae60fb47029597210e38021f6d4531006246c044847f0fee015411895971c62398c73384e50c120ccc1979453100649840978573025606344058883065a2a0455d8525022616dc3c183f107da) (q (ReplayFast.packedGroup 6 0x4e660b893ee87f710e41fd888e87531d841d453218822082a955c45903cd49a624482190065473e2fe845903c92b4656881bf239d474e6ea8dd715d9473e371918aa2170d1c1bf4ba18b060502568d187037f2b440df952d174247420dfd4fd037d38b6a3f85a0837f06fc25b914b15a32b4436f86e529fa466a568c1bf096e2b426f4d3d9248531269ec9194943f431c3029212893f0a64892435b872a0dfa0dfc49f06b654b41ad81bf0242032404182931bce37a49b044f9854e43a224fd15306b71b9427c81bf0192024c97b8a1e837f13e401d81bf27b20d6c24f94fd2a59127e85591cb02b2500caaa435b8dca326ca7e81bf89f206fc24f952d11e20d6c874850d051a40646f38de9286d0d6e84686e111e200ec043847f028e025c9ae88030c3a1a441ad910b00b60a344cb8b47024604748e78e2d2555127e85591b902b2127a5d0c6db23a5127e27790ab0076025c40288af0a2618148e941bf8dca326c8be81bf09f2016c049849f1d4a287e1659571166d127e27c8a1f093e201445786e72b69287e27c84ef0a1a00ec0498a1f059655c404c8931100e2254248861d0dce2e8403c8b470cde382432e939920ed2e865d0907721ca06ec0eb8c48943f13e402d803b132e0a3424f8807112a124430e86e7143d127e4c7909a837f13e40df917d00b600ec04984ef029a025c40288af0a2617c475282cb2ae2127a752c04524d106fe09286b309f2024c0df804500e601d41659571029a2f5c635935d030245f401d809910062274a47872b0a4a13bc49883090be232c42b4840b0a7e327c2528227264106fe8be84f9007613bc37381bf1d4a55c404c8805115e56d6872955524813a9601d828d029a025c9ae88030c3a498444e866f0c9e12a4872924100124e720dfc4f90dce04940498ea5059638240df9571029a060c5eb5571853243daa0ed48d13cd06fe30381bf0246047403c814d26ba18743378675168e19742ae837f038250720dfc6070afa143402d8081037e552447189e715d906fe14981c1037e2d42752c05b09f2265c146814d26ba187450fcb471d4a287aa9bc18d0ff553fe02494fe89f313e4ad395369cc755c473146098c1215f44715497ab6a4d9ca4b914cab6b4d9c8c346c78d8e19b2ad9d5ad106e4b92ad8c5f32b5f4cac46795acaae3005400c80c5034e05b4ab855ad8aee14ac0a8859ea9ff0afca7f55ab8ea61d3c2f455a780864cc2acfcaed24c6020aacdc76106fd1a0633f8680ab331b1c2f44289aa860d3c39d85ba823f011408f8288ab2f10ec2394b5185022bb45a895918e9a15ba97bc0c900b6048497b558788760bba479c49111e61a72abfc45521a5551e0c8814903b954ee21f87c8910b22141f95537a6ce3c32a96c6d722a94d9e9b3922da45a52763709156a74f152438c477d8efa0ef29b3d22d22a54c86129882ea49b1934336522d8dca29e2871c8e1232d34e62fd919699371b9c36f924494f31b9c8ce48e78a0e326a46fc08b06b520be92688d911ce237a27cc4f91bfe13e46f486e51c1513e6417914d105e34e427c922d292e1434a1f804300b6122c0478a790e061c544d590e31ba94aae9d585b528224e9a916c82f1e19379620a8248932f01144cb44f9905e3d2474080c30086241c904804301863a0402d943f26ce48b427c8a7500fa29e49558de509824c829b3ce811067143453c482f9a724d9c419882f0dca42321bcc37506f150fe1468a74a7c3037c0194de58186142c9f08de515d94f4e9788758a34b4bc41394dcd866a0ce4124482f8086030c02d808f14ea01f4146811d0dca373457694e925564f84260850d014a50fc36b91cd221240ec93f882f2791373624587030e2a26ac6e690e38c9a188454e4dbf84760e5c20a834a90674d9c41990ab1b7e29e428686df21c5389e2858a78906734e49b39537293a472c53a828d220e010471380430186016c03e8a792556044c260814327a602948e3943f02fe40e48d293c901b60d04419881f01dd527669c93672a6e010c0618a752a5a0a34260850d29760294a1f86df247e527483a55378a1654b602180c300b6023c53c894f1355548622c8d02aa3710bc4c248c5918a2352a8cc1911bed530622082ee9bef052453444b58a0e12d269ccd391bfe1d4c3a8805b096612dc6fb545986820fa269ccd391bf6516296cc14525b1486e2bb94c09a7334e490d55078dca1b5c7934d39896e1c54381848b011e016c69c8d431cda030c0218a7513560a346e9864d2a0b18844ad4d3980b6023c24289ab0086354c3728d38a9c3003c07b54c18296167aa26caf50cba5132a54c4e72a31516690d805b28b2030c0218a75255629e403e828d09da1304285850d264302940898143287e4c848689229225e418402080db279220cc40f80f101de14ac1a0922302fe4572990c47f292e42948df91c3264240caa4bc6d92311287e2859497143e0bac17493b2a92f0a3402d81c1016e50449d9546788b217f40f15459a4363c32a26caf5016e4a6aa1cc34107e54df630384e70afa05fc2dc424d84fa093290dc4b726fa486c2858a791e15486e9be94390186010c53c84c1014a143427692ab14ea0a3425b847f287e486c8dc91bb214646dc81893218cf24c8290dc4b70dca1b7c90d543f82e60b22a1cc4b726fa3c2aa1bc05b008a0204146805b2732) (ReplayFast.packedGroup 6 0x215614a8abb052200ec42a95ef193e1874248935d112a050c0ac8165116236d4a5785f1267d327e14a84e52636349c36d9167054643ea635cc6b044e327a212c4252c1d35763028d1589de50f2212d0c91a2a18742128eaf2c0e4d72212c03b1a2a1874248889b101a109404c4d1595760a4401d8ca52c1a3abcb03809d1016201c4028883112a22bc24785250cea4e4c6ae8d150be215940418fc91ef23e5c7f28f830682115c64f831b19e13de649884f309e213bc7f893d71fb9345665296072c1a0fac7bf87831f123454aaa8ff32c263e6a68acf791f163e142fc8d149abb2aec652829109ca3abc01d960d2c0e02744038895091e14944058883012615f49ec860707d616e43c181811efe35747c4cf971fca3e0c1a0925a9abb00ecb03809d100e2254247852507d61e0c337864f103e200c44e880b11062d1c6ae8f890c0a3e847f0834109de12a41f9800903b603ba7c4cd15284135766ae8f8b26fe1b6c7c44f7fa2ba3dfc7c891672c27181468ac675190634549c9822719f15846a23826306fd583e8018facac1b3e941518f8cac1705948af4425852a1092b03c15902ca3dfaa94c6db22cd10962128ca50c3a4d740ac8f7a884b11b427287a7194a05f4a72942f0c721094a95835106420d9cb034855994a54a442a55c9848a3814a0d8400a1bb13943548da52a5216f2864c3ff230e572475783ff007611fcb05875d012e4d744018805101e227445794af128e4324aaa860524824f6490e50c9a1924f6486e90e4ac170ffc0ac909aac134e048bd560786ca0bdab02c72f0f5942d68b386050bf242d26bec291057635f2b01c5ff0f160cc2524c78b149158063028930abff06447b64fc9a2ba3dfcaaa8fc89ad735a46b58718abfb135c2df55fb89e63fc278cc61d1e3157e601d8099100e22542488805115e200c44e880f291e251ca5749f1901e22744a3488d88720c9a230c227297a0fc44f884290716118444680b0abef438c8bf55f58f161692a67d48b299d54a60a19528abe7063ca75485580762152af6d3d924255796302923a928f1aecaf948558fee215430e85f10922251ca5755e18db60b72aeac7a709ca1abaae4c3ff1f61329e36d919c943f065c9f347a986461ea419443ff994e4e941ff95c9143e4574154941192be460a50fd5c907fe3abc01d95e52baa57846d586b327ae57b404e8803101220143fc948f101e227494088af282257d4a5795f3143d57d6af295e12bda00ec75795c907fe57546d5809d100a22bc37087f910124a04a088fecab930a441ff803b2bea579c8ae82a9013a200c403889d112a124430e95c927ae57dc337864f0b8245daafbd5f51f555726ae495f580765794af086b327ae02643fc948f10062014407889d115e1b84afa94af2be64602afacca72bca5784af6803b0132201445786e12aaa0a443fc861d168e01146e68803113a4f5c32983ff0cde19d4327865d0ec21d7c7f98fe1069e2bc4284860709de092425280230a7e55ec3e085e4abdb579475793d70d6600ec04c87f9291e200c402880f113a22bcaf686e1295e432caf9c5c129624f9c928825511b24ab4aa255e1abca0a4401d913101321fe436b8803100a187444e88af2aaa1b84ae2866f0c9e170492193d9243d571637095c4abab0ffc46e54cf86fe32fc1939403887e1b3a898ceaf2bad329e01d95e1299e44c4653927ea2635754a01954f22615756a01954f2ba957a63709144aa670b3c191540391e257a4a9995e1052200ec04c87f910061874a018f97113a56faaf4c8f12a6644c689886d52265579e0b2915caa675784148803b11e202643fc86d71006187444e86e1228a4f5c337864f225217047d054218076026440288af126252bc2778f94997f0b84af34ca7913620340ac809c97af05dc09f84052b150ffea1082b3050a0874af283c100760be4af480990ff2201c30e881f1542091419e8159132e31ac5eb8113081610641ff80ef196232fc65380db07161da4214953304ed57c62318eeaabdf1d443a68672a84323c4a1090f0abdb1b847c555eb866a0ce412155e5abca57a675795db2129579e172837eabc35784af2c1592bc922e645c946aabcb1a5c9ae46bba4a21aec2e055e384fe0c8aa99d5331099578675782a720f5431e4af90c6abbf1e0c1f9435b866a0d6aa08c6010f1a0cc2032c065282157763709180abb71b8484f55d9829a3feaaebc6d72139575636b88f121f1533e4788eaf20f55086478936d8dc243ea92dc45707e5163e3708fe088df163c26e41b38b1a0eec09c40cd819a4db4171860b036656aca0680650a1611ba6afc391299d11be9318d5f08de50826d1c2a721f123ce31088f28a87496c2a185409b4336846d1837eaba713fc43755d18daa462aae7c897104203e2599c3411665573639f8962ab97018425955c9a3161b548c452bba5764caaae3c74f0d9523b63708fb48803100409f48c5918a23b2ae2c6d71ff1570e0b2809cab7b11b4ade535f8c3a4d7a413c827028157062c68718ab7f19bc32785c0ab7b0acc19455bbab6e1cdc33a55b98c821cec12255b78cea19cc30a864ca5db14e497655b580ce12baab3c161155554b60a3819128cd2aae3c38aaaa8ff160c0bb85bca6a700649a954378c9e19c2a01d3d722412b462fb9566823f016c064811f26c106fe0df8ad12299))))) (q (q (q (ReplayFast.packedGroup 6 0x34a26b5c68526a2200c6a1c8ad131e52bc3028d5692331c5438887030e2e35ac6a184f52c2a22ea385cd3f007e1c5438887030e2e1c2c25b8d6b1a8638cc04b82912b6a13d440188070102374c407881f022624647bf4d3f9ace34fc71f93fd131d587e15b8f78a7fb4ff4401561da782379ab0dc337067606340c781971b1e57ac72452ff8d0a4bfab0cc3370676365caf58e8c9ef30a147bc50b58a4a42d2b0bc6e11aad58563028e74a17f139485f56138196379ab07c2e70a1a5602b06c60f0ad122ee01b88baa5730ce419d84852571581e0ba95ccabdb016c7e455eb8b1205021abc35707595536162954caba3036c96f55cd8b0604baadbc2bb050e18f4a728419048956d614382b70c7a539412286752b720cd43b087190f3a0d3a9abc4e526ae1e84354558d8c721bc2ab2c36706e611d2aadc60f0ae141060b19040aa9f1cfc38c5533a45617dc91354cb8dae5742a59c15d1e651d762a5875ca93718e4a4d43ff896e0ffaa1ec6db22e950ce26685bea8430a1caf554118db6464aa00c52526014efe29294d2a74b573c247475d81c21d72144c39905114dfe98c83208aa717ac2a985eea66306ec060497f899e181c2a4897e9d033a0440352c58db63d52961c58903765002943c6db213d49d63218674a4b71b6c781524d8db63d7a34fc4e50d3d0fae30e83ea9d8f06449e4857b1d8d491e00c8de0a1934ed46f087a4a18f0eac0a050b589c2556a858c4e9277d251e3c48946a1030e4413750418f1a1692816c73b06a53fc69ac95d49fbb114492342df808e4cc2065c0cb00b655e416f835f1be10b7e065805b2af20b7c1af954f22e50b7e1af805b011e0b7c6f78fc98906011c4d54f89808e4ecc03e4f85a1da0a9c7844a179416089c50b4f7f807a056c1a080ee85bf032c02d957905be0d7c8b542df8dae0b7a651d159054643b216fc0cb00b655e41af82df22e10b8e1a0823285bf0a4417180cb00b6020c9d982df194602e2424c1650682212404e435f86be0a4453a4d379a5e34b41bf4d359a6e34d41bf4f79808a57aa763c83111ae174a383c70704353a0644a849286bf0d7caa78f151e1a39ee36d8f169bd7543c04142e380b6032c1718db50171370e0a690409b571e6c3d086a12ac92a363808a8c969f1d4c2b548b98076219c1aa489b91724cca34fc7a728fd0d7e75780cb0522020c34f803b2a9e2d3c16f82e32bde4ecc38a835f1b561874248889b101a263a6d5c6750cde1574a6191d6969f032c148808300b602e45a78ca386460c9c15d8e66969f032c1488b4f052a0c8a5a7c48b274a0a4468b869f07fe032c02d92890a1613b4a198083022649d401d909b02b2027440288af169e36ac651912f296644ea6d5c0cb00b64a242858159013a20144578dab01724ecc6dac43d064d36ae74e95551d01328e01d8159013a201c44a8491103e200c44e82690c9e12a400480ef044e2cba5a7d2092aaa4852484c00f04651e963cf87a48d3f1a7c065829101063abc9d2848b00b6048c08e8ca3096a141c48494332b6a40b4223855d0aae2d3cac686750c3a349e9b78e029947032c14880830d3e328c15d95ef06460b7c1718d269947032c1488083274a122c65182df05c6345c693d3b31bea12dc6fd4d178e9a1d4437d87072499328e06582910106047434f805b00fe00647579289017213342858ca308c6071c962813f07ee0c8a651c0cb250d31ae3019220969f1c0cadb4ac38e0a4b0a3d4c7a911120f623d4cbd1027e2f5444783db17c51a7e34f80cb274a1ea414880932a651ea60498eaf274a032c14880830d3e0b8c16787a88fef3b1c3fb47a9a97e0ca234fc0cb00b60a4403f801d01063abc04795ef0f52141c48494332b6a111c08282df11c2048c2ae85570ab64ecc0e38675158613942c184dd0d3e16da561c09303162b0c6fd851116192b0e6c38dab02c22b0a3d4c0cb0522020c757809300b61ea463584e5052257bc06580832a9e0b7c1718add276615942b18715297e475c194866f0d4616ec2db858303011ea614880cb01063abc5a782950f512d3e75780cb00b60a44041954f024604745a78c6b8172532c1934b4fabde0b7c171837f0e2a475c337861d169e12dc2a18e7a969f150c732494788ae0fba42ad3f9027d1fde65191628ebb14cc2914401ab9a090a141c2451c0a100213cc28304f20dfa0d4c1a907664e62230c18f123253aa212c3f902810d56248861d0d5104ae86484251d5e0d542309411200600ec04c8805115e57e4a57812b2006431c9eb90d90db6436a230c291052a400c23090cd02b2263c9ae88030c3a2274354866f244e193c2e0920527ae4f64912860f244227042fe87b71a2d1186801847f08c205644c7935d0eba200c402880f113a22bca57894702571814af6812a88c3400c84b43559d5e10948648abb052200ec17c87f70132201c44a84910c3a32941aa915d212a19d49c990f1068231ac5a5831b2316115c67843558076026440388950922187440288af103e200c407880b1106523c29280592bf213d4a5785f107d61e0c3d0835308c20564aaa860522ce21541a083f303b2076c1aa80ae90ab44fc9ec912888c313d442a8165169e0d041f98c790fe2370c2304b4f969e4f5c8404855a1624f6485a47f7957621543fb8c9f9bd645723fbc2950fee18749ae81592129) (ReplayFast.packedGroup 6 0x180c955410b8a3e042c0714b6b809250925abc68522e52d3621c87809663149407b412d906204b24eac17926e1274e02289d486df274c1b7435f86be04aa56ac2b7050e18f4122436f86de379a555c65b0ce520be0bc94ec8a5f14bc4174339811e0ce419d84852a25276e34284e52855275619c83350c7a4f6a4e9ceaf00e9262606581be9273138c0b694ba906b17ccac14817811e57b23d8c07700e200ca385c05b0b691c0e01d935d0132050ca3644bb89c218ec35343dd8c0200fcac7852b0976516a1b8c2c10c7a2b5203ac07506df1b9c708433189de51ca192c04306720cd415f898885ef0cdc19a8b4916ae0f3c5b5412f897a168a03acde72c2636b403a8d6305ee1ec40974319a4ca514a097c36d06e204bc09281c305ee051c0c784f50136200c402880f24c2246c45780af27ce1184004812d0ae60c64289812b0be20c9471f90711c910c9638587ff1cc90c6617b812f028e026c27a818f1006203c0578001009e002c9f388091086201c44a891b102e212c1b68371024a070c18c8047063201141b7833107ba1b5c1928e5127ae38fa1eece6d11c23a72198cdd311c23772192c62127d203ac1194319864a0cc418c808102260dbe28881de866324ec49c89aa864b27544e989aa825f20d4192805505ee13d40978803101e0cc4057412f86de026c0a1812e86630bdc192883500aa12040c6819706621c0c1ee4715896e04aa381c4f501120cdc19d812f0286026c4018809101e4a040579381031a1c540a087032c3120d617b87b19c120a541538f791b911c0e2b986011c590c9617b832510060dbc048812f0286025c04d803500720a5495c8f791ba50dbe6cf94291b023de415982951b1a057c04d4325864a37d4381871506de0db41b1837127ae368436d8da68e2b0cdc19d8ba08e070db41b893d903950c9640784f5066e0cec19280af2702063441a818d0662586417b84f50e064f646cd470380c206340448337067602440a08fc90ae64b44b0d4331866e0cec6cf95eb1d390c9617b804f00020c941988e911b3e058404880971f9220247269281262a4f6474e4331809e1c0c1988fc88e070bdc38186d727ae3942381c4f501120ce419a87031a4e188438a80170122360414282488e2b4ae40228dd925a24f642ba8ddc8e071c54381864d008a4ae4198c0911b090c9673686e11ce90bde38a870305ee0c94046833101a2010c95c89190f62013c02a8fc9135639b46e9864d2a0a38fa41acd912bd639a23d8c4f5101e02bc0c693811b0a0cdc19d81410b12381a1eecd9f0dc2369a198c8ad11220cc4192808d05ee1c4438180d100864ae441a812f028605cc3d883dd13b62aac73693331c992aae30088c9107a13d419a8aab2c3638bc0ef878d208203ac5a94aab8c0251cc29590411c65276e19c83351d223994723803f096e124493f861d052209246ec43dd81a2534c29282910106044c2b0856307ba380a171c03d05c50f76464883d066e0cd430081df0b4a2cc40f38b4d16b22e240ca83c907b920d60468043257203446cb8d912666363c25fd28d252e0ae40c24331864a0bdcb038d84864b585c6a942f789ea0bdc1988d531a92052c2bb832511922aac6ab433186da0dc409281c3031e13d40448331028a036c69686010aee4b7ca75800d106a498425f88c913b534b6046818f1a5a203c9f38e6500864ae2696c145011a063c092889101a2010c95c8afb1cca061415c928d1ef2391cab98dd89a5328ec27a80890c02052c2bb887113b71a4c2d043319d22023427a80db25be015402192b91cd90bde1b68371024a070c17b8e0909ce063c198818f066a034458e86f51b920d046f64919856a0124a1043318e2a1c0c0bf8dc1057217b4326814517521a5c5d940759b5a584c6f3836f06da0d8c1b8961d00ea34d41988d628e1701844ed8fc88663051c0c78331052a026c401880f12364f9c6a18e068663051c7bc8dc900724dec04b8df51006246c9ec8e06864b203c930846080eb58746f38dad2c261c2c03a8331064a365c6ad81971b364cb46c7889b27b23642192c98f10124a040ac818d066e0cec09781410316162415d89191ae635d41928ad0923315cc0ac81971d1a180419285a08663063419b833b1a5234b40cb81410b12353a03ac07505ed0c963c18da485ef0db41b1837106de34d203ac0751b0a04be1b68371066e0cec09c93f9025d01d64c788092502210c401880f02b20dbc1b68339066e0cec0c1818b01220cc40a084d3098a15cc2c4891905ee35e427a80af009e00cc15d8da508260c8403a832492330aec1b6942f0f0650b40b7860f03c6168462e87db1d310cc6048898f1006203c1b68371039604d448c86850a124d2c1b683710396263c40288af066235cc6b3933327b235a2198c98f1006203c27a93e7015e013c443898f100a22bc4049281108605647328e3f1cea18049b783310fce078a48ccd7927ce34fc6fa470b9bce584c6d6961d06da0dc419b833b1b0a02442c18141031a072c38589191bde35ac6bccd790db635ea6b5c36d06de0d8c1b88d3509ea263c401880f015e013c7e449199232350e9ec8df49a7f13d4ab680ae923312dcada84b727ce204440788051a851c2e19d83370b0605040c695cd02ee050c04884e50d0a42fc28492772876009400e8d3f0e1624646b595b58256)) (q (ReplayFast.packedGroup 6 0x17262e485cb170553ae1cc94eaac2f0e6421d94eba9d60d6ab0ac6ff0435584e0f7843d038d098e21d826306b553c60f794f0abfb0f4c5ee55ed8f9630c2af5c7df2ae955b63ef956ca003057c0a990009d63085c1234dc38e7e0d3a30dceb10c36059c6e1461b9d62186aaf1c2511abd5336128908107221c84a6655cd8ea219c2ae5c6610ce156d626395fcab1f563ca8755a197b2300c1e98c22ab1f258c39f87352b1d004e01f8012ab1f535414386750ce608fca82832296ff2e345bf85cd164523768b188dd22b9563631e8674ab071e2c3c491f4aaeb30ec3e98c3eaae355b43f287cd186155b661d87eb185d53c621e94f0aabf148c3c08718aa271d3c21f835aa7a70e449e9826caa0b10ec3a8826506b553c642a81c2a9d71bec1a74ba183162e840c04eb182ca053c75852f1980a30243ea8c0c90ab215409c4c29986a301c1e98bde984b166c2cc8aae91e7058c152878d11e52dde2cd859916ed2ec6840871d25e21d5a325c2a90f1a192a1ddc43907752ebe5d78bb1184a17346184bb18b9617246144baf97622ebc2e38bb6a9a30e6421c834f0dfa0eeaa62d473161a1654585547396262dec2cb8b8a8db31b648d886d723511b6637286d923dd51b6080945b872227daa28cbdd17c616545ec425784b6095a4f8c15513e150ee2ba85f3145d509e04693aca84b4cb4164459d8aea17cc295932b1122225caaf92810d261672a10c12100c251e2a00c6a10f5d235e0cb857509ea180440888d72b4202ca9f0c15d27714f3e3498ad0a78712dc9f0535ba802123a932d26527014c4e01d935b27013766a388d149a5349c4a16451580aa13ec28a401189ea063c96f80af002234a44084d438086030c05243a3832e3762082c50d00b602f403e807f1a8604141d1527d89ea224444a880f113a22c49f394b10b92144a838c23b072d095e12b80328f871ddc3e14c558c424c4a517c52b28ed24261528341007a242407b48e18e82092a391c08f0a1a49f22a6c6070afa1534470907129a201a40e442358b62104c3d7422d8e464f3c9e1890c800b08d4002822c8c2f185c10d48f3a4fe1c4c44b84bd145d1c4e02088f28e1b1bf4386864c8c33315435e8c6688df00c410d87130e1a186423753f98bb6071a444c889111b11044465395a9e6422a319c4830c664e524f8c03b1a5a56549ae880513e24fe2a0ed3e7281634529fcc8af1a290ce60618338a4ab14fc27f816124a94fae0a3891b100653129f0c05525954f7e1a68828a7bb0d048b353db86822d2a9d6c04b130a138c2848df4a71b135c9a84ba5aa022d2a5cecb9d01d22e925cecb9d01d62ff299dc4f5007e025caca935d13e222ea989c2a71b0127c64f88802918f21d443785d50af3231c2bc8546a5eb14e49da52dd810601fc02f93b29beb120c9f593a2930b131c6fa479985d616d228dc51d0a3604fa3cac7690f2252444c24397872e54d2376c7950dda1e62783c43d03e6072a676c23b2725332e1f183d319d9332626684cf0f0131366268cc9189e17346694c4d999631342e38c52999717242e58cca99df0f141ef83d719dd1fde3fb8f06a5a3018402392eb00fe155c33295caa5975554a0593809d03138c6a9c0c3297532ee65d8e80920f0a646a943398672241a032c27d00c913e615084f88f1f18043c745198aea146249cc0cf127120a621988288ebb162c3ae4609836a182295cc50928394ac615b94e4a52b0e4494a4db980ea36e210fc03d043d1b4e28486d29b9b3734a7852ab80324eb292fd2db28a549569ef88db1006509a85fc0d52af13f2632189709ef300ec9bd4ecd831a04ea74ec5c922c1145636786c905a2193c28a4e9189fe0224407886f001a4e02746c18d033a17ac8b04e81a4aa458a736c4b72bf139a6030828d0c86273c732ca6512e213049584e4d8226265a724c0611d49391e0678e3382425692716c9891c23030c9494873915e21cc4564e09831e2ec2703c62d2b19380e06381be9beb1a349d14deda8a2018c17390b32bc5379693882ec8d3b11648b3412f94ca011c30e84990d3a14940974ddd899e1a9a6ecc50127b9374e25b94a69b93011c03e449f8542127a6d6c0192595369e150957093030cd41cb89809b43123459c4d9fa05e46b40ce8fb69b3737941234d918032008403f401b8046006c03f4d8f85320a8489a4d8d8876111c1064d858fda3612687c7d30fb61f346874d858fce349265cc7d30fb632e26c0c03b1d0202726bdc03b2626124a6bcc4e91ac535d60ce92e524be4f9a6b9c62702c24ee44698001101a50526b5c15925ba263a6b4c0c32a05359e0cb85f30aea167c46488d3101e2114a6e80b29ac705b49ba4d5b831651226a7c58901221214aba489f858a3272439c831101e11823b3c0610962199403f46959022227c35d46138c261a543b388729a4705cca884d0980b64cea600c18f27cd192e04d880b101223d4940864b0d392fe61a2886904e50f661ec829d053244321ecd1a1054643f21e3c3d9078e30045fc83c517f530061eb83cb1801041e0838d4f1a121f6c6914d538546451a6a7c7d90fe23442083c7ed0fd61f4c6864105820a041c05d461b9e56054476641318d0e186a084c10902624bd26a4c4770c0a54826a1d289088e02ea69fc045271a020269ac045048e0e5c1268eeb27c134b60aa80969a4f) (ReplayFast.packedGroup 6 0x2ce458c848d0252411a5f5cbdf02422faa5efc7350e9a01342048399066a118c13f835b17be2e9a5f5c7350e9a01c43ea804d0812102c1fa840d073215942ae8351008a2f0c03c8e051d62544c1ad843d087604e42f49005175e172c3e7870122a11f3e5908bdd17c62f943e792368e030bec3804be9899a133caaf4bc38e6a01342048ba69783093457d4ba787322c2c1a84b9396822cfc3c9872508592df697e91928b331664673859719c516662cd859919c12dd664c950519a923de0df91ae8e5723dc3954b21a8a22c845ba8cd09643166c2cc8cc08b2b2df459085990b2a2f025becc89191e165c5e54b7b9b1e3d4414d8efa96432c845e24b758b2e33123c9cb41166a2cfc38e879296e7136ca85425789b2134c019421b97262df42468b7480ef2dec5c8848d16e501c602680710aca103420585610b02086c2698be90cea0e6403b828d04ae1ec4b0a8350843701c4102804d08160fd41cc821b027a181c5ac421b80e2181c10d4b778876511a10dc04d081a01c42b0840b0b7e159410d82910ce91c065e68bcb178e2e9c5e1869b0b9a465210dc0712c260134206840b040a15845c18399043611e402d843b0181086e0388205009a10245bb80d70986103420585610b020e642b28b0b08f20d441b987010dfe038c10d87b10ce92d6621e8b591e0d2fa62c1857f01c52f7e0398bab9d620d425bbc04319392d7e6d392a48b03132426c85be84f72bc4aaf4071809a102c20685bb1b5210240228071046f09ec7584071809a102c20683f5066a544c038820103de119493193992b562b12038c04d081610342dd8da9008a10242998563046e136426985830b02038c0388b5e846f0134205840d0b760e642b185330a6e155ca898da90faa10241fa83350b7a130426484c3098e17943c08237027e04f4010802d1c0a10f40e584af2a6234d403c9257037e392c7228e411b6e17ec5c34237808a013420480e3046e2d7eae68dcc846f130c2648071808a01c411b4b59819611e2594c0d700da0302591c19d2b652c5608580e30a3a159a585c28d15f72a847524ac58e9a1d4c2e38d9d1d3e2bec56249af935e183a582cb7729892bee57d8b0502522c343f08b12960b2d7c3f08b5895f72c8c3f08b28958b2c445ae8129164d26ce0ae8ee28ffb059ca2b936b01f11f56026840d08121aa23ddc13d02151cae61a8c1f0b2a30aa1d7c431075d1c7e1ea8792809b563c02683992521172e5d58be708621eea026d31900990a265858721162102e602d80b8817f18f4336404d809a0a2464b80bf29d610f4a8994d12a860e643fe93e5158a30a438f8c07176630dc60f8c331856172c66687d48e3f30a4562804d0512325c05f94eb087a544ca6895430e3e1cac97889b3291257b461649b9983a1f84610472baa8602fc0268289192e30a44dc871f8e3e1cac61049b9ab1e11dcaa194d12a2653ac213843d017e01341448c970ffa2b14b0b839927ca1eec61489b904022c1457d8b110faa2c524dccc1d185a30bc618872b0eae242c45e8966936730fca368c2f0faa30ea496c9b313711eee5f48bab17ce2fdc5fa8bef17da1cac2e587cf0f761f544968bf3118255142ae8bea958b563c68c47fd809a0a2464b80bf29d610f4a89958f29a22b146e187fd1a32550cad0872b0b7630145ef8595229d2f7e6058c3f28da1f5461d91510aba17a23fed4d1017e01341448c972b1e544c6e195432b422f7c14e8d190b76301478785951d1a2c4a3eac7d50ff92f7e05f804d0512325cac78bde9b8730a423b916704022c4c58a87cb162135965fb8bf30faa2fb2667c2fb15f930a61cc936497bf3a3457f4ac5809a0a2464b80bf2c2e544cac794d11852451c667939317be08f45628bcf06022ee2667d1472a860e646678bdf97de0bf45ef4ccf9aca08f46678ac5958a18f48b14ccf97c62f645f28bd317c22ee439387cb27be242ca9e4c29809a0a2464b80bf29a20e646e18c28999b1c843938c3a992f07dc0c04289ab1e4e5c1444c6f992e31bc6678ccd04a20e448d2953e851351ccafe8205051157f6ac78476a8e70e64a398a532a6a4dc43d75473817e53ac21e95132b1e11dc0fb82012a862c2c23b81f7040208141cc950f069e012439a80a30b922c34589859528e652263f087cf187951ce57d9236a8db30bc5da85cb187d309e61d8bb51796309ca368c22980b3014afe8c2e84e7214c139404da9d610f4ac794d1009a13149cb813ca8670a34702404dab1e01349cbc1f708ed0136ac78d1929d610f405f95132b1e013457d8e8d840211da57dcb0d15f6172c58a404da9a253ac21e813d02720e641a7873f0e6a550c070858d06ee0cd4a87804d2632512405f958f08ee0804a528b11161a2c4c3f091fc8ffb1d5c3fe8e36817f563c05f8d19840a11da642c4e90d4d2e0e260943291ef23dc2cb85991a3523de68c859b1a4102feac78477028653ac21e83772c2e544ca68954307320cd4100950f069e4c64144873f16ee02fc09c813d272e512400c84c50146582c7a78f551e663d142fc94a2817f050c144950f0c36012405184c1017e23da5bbc14316ee51ca47bcc85170623dc7e34c85a91241725c1d0230b921314260814f22ce458474685f916452dfe0b4915c965705948a34b21990a166c64745c9898213142f545c796fe172459585c71641))) (q (q (ReplayFast.packedGroup 6 0x3244390875685571c9c59d421b9e1e453c14c90f283df004c026840908160fd420683c107324b3ca9582410ac615942ae85bb0242086c03685cd08b64adc34d809326e217b40548a750982130c26284c7211217943c084790cc610f4364813d03de2df41ab41ef873215942b192cf043a54ac590859503de11e421d859905f60944138884f10b20aaa0f7c5630aca54ac2ca83990b764b3c39f874d0c3a044c19e8335060a18c438c847901c210f438081ee8d370e64090804d00264b3ca9585630aca157410d806d0b9a102c20685bb0d364adc9678479087a18f432185e90a362ebc8fc91fd0dc646b2380c03f0a8214acae746b182ce1e4a34dc04d00260e64967952b0ac615942ae8121043601b42e6863d0ff917363a68463062a0d6c331929a8a372a14a598ee28437102c20685bb048254ac3a6840907ea0cd403892dd1b2210f421f8463027218f410d8237a00a2104787421b8bd216ec5d787cf232a2c1478782a1229d01de3bc927a802701dc2b180771b520134204801308c601cc14295cd06b5004e026840900ee004c3a08ba680e7011411b407180920282009c0771b52149403887d5009a1024089820100f2155c2b080731d62004c10d8f0f2a260cf428d90d71b7a429c150835b087a17a462690d48a3700dc0ac959d01f1086e009804d0812080403b80791b520e640398eb11c0a15842ab852502264ba420583f5067a04e435895130bd2102c4208baf1e21004e0268409040201dc03c8da9073201cc123803104223ac4a898aa111fe38142b08557043a1d0403887d508160fd420685ed015229d429e84c1098a53c4384851b095e17bc5bb821b0026455c1ab85cd1efa3ff48518d75215117367d186030b9a40dc0ae8bae8b9b052c7044357a38a40d48538145175d004e1ab85cd21ae41a490780131fd1173684b85cd189a48347f3801320cd173634d85cb828a408a1abc3570b9617340ae869b967e1c0434d8bf48b9b3dec7fd90931aea42622e5c5cb02ba054480345cb8e022ebc6b2924086af31348ca909906ae31bc300922a86af1e1c3018cd0843707bc10d8c4d22dd086e10d916d02ba4c7a10dc701175e35948fe41efa356455c6cf90a1255205745da41e1898a130421e843f0bdd01de1ab8071009a102420585cb03c225c434b80771e662b244d98b0b009a102c20485cb03de1a5c038835700ee25c47998ee9178607841fa840d161e528c2ad8b1904361a6461a421b828a2e0476a813d289216349248f4f0b9a086a58ccc5f176631840a28ed5027a51242c692491eaa1f2c6314b0f964a074c58749b39616013420584090b961a5c038835700ee352c3ea8335087a26cc7908bc116f52c2e038804d081610242e5835700ee25c40f08b3d0d2e3ccc564c62116163bea03bc5cb009a102c204840d00ee2ce24d9c04d08160fd41cc8ac901960064a78407783de172c026840b08121a5c4b881e106ae103458c807713662c4a58cc69b0f0e3bc40ae8b0e9373118c8ab484182ba4b820f7c5cb009a102c2068205160a07ba395d2a505363bca0f7c04d08da07842e5835700e207bc78794ff16f107be02681ef0b960d5c038840908160fd439588411e66127424b8019098a2cd457f8b19027e04a476a4841966e368459e472ba52e21020f0c5cb00e21f5402681e1040a1caa420c0a1014e0064262813f18091cae205840d160a463a0f0c5cb06ae01c43ea804d0812102c1fa840d089e044c19e897117861a5c7768f511e6e1cac01f852b02ba307c07c89b9103e17c442088cd03c24c54ad6818d1eae512476c4697808602822e5c04d081610243ea80710d2e172c2068b851642463a5c2c56529a91cae7768f511e6e14ac0ae8bd88b971a5c1cc820100e601e403887d5009a102420583f5081a53542b28bdf0aba1cac21e843f08762e142e54b8f9dda05747a845cb8bd2172c5d7870123952e168c785950b320bec0ae90aa96f3453c14d90f2968326bc2e4472b8e9a1cd45d5835a8d2f0e64100807900e20134204840b07ea1034a6a87350aca2f7c2ae835108f2381421e843f027217a434b8b21189a1f3c833814521a91a5e1cc8479087e10f42f4843b0d2e1a6c3958b41191a339417d914e8d2f0e6423c843f087a17a434b8c351a42346c2cb8b41a326425c2fe918c967f2f1c6198c3517de1c7412882fb25e52cee38f94350eca32ba1abcbeb29aa0d5a542c16702b242f23fec98901ad1ac601b87fc86af0134206840b08121ac459c8357040a17c43ea844f022625c401b816716262c3ca5280970d36202454290c096732d0457f859b167102e621e843b01712b26204833508c62d6c1a886fb04fe4b72358c357040a01c4026840b0d622c3c3c9c159212d1ac602683c1081a0fd42048beb0d621a5c61546b1967e2cf45a087df17250d5e5f5804d0812102c1fa840d07820d5c5908b3f167a2d0459d87e10d621e4a1abc04d0816103458283569373308c6018c2113722b24358d52f0d612d6e1428afa86af30bc5f580710faa013420583f5081a0f041ab897123e90d5e34b8b0f170a2e3c5bc8b5b06ae2e42617cbeb009a102c1fa840d0782528ca52807718561a6c5c78b7916b60d5e3f0871d0ed21c7c491891d121e0d341ab94a0985701c43ea918e980f1da41d794910e3d2b8e5719068980b2cdc59e8b3515fe) (ReplayFast.packedGroup 6 0x4c1028223259e156c12081e1046e09b42c48b59075d09b61cc804d08161024102855b00264b3c12081e1044608dc20683f50ac209bc094863d043a0e44155873f07820cd409e813f087a10cc070847905f21ac41d687510c2a0d6c38c824f0f0209b4536884f10ae216448b82b1061a16046af87870e420d5e3e98d1e82530e6400992cf0c7a081411181290d620e64026840b081208142ad8013259e09040f08223025208dc092826f055615840f7873f07ea10341e08335075e10cc5ac8589027e03841d687510c2a1c643c08a6d0b020d5c63d859b18fd0d5e2c58c89192a1f4c1ab458b8e3a166c34c87df0f2516067a98f550daa3d421d7c0130e7e013420583f5066a04f42c5858d075a1d449f6412987320814026840b0812156c00992cf0482078420685610446117c13782ab03de1cfc1fa83c1066a1644ada860716b24fbc16e95ef15e216fc261827b01c61c3c924834d075e04a476443af98f631fc3ef8598869b0534987427b8e7e0cd4844827b087e3baa16ec399002618c496741298252310c62287cb1e2d0abe69b81451a6109be11182ab0ac207bc02683f5081a0f041578c9118fa321c13787690e4e166c63b92a110fa249434c8796855f004c1d6861505ba0abc11182ab040a15840f7873f009a102420583f5081a0f041cc8335075e11e41ad82f9049e4b3c2ad821d048207840658581046e183c092885501c2512438c84330ec609c4426834d117a164c2e68cff12ce33722e6d2a11c2e33aa2c9ccfd2a3633a22c0c24f0c2a0f04ada8af10c0e362c5ac865d027a09c422e884d109e0d3442c85810d3233f44148d248b030ac40a68159200d117e2c092d2885b120c26186ad0c990ebe00983ad0c2a0b741578223009a10f421f8463075e156c102856100261cfc026840908160fd42068399066a4b3c11c824103c201b4216845f046e04f407095c088bf2e0c594442d82722dcc13d8236875f10fc21e837300260eb430a82dd055e088c10285610e7e0134204840b07ea10341cc83350ab64b3c120807100fe3644030813917d2198411b95b50d9d0eb60f7867283c31a5c0688c9d015211e40f0860e85bb07bc3a88672855f08140f7804d081a0e6430c8b9704df0e6410286192a0a088c15581ef009a102c1fa82af04de1a641e0874f1b8a3aa4a768d59028e2e645ca845f16b90abe1cc82050c3207bc3e6826f0e9e2e62137c399040a10ec23c86190026098c1cc926d259d088e111826f009a102c0f78399040a1864588426f83de013420582ab0ac20fd420683c1055a09bc5e58bbd0fbe10b43ab426f809a103420581ef0ac20ab41cc822305560fd41e0826f18160abcaf58c3f2a7a1db448542af840a10ec23c855b08664b242e18c2684df0134206840b03de08142b082ad073210ec23c801308120fd41e082af2a26093c3ef839105f209bca9e42af855a57aca9e86ed121a22a43ab4223809a102c1118bbb009a10342058bf507ea2f9c3b481ef17e61c7410283c107320ebc485834d055e0be423c842707590abe026840b03de2fcc2068bf50e3a4bcc206840b17ea093c129951317e22fdc3a887cb13720d6a111c2ab0ac207bc026840908160fd4206839904450ab6666871d1845088e102822308f210fc17e91572bd655d43e68c3c84470f0417c8463044630ec6058c231796333412882ad12160eba156c42f069a217434d882905ba1d8c2e68c3e84471a643808c21138e270c6048bc9199a1da421792a104a221ec43e886110b6249416e82ad055e1e5c35f86b70446164c437930a8e031f7c3808bbd254252443ab4701a52a1c744858913121a0d3447e88a925421f7c34c86ed0f221ba43b185cd8d661f12155c20503de0134204840b07ea10341cc82ab17c22f8c5e98bb90e8a0e4457f8619179e1c042e6890a8c3310ec18a84788b9b22f41978967085e09445f289fd0ab610cc5ed810117510ebe1c8875a855715840f7804d08120fd41e086190f2a0aac6368cc319524a5438e87df2a5e1c7a155c399009a0f041fa840903de08142b086190f2a004c39382ab087e544c23c824f05f210cc1d787df0b9a4a541c8826f9226214c137821d259d17366348c0718810ebe1559513049e07bc009804d08120fd41e0839918e232ac3b48c51075e21e442892cf043a09c2219c2050bb62d62155c72703de013420483f507820aac6558cd90f9a10cc49586bd0d722dd2155c7df0556248c48e890f069a22f494a8c7518d21d942e683af188118662b081ef009a10241fa840d18e6335c6628cad07221c843e78cdb0fa61864a5a47cf809a10341028561081233140f78cd70e420e6421f951308f2093c17c92f28f2b1644102859b18da330c65492950fbe1da4485834d117a0ebc62585cd198e176c30747938ed21e443ca89230866243c68e929519151de6a95801288bf10cc35c8e17125e117a30cc34d117a18623b6c76d08660d3445e869b0f722fd435c950518711d5e3b486990f22333438e8c208e032f8494a8be28ddb2f4c6058c0d1806302434c8765199a10b43c8469b885e0eb230cc04d081a0f04219876d075e385c71b87b9024a170cb0986192a0a1ae463245cd9c2e38dc09285c32c25166663f8c7d0d321c9c3ab952f0dd90d5e1ab8c93192a1c843b4842d28690d5e70b876d10f221f44878925286a)) (q (ReplayFast.packedGroup 6 0x12b63a98751095919160b3814d204518de37391668c6b4054a3e44b189ca1e9c99f934f0b7a19642668131004612c2319c7a709ca18342de84d70b7518c61b48365039513662bf84d9099a381a30ac4d509860b14309c5e30d5917a629e864111c1178e3ce87a3149d177606d85770a564cac448889724c2208494094608b9b05cc15c85ec8b8f139c05445bb80761e9c6c586a7052a4d7a2d7c251060242022d3c2550d8223622ccc4f5015e502caa845958a5611fc2cf88c9119a21bc44a8677263a15022c9ca3b10e223a42d0458d8aea0c322c5c589027516062f985752991147e142840196b6006c2008082897f1424448938d0771124e14880d51f02090222fc0610101116e14d91468867103c23a412d825a20421dcc4b711222254a3183af916217c468a43ada13e1b9c84a439b8e4a184a035c06b0cbe12c21adc0d1097d0d36030926c867714346f64279a8d202ea031d28900c60c8c8598278861b0224ae942f795fa0c2458342dd917a1dac480867f0f710ac62d785a6821b111c08642af88162cb2156c7352a4504ce09983b885571cd41cd835084f7102c614426f8f862704356426da6fe4ac212bc2912a19093e0bf94ec8483090402f805d2b3d090603e807f0502498a11cc61d051107be04a8eaf1bcd078619b833b0b1232da0e7c5750be64c4209cc36f1bf504de6878d851a2504a62fb85d0821f262440b8e4281eb05e494b409580ea37ea038c45505ed01b62f0844b021e1f1c3878550809b191431940278bba2aca009c121025207bc009873f009a102420583f507320cd4137824100e201b4013808d01524fdc26184c508f2422421e81cf027a042c2b34027812a01c412780cb009a118c1fa826f07321864013801304721de409481ef0e7e102c2068335027214942dd8567046e07843a9885501c209ec12b81370f024d6407a8b8e827302541378013027209b431e8eec84db0254038824f0196013423183990c32009c1378779025207bc009861d0812102c1fa840d02260cd40a2815d04da1ffc15586350d3e34ba155cf371db200fc249885525324d4a136c2390e7e0cd411b81e11a963d4442a80e11b4a095c9ac87808273025407acf170dc23c3204ac071049e032c026846307ea09bc1cc861900da009c00982390ef204a40f7861d08161034089833d066a04e43a7826d0c2a07842dd8537269e149426484c32112036415680950556124c44b882101e90ab614482ab82b24242144c03b10d6124a0f0c2390e9e08dc969885501c200bc13d82570396177c2f187770bc213742b384950c7a13aa09cc071049e032c026846307ea09bc1cc861900da009c00982390ef204a4205840d0272070ca7881cb026e0384af78257061a1e042ab95b50d6104e611c828910aa078409c428984f608dc07185330b7509ee070813d0b1a57bc12bc73f066a4fb4136424f80e201b41cc8619004e0134137812900261cfc20583f5081a0cd423c8377087a10fc09c82dd039f147415580e28273090411c81390562095c11b84c90b7901c6013804d04de1de409480130812102c1fa840d00e2073c21e843f049e008409c82370b76155c1a685e90b8e3c42127c24100fd073e1cc8289009a102c204826f00e2009c00982410ef20fd419a81cf10aa008475241cf80fe4b7402f81e1055d009e1cc804d04de004c12087790252102420583f5081a0cd413d8557004e0a2403f8d9129e2017c09c95130bd22ebc0e78463158a4b720e7c479087645445808ccf15fd009e1cc804d04de09ec2ab8013048208e43bc812903de1cfc204840b081a1864036802704ae0d5c844899b1346267c12782fb039d093e205840d1396266c4e2821d05f2118caf7835b049e0ab45d84357890e120c26185bd0a790ab649383ad13764222013c3f50c3208e439f840b081a0cd4013802f0a3a038c155847927ee032c156813d03964f64af7826d0c2a1c6418685e30eee137424a863d06ae0eb4ab68c2c875b1fac3f28c3a86af462c8c08f1722ea0ffc8ce430d99921792156c51d0b0616242c681370a7a2acc31b8baf2ae23a7a155c377087a4fbc09e853d0b1a18da13dc399009a09bc0098241025207bc204840b07ea09ec046869701524fdc03684c3098a11e42b39089087a1eea13dc399009a09bc10e8779025207bc009840b081a09ec30c85670ea60aac21e8463061a0ab2158c24104721cfc19a82b0861b16ec496892723250b7609481ef0ace004c22d82ac856342245b9825704450ab603680d71652276468484cb0aa2147c84442ab8c32102c23c835b05f2093c1558c2d183a2f14a668bec8557102c20682ab1876306c28887e523150aae205840d0b760ab43f593d30b2a464a13dc26f002609043bc812903de0cd413d843b0ace1d4c96e427b809a09bc10e8779025207bc204840b081a09ea144c0cb017211e213dcb0115fa2c4c1448b11161a2bfc17d82510fc24f4a137c01307324b3a136c33506b63bac13442238f02293a094c0132a5604a20f0c14d02b235fa094c26f02520e4411182050ac207bc009873f009a102420583f5081a0e6419a92cf0ab6117c10e824103c209b4ada8b830c0e0b745ac93ef0ce657bca828af10b7e130c13d8d9101c62ca438782f908c6492413b835b10ae093c48b8d5f061a1c8438e835684db0e64026840b0812) (q (ReplayFast.packedGroup 6 0xabe1578a11079628f2157c3c50786282a11ac3cb079e2872099c51522ae1d6407284c3003a029405182b922ce08d409983c912922534157884f128a4f541e787af12c908d6072851522ae23a43ac84c3003a029415c91670da2250c0518031004a00bc49d83db12921eec4a68317127a09443a28945079e259411a89570a22253a3a2d3932a1e36cc4b0893312ca1d141c892950eca245a3ddc1d5078620b21edc93b01ca14548ab88e90eb2130c00e80a50572459c36880a312421eec4a681d507b620b6499950f12891eee261801d014a0ae449089691286459c26a84cb062e10e43678889111e1af49ea8965247a1e3492243db9276134c018801d004a132c01781d903aa0f6c4ab893312ca16c44d746d18986007405282b9061e25341e4893b03aa24cca87894507860f6c4a486d112c90f26261801d014604cc4a483c9078625944a287af2a6a05d44ba47598986007401284cb018e02ec94480a501461bd418787bb057225344a4916707920f0c4b2902d128918563a8837706f61d3c4de45158906121437285150c66185490084b7243918ce0728483090a432c25b90c48c2b039417c80750dbe11f430a847722ce13542618453129a18cc4d6809f0d56284414b863d21f518ce0ad91668a2b1b7c23e86e505f2039403a84830a2a431441692008a2b12148c086e505f2039428a88e121ca450c3198dc10eb11c6e23b871a91c3039417c80750dbe11f430a847722ce1c6c9ca90e68a2b145431988e111d3039484f48e181ca0be403a86df08fa20b630a875988ee459c38dc45314e518ce27786e50dbe0be407284d5099643940df924524763fdca0393511159145636f847d0dca039403a84d509861224243802b0996145492293430c6614c43cd86ac8a2b010436f847d01ca01d426a84c3091200ac2658515268618cca178639157d145636f847d0dca0be4072807509aa130c26590e5037e3fdc9a880550a2a2244965848f248214943de93b52956293a319c041043a1b7c23e82f901ca01d426a84890056132c30a934322ce11dc30e8491112a22c426184cb0056134c6d58d150be216dc2de873d013e0d4c4a6896507b6251223ec4d5099623a2072c0e512163c5a1c9c6e523390e36242918081cb238406a80e485ab003c11540e5a316048447e892301ca03f48ab8117096e03a44bd4117896e00ec247948f11220bf4a4340fd896e4cea072c12101ca00944cb40e5890a23848ab88fd0076007401291290532545440588071096207c44a892502420204135829301ca07f40f581fb01fa0d4408b85710cd20b54246800501d6261a16ac97d1486277453b83410719045e47081eb028612142418487005e149429e817d28ca459c575905a81fb135426184850ebe15c4292873d0e724fa4353921c81cb1214491801d004a482c47e8121010213d473c8e7500760734269802f01ca293c38d875f01fa059431991672b12069457640fd92d627241c98759122a20b408b80fb01fa4de2072c4851246482c8ab88fd09ea44a400e8025024202041499515100e225440f8803101e202c4328299039a120c23e84870dfa0d44493896b134e03ac1c380e527d20a244da82d509a214f2493c4d50986132c0b2863314c2459a492c4852416455c47e9129053239e473a84d5091200ac26586e50ff2487430e934312be484a491cfb50192238248ed157037e1b947fb4695a6a21a54901490f89aa130c15d86129217009447f4901890a3d0c26984cb24fa0ee47ad43a9a4c60ea2268c4d309a123fe090947891fb120c8ba48e9a9163ab2470c01d004a4bea2eec14f007e1772445c9ad14b60f54547404d89c201321b4c3691115235e03084ae917b3b4c0a88f4491531b8436d91d090fb00bc438c13b0806050240cc5ff2be91346272879b09a113de27b8055032e02bc9c48a688f9f20640ad87ce90d751742a04869a5da378242ed1b10e3a3f5a42dc74d0acd21668b3829d22ad215e18d831701052156932898e909f25d4a92484d8ede2b62414c5b32605209621d83150402293240ccd870f9e05a4774480186ca0d9c1b1836b06d24cba3eaca350fc628c23e7c7cf02b2057479547cf9b0e3b821a2c43b062611e217dc72904420d1443482fa8f8f102c97747c3882e41c23ddc403026508ee11d95008f7307dc5264797873a0c5c23842fb85f654e23cac57d0b791e4e0fd81f1175d1e4657694828ef303b407489728eef26744d38227137d1db60a68ee3028a3b3a3b5c20112051d9607d94f88eaf0e5420484728c93138432486aa8e5700e415180988e4b138424c46b58aea13d4044860111ae51bc35b86b5016620642e9471f885609441c5886c8ddf1a14364462b8ae215a43af93a6893f180cafa42d5810e39bc735826b051a449424f821f01fa014c08b882513fa0b549a480b28c5318a4377862a8e3b0b5c8b946ed8dda2d7c7894701870e2002376cb5f0e551b063a995908d7f1a14272850d2916293c57887228d631364391454da79a153233fc2c11fe105360a690210c6718cc0ac814d1d5e3fea319c14d0c6619fc37286e720ed19fe0a6863320721b8481e46458db6455a0d8c1ad036118ce0a18165029a05647fd86450c661ffc80e42398a4a08e2319c6332035197e2928b9d055a15c2319c36f0c1a18cc25b901f09ca1e9c2de84cd0962) (ReplayFast.packedGroup 6 0xe343bb80cb1f251dde2ff84d50986421c2418485222a134c265802f0136200c404880f250249449f38dc70db60b440c6900b223e4e44367438d8906328a0edc2911d5e132c26181390912135401587dd26820a8c049908710fa4e4c3978a4f0eea0e340ed86a303161dda43ec29101ca04e43ee82a3109e1a8c33a484f89aa130c24386ab0c661dbc29847dd9d5e135426190870d5a1a9c31c87dd105b039426984c3003a0094148884f08fa02042b1882c909f0a4400e8025063601fa416c5650b6d1e963d28ad30fbe2b5a3eec09309062a140c583530682269a3ddc9cd0fbe27223d2c7e50fd62bba3b2ca9b0fca2a923acc7db0fda2964a228a508e8b4e4c3b785ac8da3291c3ee8a588d2b120c6f8463394421f4c50d45ad8b5a1f6c3f68af28b771f6c3f38af68b5b2a4c3e98a8a88fb11f454787df151511f63f687e715dd10563f68ad2880b25843ef8964871b134c241802f028604fc800422d845a1f7c3f389c903fe2a2a116c9cd15de07fc3f68a8e83b7062c4d04133832e4de2072c485230204cc78b848322ea0e34116916702660394778816502660394778918b0c66120c86281db09aa130c07e8404845b0394099918b00ea076c26a84d3098612242418487045a3bc46e290c5082a436c3d2847d0286249c97685be88fb03f47c58d8b131110568c5813301ca08b477886330906400c8624405a6ba10547c5422d81ca04cc24184051e7611f41168f5488fb462c2418133080a3cec25b8d5901ca01d40ed84d50986122424387a508fa20444578d150be251fc6c58edd13123004762447d890604cc79d803f1ab2039403a84c3091200bc4188867091e149486487451eb64f2476e44158c3a1aac4c44405890645d41c6d18b03b6135426184b702b24cec9ae861d0d5626240958ff70dca455a195c39d0689076e47e832b0266076c7aa84851e860394116cef106623d320edc13306561014762847d071a105424484871ab2355c3d288fd1312076c2988a4f25da1d7c3a141db88fa0e3420a848502660cac7a188fd1e9a12dc2028ec501ca26245208489090e35646ab87a5154a103c539868f09de05dc76e84031de20f0426a84d30ec61e043da822d154616ec2d685631536076c4bd45bb8266039477884d309864ed42db8f5b0be23b1a202c48502660cac7a188fd1e9a12dc072847d007e35646ab8ef109861224017805512024b2c2478f5b0a4a43221c6c133065612147a180e51de223f41c68edd1e9a12dc0a289b0871b11f4244848702660cac6ac8d570f4a134c26185bf09aa132c368432b88fa134c261802f0b761d642928bd708fa0e3420d832a871b11f42dd84d3005e04fc202832b8eb20e3447e832b096e14ac913432b91fa1a544c48295293e201c44a803b09aa130c19547458986122424387a52b1516ee3a2838d0d2a23a414a88fd293e2014457847d09aa130c8329333096e41b42dd89888eb323f414a87588e8b1d1447e82950a4a1d661c6949f100e22546e9918a8e8b23a40a388fd0e8a1d641c68695052a23f4a4f8805115e11f426984c30eca106c2db85f11a2a23a414a88fd293e200c930847d098612240178e891d0e4f24864922a8ecb134c26185bf0f4e26223acc38d0d2a0a5447e949f100e225401d847d09aa130c74c8e9b1312178c91384b706570cac2484745826603942c881830a5626d238dd5ad2706075c97246d194c24bb235dc01d004a4e3a34ac38d1f6a23a414a88fd293e200c407803b08fa4dec9f3818d2056134c43e4647901e227435d451580aa4c4a12ec25d0cc111f624291810a2a13bc23e80e502660a54323874522ae459c2698483003a009401786d11caa395c79d8fd902be026c4018809100a203c4218a1f24a23004a8493e723fa413c0c6813b0d2a144414880810316044c30381e70e3e27e234ac48309aa132c34a46d18e2a04cc78b46478266039424184851de2432c86286332bf23dea23ec0e50a2a01d414a84d50912120c01584cb01561b4423e8dc5218a18cc01d949f100e2254248861d019624749a1895f21b511f628a86d101560394099807522ce0a54242815f0136201445780cb22ae11dc22989ad0eb2247436f847d0e363454323921e8eb3120c28a86d101ca04cc8b3815f0196455c72c847708a626b403a86df0dca480c32392008e37144453946478056132c163864703151b46065848302663cec28a84851e8612dc0728ef122ce1c6c8ab451581ca434c368874522ae00bc14a81331e9a120c8f8803b22ce057c04e8803101e12149058fe527ce0634269937b20ca050402a93812456145400e802509960a44040807f2496181c4944745a2ce04cc07282f908a611dc06b894c8da3145414a81331e9a120c8f8803b22ce0394869815f013a2024421880b10ca3a1c74480250996032c8ab81bf08ee114c4a686d1018206340ee8113132e0b1a368c29509aa122400e802b004a132c168830b04d6020492593430c7a0b1a28ac29502663d3424191f10076459c07290d302be0274401880f126e52dc4d6845322ae14540658fe48a2b120c8f881331e9a00ec242920b01ca434c269802f26f64f9c7669064826704cc8c543cd9562296c4d6888b079a41c451e43db8e820d4a1e4d3af14ed04ce28a9157278214548ab84c302660f1606886f4826714548ab80d10265)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121433682af0cc24fcc21d95970eae0d8c1c0839f26820d641768ae50fa62b7a176c483090e089c3968629114e2434176834507af1ce429e435994a21f4c52c434595721f4c56042ed81d61d6c4c642af828e09ac3518b47047e10441cb81db09aa130c244802b0996121421f876f24a61d5c2398363073e4d049818301144625bc0758a28847f0e5c1a2814704d60394241823f055e0bb42d6874f08fa0c0436e85e30d4628943638e5085db1d3411f848311160d140a3826b01ca00740128a8f0fca4b0453f42af872e0d140a38305142108fe1cb8345028e09ac241823f142209dc8ac829721d909de018801d261108fe0ed8359058e0abc11f84d504ee0bb21e6c48322d509de1578397068a1a3c07286a315061b9c13b821d0c52239445184b914e50abe0a3826b055e0d640ed82c686b30d140a384d50986120c24282c3129a027c4d68277147a0d643538a8f14e60f941e191d486b3120c3518a83044e43b213bc0e509aa122401584cb066a4e4c23e85ad0d461d143a7934284e309dc1ac8270844b285c110822514950f0e54780e508fa198c3f28a8714fe128c2ac8a7a872f120c0ed9148868b120c0ed91490612051a181c01d004a4afa157c031003a18f4124414783b603942418303079a051c3a6872f07ae0abc2af855511fa178c52783450ede1b441cb87f113f10e5e24184cb0cce1bbc1e1871c855f0f5c3a68397055e27d43338a97156a1fc42518aaf0ab22ab21ebc72f0e9a0cd42f18a4f0ede0f5c3ed8a0687af33b443e42af8e9a1cbc24184cb055e199c1eb8625149e1dbc37786b90e3b476436e91a08d73120c22a91a90db646c2312ce1908aa38ba1ebc48311150e5e24184851c7e178c1cb43c387820f0c1cb8a5d14c6128c52f42af93de1fc44fc856501d625b20a3c2af091212141eb814724a619aa0a3c1470c2316b407243d7828e03942d683030906121c3a7876f07ad0f36181814701ca13542618483090e27cc1e6887d0b5a1d3c3b786ab07af37bc29843cd828e27cc0728483099612141e685ad1526199c3ec8a730dde2a1c53f86b90ab247942518a7a879b051c18189f30f8628f43518a830e5a0abc3478489090612143a792530ede2a1c3088625114e243470e8a8b0e5e23f45274303828e03941e68302872f120c24291a708aa4752181c14701ca0e5c4f942af828e039415789f306060e5e3f38a02860703940ed8147055e27cc1cb874d13da120c39787db0606281c70c87d4872f27cc3f689fe868b1d3426a84c3091200ac265877526825812157c14701ca0abc1a28a2507ae0e5c3bb43d781ca1f6c51b874f09aa132c2f1836d05e61b343f6866714610d16157814701ca120c1a283d70b5a1d3444543d789061d3c4454345828e076c0728483004a132c1a28397066e03041eb871d15de1fbc3eb8ad729322bda38ec0e50fd21f8c3e8949915e50f5e0728a8f15161f2c3f08a93293229fa157c14701ca0abc1e6c47d072f135426186690d4d0cde7d3871d22910abe0728147055e0cdc490888f0eea0ddc527872f0b590abe14680e503b6051c444839709060abc8ac83cd09062172157c48310fa23848ac82af14b60f5c51c48e194221fb450d488989060b1c1ec887d1112284450d83970fae28844908a0d055e456242ec455229118ce31991a108b242ba319c45508ae4282176c4c30d4d051e0ed84d509a6130c243885d073a18cc0a3847306ee0db421f84390f0214c4353414783b6120c8a48695005e2174319888907ee134c207813f058a0e740ed80e5090637bc784901d028e1194470825905da4d8453e48e189060d1436e9172868b135426184cb0d9a19943534147873a120c01284cb212211e41a28147087a2664060818f1f4d222626a84c30d5918ce42e839d03b618cc23984830d2a222a43ec4d5098619a43554633851a0db41bb85e301ca076c21f8477004a18cc47f82c68c67135426186ab0c7a19a431984c30906007499183d890bb23a4503888910fa076c0728483004a132c3e989ff0e9a238421d843d27e627b406086bd10b923860ed848311c123f61b78e4291d3222443e81db09061d3c21f88e188e6222e6f785e2911321f40ed80e506d60d8c1b283a10bc627fc23b87d30fd6281c4fc860b285921f60ed80e514061f7c3e687e513fe281c4fc83a110fa4ada416c82d14051fa63f187e915a521f6103893c905b1f7c4ff436786ce4a423eec74f0fab1dbc52743d987b23ca478d82971ded1dde3ea8a248eb319a4121438d94621f7c51a41db83b61a5409c890e83b7039426a84830996076c722948b0db6394a0edc48322d6076c26a84c301ca0e3415e87590d4e120c26a801d004a132c36d8f390eee11f433186690d9a0c4403f477789061b6c79c84d509960c3c18d86cd0cc610123acc48303b603941c682bd09aa130c8438139091200ac26593410d461b6c79c8759061e0c5c9f992bd0e5e19d23acc4831e523bdc3a283410eb11d16072874525a91d66072875914790e3609c84d509861ab424386ab0a621dbc241801d09961b6c1c686cf0dde198c2d68315014a3c221c6c48322e5076e0ed848322b1076e241813909aa130c84380e503b6445c1c686ad0eee259406a831b20fe115c5474777890603943c5882d22310e3626a84c3210e120c244802b09961e0c9a0911902d6) (ReplayFast.packedGroup 6 0x1dec1df83f90d290abe490916307a6299a13bc7df15e509d61258146844b08944fd89ef045227aa111c2230abe07cc1c5827508522b0452c856501d6265213ac18903e6088c1d092b704ea007401292c084eb157c0a38669063a092e4ad894f091a254a111c1f3074206241c580e500620074012802f07b24adc111831d061d088e0f9824b0e66158c0c483a101ca0e2c1ec92b70e9a10fc23a8139121e0f04244848504ea088c1e68433080a19bc92987e513060e1c15742758e66134c2058356849703943b2818903e60e841c583d9256e1d3421f84750272243c26984c30b6e09d425c82b304961cc42698489090e00bc95987c7027e0d1411b839684eb051c07287e5047f1ddc55742238fca291a101c19d1ff507ce35c8309028e03943f28a7f0abe15642b28a7714f625dc539848d0a2e03fc54186690cc60f0c4f98a870a8e0e3c12988c311d6214c32a86dd04e9062618480e503121d1418481890f6a062418484d10abe080c4d68a7701d225da0c4c4d109a6130c0c4855f03fe081c2df8223047e07cc388860b249108fe1c5896883e711b423281ff005e157c00e8205040e07cc1d0874d00620094242855902220dfc11f8757055609f413b82470cc6250449b895312aa253c4ae86990b36128c907423f847e25cc4d380e9148508fe33689b501d625aa111c1ff005e007426182070146134c0f9813b0be2186c314418989a20e2c2698487099612140c4837506da10fc21e84390446119456d8a6f13d217ac39a855114b22b2c1e78e9c8313062426883a108e60c5c11f80e507c6135426186ad09a600bc376824b07ea102c368813f07a90f8e3f28a1487ab135426186ad01ca0f343f28a1513761a646128ae2862f062426883a108e6103c3ab83cd01ca1f943b689ba861f1f944ab4189803a00940c4823f068a034c18b81f700f50626072838b07b204e4236846709a20e843a683d50f8a1f2437e83e304fe2b0c0c483e7074200c400e8025061e0b3c1348663069e09221f3c4d5098600c401286ad0d4e0c3c331826887c7134c26581af2a910f5626884d50986132c1ea830f0d9a198c35384d109aa132c1ea830f0d9a198c018831708da0e8400e82cf26ca09221eac46d09a20e840c4c3d503110f663f28ada87ab13449b2824a8313135426186ad027211b423384d107420e2c26984cb005e4e4c1f1892107aa07dc0f68141031215542f383d92a75062626984c303110f56236838b09aa130c35684d127260f8c49084d30b7a0f520c4c5b703110f8e5108a5907c61fda1eac4d3005e04fc1ea87f70c3626821eac3e713420f5450643e787ce0f4c4d447b583fa2532268c4d10fbe0392314c62903fe081c49b462980620074012802f137607ec4ab44d186122a2c07286290f490e2e072838b09a118a610389608447135426983770872088a2ddc20708f113463e987cd15dd0e2e3da80e5071613442af85bb085218a452a856501d62642214c335085118a63e680e48b771f3455e44d18f9a1f6456b447d9536157c54b44298e9a13542698735149e1e041fa82ac87170c2407287cd151d0c2607283090f6a16ea197cabd091a2b82184c0e5089e11f43148af701ca122424387c30cd21cc43318a0325662ba4268838b0612094c53587490ab215941978429158e264407f886c8f8718a40a380e515c21344552848d0abe2af23ddcaa915ca12345604779889649623bbc48d159d1db652380ed155d19b63bc8a4301ce25f2312c66d0c491d663368a7e8e8b1f9453f472d8e5e1c7609c87dc8da3134c26185bd0abe16fa268c7e709a11b1e155951105591ae623e80e48d2b134c017813f045a04ea101c203129919b63f887db15b5092e018801d0eb2092a20ac7f1082918a63f380e48c4b1f6454944b98912120c25c44d18fe22b5a25cc7310c99101624484830c9a19a49b443e58fb627421ecc74f09a600c401284cb005e179c08892c906fe09fc4a843cd89a61ccc1ab43978fca26ea1b3cf8522e10d8e26a84cb03b710eca01414786c6051c0ed436381ca1b841e6435986b21b8436a91ee86b347b436d91fe868b130c00e80a3063602a2181ca1d05db1f7c50d42af942a27e45168a4705f62b5a11fc4c3003a0d62116c5db12f1076e2419170828f120c47e84d509860abc3538639045a08fc1d0874d0d5a051c13581db09a6293c17683f70f020c0c95b42ed874213542698935169a11ca116c4d509860abc3538639047e076c24382ed06c608b434a8530845b0d141164363890623f21a2c4d509861ab41fb80e50f4a134c3c0843f08f2081c20242ed89aa130c356823f03b6039424184cb06d60d8c527822d081e0b142358a610eda1eea116c0e50f4a134c261801d005e11dc43b820703e604ec05184d10c3608b2157c23f028e09ac0ed80e50986120c00e82af04ee0bb41a2836b06c6178c427847707b20d6605481fb01490d1611f8397028e03941828301143628244a087eb0c32081c50a42ed89aa130c15786ab028e09ac11f839703b6007401284cb0cc60c14176894124e21dac04042ed847e0e843a68397028e076c0728483060a0c0436e8a091ca2178cacb42af847e051c13581db09aa122426584850d4610441b382af074224d4acb86cf2af90abe0ed823f08220d9c0a3826b0d462d1c34780e509aa130c244802b0996)) (q (ReplayFast.packedGroup 6 0xfe41124221806208dc39787dd02ae08b40c484d50912132c2428221074211dc30c831d296e11d436783c306e655f2110c23700621cbc3ee80e5045a088211ec0ff07921f6c3dd41578272039401882370e5e08b43ee815704430f3c2b2855f0cda0f944d64157805e134c3a6872f0912121c38c8775027e00ac26a84cb09864d042f1818908ee0d1418e94b7210e055c4d089a7133a26a4110929c846f00c43a6823707160c2421f83a1131604e44878474846f08b401880ff0312122424380e707160c2421f83a1131611d418d83c308460cbc39992b2845b00c43a683350912121c39a8719045a08f44c4824b046e1dbc20680e50d7615941e7423780621d3419a8489090e1cd438c84d50996130c1258a61045a0974368823684bb039c4e6424b855a00c211ec031047a0ab4018874d066a13542618612847b00c43a68335055a178c2048308845b130c3638030840b05ccaa641d18312130c3fe9511057e0a3411e4031840a07440c48489090603941c587370b5a08b4103813900620c741ce85bb08ee0ddc2f1828d0c9900c60e88139040a039411681890b5a081c1c584d509961214af7803108ee0c54367956504ed00c639b8489090600c400e8411081a178c95a423d88324da211ac15b2129081610281d10c2108160e8818909aa132c11a82070cea081419586ce846b0744072822d86c60bcc57942058cea097433541d1846a0744102867503120c24116843f063a16ea11ac205060908b6184839d0ce908162418487045a0f54072820503a21fb4125422d840a113c20580e4840b1d3c3b7823d03a203fc11682051496123452183f5046a039211ec489090e10ba11ac7eb148d08b60e8824b02720c4a102c76f03a203fc09c8313079210fc07287eb047e512c1024225846e0cb2102c189040e0cf42b694bf040a0f04208831d044a28aa0e8c405047a0c141848189087e081c0738aef07120744535822d296e291450e8235074908b60738189040e10fc19e84d509860f041b486ad051649243bc822d13c90a2e241870d26d20a2c1438478845b0e2426a84890b8617645638101145627dc10e8abd0e7a10b20e8c0e70912121c3bd92b312f208b4a25873d0b86279456381d115790da60738189040e10fc18d951f07ee1dac1b489cd0d2a29ac4c892e727f22792182c7a501c908f60738a5506121d3c1f1877b14d61cfc5778489090a0e541c683c1255e4f9410e823d143a280c33983d1060a494c4e68a351b76533455e438d872a10fc3a783e30ef629ac3b1873f15de062426a8489090a039421387a524a6081c1c6847508f2102418e842d14061a6c10e887910a216ba213c395031203943d2820708f20c7433943a5a5c6280a196c9b5091a26fa13ac8f90dd103fe07f8a9b08ce09d409c832c84eb2aa407f827515350cb63ee80e50e5e1fac55140ff81fe2a8c1968aa90fa60392196c43301fe2a8c0c480e50fda29cc18e8207073a4ada07fc0ff1552039c3968aa481ff10cc3338a9f0e920e940c480e7154a15944bd80e50cd215643ed8a9d153229cc07f831d040e0cac98c8479144e290421382550b4e0cb438044338866119e0738aa4886710cc55185f10aca25ec072847d0e5a2aa43ed8a73263203ac52044338eaa19d407280e70fa62a9455484058e6e1c72125cab91546123456f418981ca10141258189129a25143f689610abe15944a980eb126506260c483350e761f74072824b129a1f6c4b4442f866a1cec38c44298e9a2d3a20ac76f2c09101620280e48817105453f87eb151510162028958879f0f3c3ac440584961fc44a643f98906121c29e43638fb21f4c569424b86c6092c07287d912b10d8e09c818906c61ce43ee89688497092c4a9818907eb120c24383d58b560f5a1c1c41309aa130c244802b09960ddc9a0818a86c7092c4a943138e721f72179c7d30fd62b6a125c24b04d60f5213ac7d901c9092e2928189127a09d4179896901ca051c3e989610cd2092a13ac93d0a4a1354265831304ea1b22189c36306260e740c484d5004a132ca16814708f250341c186cd0cca092a189c4d509960c4c36682758cca09d21f3c1bf1f850816102890287c7122424383352a9d0f7e0df86d9235d0f7681991c31f7646fc0ce89d707b3453416b8faa84bb1224242825c84f309e494443098612039c547438b81ce0e2c57b43d5803a009403f43038afe0c0a176c03d05d90f3e2f8862487871cc4202439f8dce22a203bc74f00ed0e5e2749562871f0f7c66543878fb636121c0c03b09210196174806480d7141403542f3887e0bca073c78301cd0d5e1e087a8816b02d4a26431785262d42187c57f16a90c0e387897e85f700fc9d242ed85462122157c28d23a509deaf78adc84a705741ee425189ae37e2111c163267907ceb0f8a5683132594073c0e504461e9407287df01ca088c073838d05f6088c4b082f901ca088c073838d071609dc0f984d509860c6c18e82ed0d5a27fc34c82af04a20f041878a67085e4a8443d918710c25782073c22303e6039c18a896081cf088c0f980e5071609dc21f818908f20e545288729090a12249298ae7073a20b4129839f131a0e0423b83c117f2088407342fb844607cc072838b04ee10fc0c48479072a29441cf898d073a20b41c0847707820bec073c3032a3e039c4e4430f887e) (ReplayFast.packedGroup 6 0xa2e80182f284f7424414583450712426c13d8313075a451c1f2816501fa3df21f2c3ad1b6201d49a64313896e0eb480190a685570a1406582b70c7a503c191807324dd0a2e848828b06260e2476f428ba1220c4c76f828b0556262485b80fd1f0d0aae15584e5006e12dc13d868507ca1cac40388950922187416386aa87cb0eb48a342ab8316361c25b945326ba565440288af1a2a17c4292861d1612535c1558bfd044e2efc03c865e87bb54046f54305803a139439184d906090e2625b835e868b0c4c76f412fa52e050c946829509c60a44a6980830a4a044c0798823103e23d4466812e86270c4c3ff8313080a0e941c4909309ce1bd49e0909b1ef64244aeb84b706890f3ea42933487170fe45a54313880a0e2c1898409212e4a3415c9593252e050c847907b0f1a0d04148808329a6044ca87852501e62d2c40f8511119a16921b5c36b16950e2e2028313251a0e2c16283e521190e2e1e7840506260e2c94643cfa65a0c4e849840500860e9485883cf06260ae434b80a502e613042628ffb07ba424404a84b708190f7686b86e121b50c4e8488405079e0e942058313081212dc02190b108220ad41a2d07b07ba0fdc1a24411896e022402180a5098213142ce840da6560ee484c4409808642c484d4313808642c485e90d7062610248424313896e55cc1fb8312881710141d280432162575c84d4409856a147a202c0d107490fe61a993932a1e14e42b843af912a0eba1fbc4b7097e55ca1fac4b72b5d0f9684d86e3213d0b4ea6d82d3255a23621f1c6e721890f76848909b2ae641ea1eac52b0b3d0f4625b9090879f0e247bd43a5874a42321e6c78b0bfe2a44a5743c98b2620421d2c6e7213d02560ce80948713032c13d850d27c60e24061805b017a01d46d78f88871309ec03a80c3074a0e241e1c01d2a0614349f186f9011a276c0e3837d06d10e9602180c3074a3a2c1c443a584f6030c1d28389077b007437c84e90e4604d4a5d43a581860e942748388874b0614a5d438d8efe0ef21c5ca1305910e260df909087074cb484d436d919a207c079436b8a760d4a1b4c01d0d0a13a4391850d011a276c13484d90cae32141b1cd290ddd0d1693e9098867b1d44ae34335aac2005428680c706760294263948a865f0ae464e432d8d0a1434b07948b0cae09a2195c60728c50c7625f93cb27690c4e93e90d486134a1c84e42e794da15242f24063856a0b9c063850d00c50c16163941a85eb17fc8ab42f3a14e1b9c86d428ba0fa1b9c845427b84f61b7c846427ba15a1b9c8734269803a1a14286808f09ca1ac49a14267831a06ec9728ffa84c31ffc7e9425d8aee2412125c0c501e908fe2f6814309c6350c8df8fbf0c02534c292823f228e05cc81b8577031e167c41b92d8847f468c30e94d30a4a46fc30085ed0286410446888cd1096207c5098909220908f61a094e105c508de292897081f306fc7df40f381f2000c079422d80aa13ec96f800326f508962c1956e844300749e389db12f107f600e826104ce00ca0f5c01d089258420e8c05f04d106261fe954282af032c8d34147853e443207fc2a508b5039e0b0813281cb1d4c42d401d803a051a054c1970d6902562f9941c806313bc68a9405095100be02a88da803b007404a402b86d60ddc239402586de375200ec0e7005600c40c484d3003a009426580ff010219a407280a9079e00bc0f885ea8153039401881890abe081c11e402f8062007401280ff0102135426586670d92062401580d50192033c397874d0272293c3ba84d3098600bc0548669051a0a0409f80e5079e07c417a81570d561e741634157a5fa0e7c1ee40ff824200aa073c0310e5a0252054c0310056062400e802503ea0744015818903fa07ac0fd809501ca00c439780ff09a6132c1e787dd06da50b42f38555046d025618484d3005606240fd84c3040e16f410080310906121c07380950e6a14f40738991139a03a455e4095939a00c452a83cd01da2af2015c03103120074012809500560e2c184898b063a0202015c0a90062062426a84d30912132c01784850e5e055c11083a10c3204e420987dd08ea549423b83fb06e6050418e86cf0cc219bc015834f078500ae3a684d50986122401584cb26820612110c22d04420394112803084430254018801d004a0746334808082af03940188189083652dc0e881570d461ebc42685b1079d074620d80e50abe20a43b783ce82af062420d94b700621cbc07281390fba08f204ac0e5015200c407f83a70ac6055c04a856504421a8c0e88237847e1fc41e4422183120e2c184831b1315025604a815700620e9c05484d509861ab40e8c139082611d423b93c10705025601880e506121cbc2b280950fba0f3a0abc031015207441108237045a055a11bc0310ac6039c3a680ff0912121c09c827b0e320f0c397832e845b00c4396830884431d340c48489090e027c3fe831b02720c24397871883a300c42b180e7015203fc0c487110dfa055c3ee8309065e262c13d831b0785055e01885650ac6039405481890716294c0ab83c303a252dc1e7415781ca03fc3dd87d9047d02a609c8157006208dc397822d0e9a134c2448487005e1c643ee8775027e08843cf80a903a312e41e182b303a102a60728031015208961e7855f047902a6018872f01fe130c00e84110152))) (q (q (ReplayFast.packedGroup 6 0x147c017434ba62e25c428486cd0d9e197433187c1276615b42ec857085a7032c78242778dae3c5211fc1a3025e3c4a088c3950695037eabd93b315da153c06f8110825f09ec2f1827705a60fb426886370dca04bc2e6949c825f138c53294d30dca149431f80550c0201d411f80d105224a5c041835302864ee436b812f0b7645842b09516825f03440979164847f138c30080ff228e0b2436b859d0b3608fc8aa8677073118de32686e120551346326807520121b9487485cd21d6166c36b808d1b9643e49d690f487db0b4c13b85e307da09ec30084d10c6e1b947d180d10b9a3e94097c78d068204ba31bc6e506b63e8a1f6c27b0c0213447c642d384ee09ec2f182d307da197c317c6e122e90fb619890ec85a71b941f682d28987034433343ed87da130c1f68fa68987032c8a443ed8c420fb2169c3311f26032c87e42778bc618dc169827714f2015413d94d30a4a4f8413d864d0cca534c29280750cd605743178811103a1b6c8ab80d10522173404184c322c518be35984e314ca18fc31793e724a20634168915301a20a44abc85cd1b22017c705916306a6209c330834112422d0a335c64d0cca138c300804300ea05748cd91950b1219ac0c693e7102a210c0ef81130cda0344042466d811a38a49d6466b80ea0e64284868d13ce4e8a332c35b2071193630093bf18024b5c90d427785a618dc02a827b0bc6023403a8ddf29a61494326910701a20a44abc92970106017c0a193b922764eb42b182768c9b534c2928ddf011a13bc36f914102ba359c9d6913a85a709ec2f186370c9a015427782d30cbe46bc06895d120961994333c2b902e61a5a332d16306820214a8792010f5e560c5a9465f80aa180425b83ed00824ccca0e8031259622bc456819310ce203c44e848f24a252c4462954085a709ec32691710dbe12dc1f68041266622bc16993f48cab0cc48ff464d8662447231bc5e30c2609ec3008fb109a3534c2718a650086030c02d8a7500fa199426846299faa032c8d7462580863f5472794e884f3016c13c4613a2e218464c48fb08bdb3e744c4911c8bc7164c8c745bbabde509a2d7c6d700aa13bc25b957325962244407889d27ce4944a8485c12962065412a924f0a8a217a2d6c9af0bd508f601e82970479169e00782e28b3b1e3402584e329a6126c292861d136e41022cdca1f25ae362211ec15b04791666284948d13c1164e370919289bb1b5c8c8446d837e3fa43728fbc8347068c236827b0662137229dc5090d0a0a449e093e724a2063416893f30d9a0c843e0865d0a764ecc2aa457f88060c822aac01927f514ee2c583ad0315137699693c11e110fb625b933300820fb2261c11309b911b60d1827b2782032c75f932d00aa3ccc25b84c308d912a645788ad10ce22742488f190951130e34285551d7e130c456853b1a291556b07864f006214ee3028f5489bb0d0407944cb82c6127a098c6570261130e02a92cb26a214247a743c988a61a720d1c1a3099609ec1e4932d1e110f26996868509de01d4021848909860f247db805509ba451caa681732ba240ba26ec05502c613748d688db0a3f4ef49dc853f0a4a145e089960c89bb13a420b902f22ae30040c784d5a712088a1e4c4c30c0201d43428489008613a4046932d09de120426a82c52a9a4c6ca17814302e618e4316879d09a6022402a84dd0a2e4e042ba83c88a2f574482444dd8a12522c93d838289ab01d499686850912130c30084ef0c6e058c7d3805509ee45bc27484172ba2135226cc163110a2b4226ac6e7209d134e3738fd889a315842ab8b868997068c9969149265a12e636f917284774cb4729804309d2030c02d8a751a863a2c03e8281047612e48ec44c3a65a45b225cd3b308a60d0405c8b4889470eaca2c446da58a3d4a0d1c27b08da068c1988f0e890f1b9c76244799d66015496593510a123bf20d1c075090e0cc43428489096e068c7de805525964714284935122ae22b46ae41a38d0a12240d1804109d21a1425b88af115a21fc43384910c3a321498d8783052a0b1423c805525964d44284918c88f311e47e344898a1a522c41944878662440c3739138890b18148ab41a383463452241c6e71ec10b4e99988ad113a203c25b80552596166492885c105a652c2236c46d066209ea23ec08b27fd11e6229815b287111b68a786df2321119e13483050c5a116e3d386a684f709ec8494433935e238a1a7c6750c8625c439982910ec2158c4cb8d3f15420acc1a7427babb609ea217c3b3028110b61468b468563063416886d2803b0074158410d803a0432213c01d0f61109600e8722882f00749bb4411803a276a206c01d1c0d102e00e90de881300743784405803a26aa1f2c01d28850e9600e942a8733007493b4383803a1372019c01d006509ee1c1827a8313190c329828d1d4a5694532897115f652e426284c72a8606241cc84171dd64c5c3df8780868b158c338427b84f60d141f283a48803179c29f85490956193c339928b0d990fae03a93a90e150f961ff909087c70a14022840087a30c84172957a84f709ec84843ad8b1210942c5435f8f4e0c4a13dc345096e0d7c13d428b8f1e436a13dd09b068a09ec1e8828b0f4e4244189c4ef06260a54a4789310e0614942f883ea862722e44578d150be24372145c28b07c64282179c2c129c9) (ReplayFast.packedGroup 6 0x413469182ad0ce10e5e8c7827b00ea4a4c06891910bb245b4161863d00e60124046828d154238149348661048a4dc425b8d15115e219ca498525132e37843388a530e9a1d7c9ac839685a703b4a1f82d30dae032c3728f2685a703b4a1f82d3156e3c4a169c27b05a603b4a1f83311e11116e4c48f3685a703b4a1f8f0e838728ec9b8814308fa15dc33b85a10f060e5a0c9c4e9131104be1be83770386279a076c27b025e03b4169845b04f604bc07682d303261ffc3708f3a88b7064c26887ff1e6d0c1628684e50d0a0cb4212948b08b5064e0c983050d1e12dc68a88af115a219c44e957313123acc02a92cb283a52c477e818d0a7e15f428486070bcd064e0c983058c0a3c5a0c9c07508ce010425b86b31a2a064c457887f10ce124430e83051d82139434286a71d8a1e0c3d38eb908ae166414886752726056c1a094bd18f1166606b866a860b14344c480cb09ca1a14a4586a70f4e0c1223cc08f08222622233c4b71dfe34cc27286851e06181468a88ad08f20cb4233445b860a526c22d42d381da09dc0768f13025e03b426882d301da166413d45eda49a3d722ccc5991cf6064c3028f608b33496c78044d1aaba3c22241d55d1e350b4e0768eb501da0b4c07686df0905122630285fb1eb50d7636f8f248607181c2be81d393c213941c181a389ca16ec18140ed825e03b40d140f98dc247f2076c35d00ea09ec07680f903a612240ba84e7091e12a606894ba891f1b94a4e4489a76e09ec8b78a1f10221b8441893c9209d074e273808d074a1a2c284857d0c0e278434692ed276a4df434793b703a61b948a4435d84f603b403a80f9276e0d741f3c0cb1f4d0d7637293b71c3620cc7db41d38f561cbc14895ba81f303e41f3936c81f312dc347807503a6010431086e52ae60d7444a88b11a2a17c424480f901963eba244c68f09ce02342be83a50a12278433b868b0d1a4bb49be93b511ba1e0c152871283a7074c17dc0cb1f19074e34781bf1f1903b613d80ed03a619949db82fb143e205442193c1032e17ec021889f0c6e078c0ad915885f74edc0468411278246b437391fc847f056ca3341d380aa1acc03a84b72596074c11f8193008217c430282fb24810f0e16494a885f712dc273808d074a166418e868b0d1a52ac976937d0f5508fe02a84b7259644ec2be85090c0e518c4568d150c0a450a0e9c055096e4b2c359823f032618142f8808d0822010c44f916103a64f0429283c283a701042478891101e4f9c0e981d706820bea1e1c0ab2602071423b863720e6063c62c423f811a1044021889f09a2015425b92cb007e13bca0e8d15031e22bc254901310ce54040ba9503091e01e45ce40ed80ea03b41e193c1047d0f0e333850d0ffe189211fc075276e16bc2698fb681db09ec07693c10c2103b6076823e8717030c1e140ed808203b40df83699f820d563738ff681db023403a8685082203b430285fb09123fca076c685096e139c68a88af10ce123c24883550c3a4c6c35382950f4211dc31b83531a062d8467885b101da303a11fc075276e08fc1c58f931ba20da211fd3b709ce023403a84b7008617b444f868508224f042448f911f363e3c229815b0bf6555401f88af116a0d74418887f10ce211430e823f091e079c353829501d6577a2d7c68506d21434a45423b852a327407f41a3834604bc11d86d70c7d08ee0d1827b04761b5caf483e78dca16ba11dc6d70d1e1b941f380cb1f65068e09781a3047619321c5d3b7223908ee11d827b096e015496590f70cda03447119163232a0d04303838a8cdb09ec11d866d21ee010436f84b700aa4b2c8e58607090a12dca0e8d15031e22bc81c886726b519b68a081930c0a49120d1c1a3025d19ae23b8b60834708ec0d193b7287a18fe9db917283474f0413d859d034618fc0c9c4b700aa4b2c020941d1a2a00c40c988af115a219c407889d091e124492894b10c3e095446a92ad0ca1068e9db90ed278212dc02a92cb0cd61b7c88291570c0e068c30284770c6e340a335c4b7221244f48a2860703463522326c7ff22e108ee11d864d0cc9199e9db8fd48ccb4edc8b8464d8476184231fc605233d18de1e4915708ae451a1d7d32d1fad068e25b81a3075e0d522f1c57d0a160e0a11fc4e70086350ca548f9b27923d8a11dc23b047d1736a0b85b68b3702e43cb423ba78209ec2cd807504761b7c3ff91488477173411d85e28b37166c13d8637096e09ec68a88af10ce0d5423b863f0b3b1b6c2ce463f896e45543738ff922ce030c2298b608c6f18142fd91988c674ca48a445e3a65246c22ecc6050b3b1b7c8ab459b84f64f0427385bb0c0e068c03a84770b3a166c28582f1276e0cdc7ec86330c0a337a2e6c7ff1fad16ee3d092f48b3b181c0d1847700ea16743028fb51c2a389a2cec041096e181c2738d15115e219c2478525276a1e842cd850b1f6a54847d1459b8c0e15f4273808d13c20e0c181c30326b1147e3029174847f4f0413d823f276e147c2ce86df0b3516766b48f8e8b3735a47cf451fa1da134425b8d15115e22d4433884506aa43a4268851f21e90d563d382c5113e00d41aa451fa012546487544d18c0a17ec89f423fa782181c0d193b708ee43a487d84590c0a2d9411f80c31f2508fe25b8d028347139c3d3817f0f2904be0d1812f047e0fb63708f16805f)) (q (ReplayFast.packedGroup 6 0x24c25081c300c6031406680cf01464072066c0c500c64cb480e40c5818a4ca46ba86df0dca02341b7919b232a382c9d640c5812612840e180630086033c05281510aee3a2c8ac83cd22e90296372917081474a3407a82c8812b0314125957680c7024c25080630385022e02180c309d23a2c0c280a280c70254066808b0336029436b80d30dea131c26089190dc23fb491e948b00c50296045819b01a61bd426284c125f2246415a80cd012a1b5c811814301b602943708287051e0c8c19492371d3648f465f81ff03da55220cdc48f0129022e06680950116365c8088d990dca1b5cab9903520d64d147b7927d07ee419a045c0cd012a022c12a80cb1f59022e04a86d7012a033412a803f01b60be4370913900aa022c24095731122203c44e87f327ce49442e082150426066c17a42558d1e1b5c23686e52206164c8e440cd812a1a3c0e684ef09024cac4488895101e227445886e10dae1b94ab58139079e0fd406681a1a7ce49442e094b1086a095408081a10a8a20ea1fac1bf1ece40ec25f9036879f14ac045857725760544349869110d50bd692788630ca1025604a82f5079e552c8c743cf85ea463c04a82f5229e1b7ca79919085eb025417a80d30dea131426092f90286552c0248e3d22c64cac29585dd112216048378e2d0c16518c7b942f5812a0bd40df83cf207219947b986df24fa41d425f906e879f15dc01f932b0a56036c0a885dd1122225c8b1926110424a040bc82bf1bb603dca7785a285eb033c94940cd9eee033483940959d5e0252052c055079d025604a80a526c60fd417a8f672656224432384bf20750fd606791c7220620bc333914685eb0bd41fa40a5812a029481a864d206d02968a780cf07ea17742f99147105e472a04ad5a7012a029433686551ec919b60678fe91f3220bc7e3866786822e9495346558242033c30586671ac2177432a4667819e20bc1fa85dd283d029605286670dce41b2333c6df265612fc81440a5814a199a335d50127b5199e3739192814b048406786df0c1635842ee932b031a08240bc84bf22c9025604a80a51fce3fbc7b885dd019e20bc8b040a5814a3dbc326d4712ad5029602180cf2b623fa47cc84e9105e4dd40528fc706824a9c6df8b4a812b02548128095019e048432684e924660fd46b085dd0be219560c6916302f20822326d37502f245842ee918c812b195404a819d0c9a507427485f92475195693e86548ccb4cac8344655a656408a326c055266a204441893750286036c449463f8942189604980ec8c231b9c8ba443d9aee0dbc2f8820f041210f412045d988fa1eb22c9d57307ee49f48e2447d8a1211f22c3c58707050d761ae8f5c8a5f11dc31b8b608a37142c99844458dae45ca1a7c6e51f610c0e373920284ef091c1228eb104320ab4ae542638a160c0a0e1c0ed0386098c13b828d0c860d3c03a828d0c862d1c0c480d700b60cc63218971051a273c2b1927484ef09ec13b80ed0386098c19893331e110cc61988433896e3c22198c43305f20cc4456880f27ce063492884ef2a12287c44e88730c0201d4a5885c10e96193c16886cb0e9e0a3432980450cde19cc3208761088a4a6c040957b0aca1f0421f8c831a06353438f44458e9e008477587c1088a209c76b4433866222b440793e7031a287c277887301560a34022807501ae146c25b80831a823b3c79a92dd0b1214243e084328a370cc405580d7115a203c2779509143e227414686012962020c5b78b2f0aca15845b8945b16d90cc6146804500ea0cc49998d411d76143403280cb00b63c6cabd86e50f320bac2d0844b27e50cc6198851b01963ad228dc52f1d690cc628d80cb0661146e2d0863d116a21142c984b71d763c6c02d89971e76044c28d8d268b43116c76045938b260cc61988eba8b270a34300805b0b420b041b882f32836106414188410b25168602d860103161f3c2c9c28d132e56342b28c188a5f1a3c0df8f0888cf1b9c79d43b58c860d3a13bc0ed03863c3c131c2630a5e09ec233827681c351242c583b501c1119e50986e506624522070c0e127423812131c0d10dea131c2608285056a0124233832929163a94011805d04c6090a297c59304ed137625b916c89231b948a743359dd655ea13bca1304f609dc19a94f3066245c2233c28d08cd0cd6509833488fb161c3468382866b53cc359821d2bca01548fa84b7295e00c445788ad10ce203c9288255007e524c297849084ef284c19a827b00ea09dca7983311fa90cd6509807529e60cec15a8334867706fc8b8427784ee53cc7f44277942653cc8fa8e9504ee380c15a833a84ef06fc8fa41c381da070c23e827689a305749e88f1688fb09ec50986d709ba0cc48b94467856a034419142d38dca3e8a0e1c0ed05a6070c78980ed05a6070c31e828d1e2a11f415b846688fb1b7c7824467aa620e5e03982192af9070e509839708ce120413d81c30caa0cc48fc80a91fa9119e1cb827b08ce48cc7f493c323e9119e13d929305864dc431e80d102860a34550919108ce3f448f980550bf639349c54467896e3eb402a92cb0dbe47121cbc39704f613bc0e1865506623f5402a86df235e0ad406895d12096130c1f141c3809209ec94982c30c7a03441468073048e0864330859d058618f412284e90c0213bc24083311fae0cdc92888110386) (q (ReplayFast.packedGroup 6 0xe0213bcde71c4a05b47de425ba006472212ac61d045209547d1424b807612dc27783130f4e451c151872b1262523c4058803100e17c4292884b113a22541c0861d0242092a10ac131096e23c408b848b009208543768e6c822f045c37380a484ab03249538b4b05260a041a8928f0df64c944c08a04846f012475a41178dbe04c402484a1046e095413b811704b609ec44d821a822f045c07e86e705fa494440788ad1a2a165c89c425b82621b7c11b82550dce0dbc8a28de304b509de09886df046e095427784b706de24c4a47949f1cda1fe429288030dce187444e80e5096e523c29284ef126217c48a281210852096e0b68fa084ab13bc25b82991cda5454498948f0a4a1b9c3fc861d100e2254401889d1016212c1b7825501cb128413d86010be213bc072923d1fda05bc12d866f0cea193c32e8761094a4ea41f5853f2b31096e02d80e505260a049d483eb0f324eac9d9854f0ad1095673684b7291e13bc498803b0c3a14942f884b709de04842b4853f094e1294005864f0cde09ac11580eb15f203249958fec846f1b7c09884b7009208dc12a83130f4e1b9c8a28859036a39b47d042558dca43da11bc6df026212dc372836f00921284a8a82991016200c4028e6d0ff2212c44e88af0dce08dc18987a704aa09ecaaa83c908ee1664538830504c6490a12ac13109de12dc49885f106261e9c8b3948f0076048430e8525049715a429f84a7094a002c327866f04d60d041154237837e3fda109c0490435083e0248f08836b0dbc18241afa65a0b7c1aa41798b8a21ba0b6c0c926c20a4c953411b82362bb20b5c4e50c1a1e9c0be933f0d4d02c62848055101e227405893e705a20634366926b1dc9051e36786cd0f7a195c1a541318262051c8a4415182d629220a3d49d265a454a098c6110dce4cb41c9405d8a12011c02a81210c1637d402e84c50f7a17242f2818d035e06d418b853f0f224f9c3b088130ae2228424a9437095501de2f3856f0ebe01da07fc055101e227405882b127cd02b630e8236814b012478b405da62e18aa024c05d0092066c05680a481a71e9ca1740ad80ba024c250817b01d90296024805d09ce12a2024c0a501a6012425b9148814b012425b805d012612840698ecb01da03fc372805d009212840498ecb01da034c05284b7015604c40a18175066e3b2c13d8dc100860a340569163058618f413b40ad88a6407428f80ac82634dc48b840ffa87e3e9a052c05d0126128476580ed29e6017402487ff096e0292069d3b700b902562de933f0e7214cc3cd84430e3200b40984049a6ce012402e817526e20252066c0d302da4be202ec0930942070c723805d019a13740a840cd812612840e18eaf0425017604984a103863abc02e8213012612840a881c3096e033202ec213012612840a881c3096e017407f8633235d03fe1b784b722e2033c02186df01fe35d4090916f16ae37c48b9860b0a1209046c687c10d9d03fe6bc901c80bb527404984a102a2070c10984b701fe033c0bc812111fe4a9c6d6825b00ba0a4c6f78df106fe5624232901d041e35d4305916e81ff054425b80930942070c10980cf01fe1a3c953950121da0b24599915881ff03fc0a34213812612840e180cf251a138c9ba817927e2468a0a8c1510092024c25081c31cc63eb4109809309423abc0e142138426054402480930942070c731816d008635e4067848f1faa4cac44a88b1024210f468a42138092054404984a10386084c0b6929701a6398c994836884270124731816d252e034c1694151812612840e18eaf042652740a842138dca05420d0c80f113a06820a8c049127201240a88d631af21304262824a82a3054402482130dbe48e48ff8d6326561304262927d077248fa109cd7900910546024893902a2130426284e90426092e8e391af265649f41dc91ca8427054427484c7098245c4373935111224cac91d41519ac60122025c6e11eed01260258048812b3b2c31f404982a2012480c404b812a012c27383c5039a18fa024c095039a01240a8804b0126128407686e122ae066e27383c48093084c0258095039a128404980ed09ce0f140258095039a128404980ed1b8201240a8808d04960854161819a8497054404a8c01101e22b427784850a250256250809504f5085647b8fc082a31b940a84213a76e012a0f6c63708ee32020a8c1ed02a2409ca7986df205107fe97693b482a3012c3ff815083db128404a862482a3025431f82f902a2384419d4151812a054431f8fb10096370425082c3009202340cdc28d29e618f41228eb11c0a2a8415692692b95054604a84a104f6012c0498c01102220c49e480ed0dbe1b9c8ce808d02a210448cf4151a9e6465a04acecb0095018e3738fb48097024c25081c300c6012c04a819b01a638f4ac990f300c602540a8915e833702542488063012a4ca48c7406380c645b404ac0930942070c757809482a30d040cd40f58c5e45c204ac09500c603d4509914881eb03d450980a481eb4ca4a7984b88147180413d409580c6024c25081c3012a03d40a880930942028c0e14151819e43f48178151254e2c240bc866b228d03d604a80630c6503160bc954c812b031404984a10386018c07a80950149028e06780a2812b02541a7419b86d6534a07ac0c500c64ca404984a103860336ad38fa6818b) (ReplayFast.packedGroup 6 0x73403a80d30092128406b835d029e0bc423b86370a5e2d1425b8336806300c41558116806308dc0e9820f0386032c02480a508b6122405281cd00ea045c069863d096e007410e84a1008a0a3402d8081029e18dc23b81ed1a0615942b086711a0a340432783910e421d6c018891300ae09ca0a7c63d051a2d1c27287a705820dc40a78073151238141a486890d0e19fc97686610a4616dc2ac867083e71394ad441c38386007402481f30dae3b0a0f9c1c303a7083c34789888387007408b80a5039a01d40698049038634ac7608ebb09ca18f40d184b7029e421c31b85988387181c2be808f08b6142c0e9401d822e0aac0248433003a070c02480a500aa4b2c788401d809210cc0e18509003a01241f681170afa02940248f371ebe181468a832b1159070e076801d0092168200ec1170b2202940e680d300921394342801d015618f499c814f01ae18dc23b894b08221a9c0e185fb032e2d94a0e85ab090622dc23341c39e461b9c10d401d8d0a045c27280a501a6012431e93390d4e0ac4272863d26720734342814f08ee18dc03a808f0a1a1094208801d0b52070c0f985fb182507ce0f986850c7a053c0a48d3d269907ce27284250b0634bc9a641c39aa24d320a7c2c12ba9045e25080a5039a070a06ac2b70d0a07cc06a82850df61c14a4595bd0f5a08c207cc14f022d029607c80a485bf0484272863d051a4c6cac682c105a70ab469f42b1890e3ada052c049014a1b9c78242ab9c72034a147c0491e2509de06a82aa84c32adc06942258d12161a10dcf5b08223d520c3c411030e4ed20d3c4e114c9051e0658ec28263069ca2f412d88961e6208bc12d27cd03b602483ec812b04e4342816b0c1a13940b88583012a5062069c1170942034c75780ec81a7045c1c4811701a604c487687ff044a09849969135005e086c9968ddf039a01d44c78803101e49441689143028e1b6c8a0426181a6045c09890ed044a032c9968f9c844b08941308291039a01d44c786e110061b5c40795ef24a24514168814684c31b840658fa0844b0bec87a87ff0dc244e4017c16100aa07342e1802e84374cb489d40d3844a045c10d80d3007212841308295054e0a8c757827b04ee0584300941510062024407884324a20b4409c932d0522011c8b195ef0642113c231846903ce044ca414277854e4cb48c74261844a086c098932d022e00e404c8803101e287c92882d102720a44af78261028e4654370919884c309848cd86e1233d098636b8ca68497499c3664225822e04e410d805501a600e427784a122da03d41258295044a328c6f88d7d04f60584a0a937b26f2200c80e8197101e14ec8b7424b80720264401880f24a20b441128eaf094209ec9bd8a1f02c24f9c0c688092502210c4058883052257bc342813922ea40748b7850927e61b343e0865d042a4ecc8ac855505760eb41904225a87a45ca10dc1170196086c9968224828f14240238985028d08964768fb084370f9c08b42158c0220643c58457250a079a0c8c161039a170c3138ad10aea14943e687e70b9e079c29f85168263045c07cc4a11d5e09ea069c131022e03e414a8075094209ec02481910ffe08541b384e501a6328a10ac2a300920d9c14895ef034245bc0d186f32a5247620d0c05510a906463ff83e681f300e404c8803101e04c403a84a104f6045c07c819126f6287c9f3818d2aba139414881a10d0a1bcc10a841708220e14827421580720264404884323fa41248b086050b06057c22b81e70682044c4408555218d068614895ef2aba139401c80991012210c0d086070b76068c37991750c0a1b6c8ec815f08ae0d4c0f38341022633cc42b8ca0834347f436d91fa832303e409884a104f6045caae80cb052206441308fd9070a1b6c2088fd683230a44065955d0072026440488431016220c2fd81a10d0a1bcc7ec8fc502be115c0f181e7031a06440898f690aaa160c2518140834355741d786db1fb103e63ff813100ea128413d8117042a00e404c8803101e4f9c0c6925105a2287c02a81a11006227427782911a2e03e42be86070a12100207cc0f923f1085608b82f90c521b840658fd8842705c41128bff0a720d4a0dac1390522011caf7849283430d6490086d72405067e3708fd882633abc08bc049094204c408b819f01da06d40d08f21096e084a0d0c0491d6e012477a81a109ca010469d8de7096e18348ab86db1e4e1a140b591470682085479183a5030e0c7210ac4b70bf20fe467c41b58262045c0cf8049096e06d47908213a2ae17fc6ec41b580923bd40d081b50c8a3c9a0d0c4b700923c940df927f1d6e541c93e84bf1e45067e08b8131096e067c0d082131f1e085407e82551655084e0d08117033e04c425b8213042b400c8814213809206d432291088343067c0988117220e06fc7c784f91cd9067e10a811702620124250824b1cda0a8c8a38255033e09ec32f821a833f04c410a824b022e39b41519147039a04c47368055022e12dc8ab86db042627c42ff8d15283a00c445788ad10ce203c0d0838124a2067caa08863249d084e1098255896e0d7a125c215022e04c41259157094209ec12a889b096e01242778605043624c212ac4b709de0c4c3d3914722ae0a8cb00424b842a045c098824b096e13bc322915704b609dc2ff89311a2a0a54457886704aa))))) (q (q (q (ReplayFast.packedGroup 6 0x39fa062d36f0c3a14aca2b88092502007406280cfa12a4c548c240c5803a1a14284948b0b12515c404928102ce3eac84a918b00b606ec301849f01821e642d2915d05d2037c3c1801910e21aa205ac52b13a60a340228117168e5634337915d055a197469f82450492044c1d3802d003603c492580db024202d47fd849f20c902d606b80b515ea0dd40d9813a806300748c18031003a4cb408f916b045206a402180cf018a007411b94f3035e00fc295801d22ba13ec3428509291643c41a0823d01b603dc6fd881b0482182c3e080fe847b00748104229835208a211bc1432a9a2dfa114c01d212a015427d801d2ba240820d4c04309d24cb400e8d79082e08148ae8169045246a485d81a923d508a600e80551af213a420b8043040a45740b4852b04524ee484a4229803a4612113c4590c06078a10dc7ad26061bfc31542118a120e0c471954915da4b3209ac509098a172447185e72a921ef42a48aed0a6219bc33a865d2b35047e00e8f0c806300740189182807b047c09a808a80630844018801d007a086c7d581358086031427481350849086e0458faa807b007401882111d7a351c6a28ef91da622f40b6932d003a3cc429580db007a3c7c7738f4d08b2180cad695b311a223340c68865103e225438580f70a820b441138229061508460188685003a4cb410d82111f763af47cb8fcf1f0613a402182050a56105c8ae8fe30682114c14b931509b2234446687831096207c642861d0479084600e8210843704c46bc8ebc84233c3408fc0c3077900c600e94f31d7a0074a798d451a8e4cb402d828d023e011479880310a56057410881832b1a045c040814f08ee158c6084211803a53cc6a38d45008a0a3402d8ea52b1a02043b0811d0169083e01c937a83fb34b4a0a8ffa83db0074841822d201d074e02a801d2702300482f41c3a106574480741af803a40846ba9184835b0a6487841a98bee13da013c7c10ede009c2ef81a9082a4c0c2b541a988364c820c4cde50d99053e8ae86372afe429209ac50d011e016ca278a190086354c1748135030a4d8c0d6846f0066148407141279f061c6c7b640d381864a3202ec4e91a8500c67738e2d21750076069805d024e017400e803107fe18ba07ed26903fa198205ad3ab016a1c2a02ec48f006301740698285076a0074018805d019603f2018c0310d66017425080d3056e0a14022863d072e091a02ec59d0063017401880d3024f0a141da405d80620074065836f00ba03f638a917080bb034c55b80d31576017206ad2ef29f5017602e80d5003a03f40b391f681fb0e2400e40d581a62aec069801d01aa0e24542405d81a62aec02e80d3056e032c142801d024e03f48fb94571006203c92882d104da2b52093c01d1fae3fac25b900280bb034c024c2b7050a011431e8ad525622d1c0398aa126320f42018c03104c2466c093803104c2053c02487ff238d012671480ab06de034c022801d009213bc32186531f9226145328525099220d48e5805d01ae06220a7c03104c229e2093c03104c2049c7e0805b0662034a093c127006209841cf9244824f00c43ff803104c2034c00e8049094200dc09380971012210c1468643168e0dbc02281af04f6062406b806500b655ec4e7836505d61e6408983eb031a05bc0ef412786de05640b3827b1fd23a5408f40e582c2057c8ef403181ca45c4072803101a60a341b7804909ca18f409380ab0c2246c470d86850ca61a9c3cd87a115e21c64ac6806305be035a031c0831b22018a093c0d3024e46c470d934d1f6d049e0698303051a18f43298b4704d2134a072c031003a049c0a78e6d01ca32ec0698e29003a03f41b784a102b209ec0a681a9051a011409089972906017c23583470751039600e8e6d096e03920a7c613024f00c41b7801d01a6139431e8255024e39b414a885926361b9c8aa4127896e007406984ef0942049c8ab91550c7a139498d8295126218140e14127896e007412a80d309de1284093814f12621b9c7fc81d325ee09ea0e9c08f04c634e2093c4b7003a0c4c3d0879b04aa034c02484a10ca61afc373812703870b7c13d4127a2ce07342298598806300c48a480310c21045e146958d0ca618f45a3804505820dc41798aa11c0a506c1a4879d01021c64031c55d0ac6148a018c0630062007425b81171cda039617e92511022219c1c0861d01c9045e03181bf06a9018e00e803b096e034c1468045010e120431e806300aa03f47368143052a3814123821101ca045c407889d0fe649449f385c105a20634093864f28364c9c09d95812075045e00e80fd096e224445694a71a2a165c8a740e5803a39b425b80d3051a0bf49288813114256fa031c4b7003a018c12d84a101ca045c13d414f853a459208bc0d325ee03b63738ff881cb007444d80a58dce48f2031c0d30c7a0a341b784a1168e018c052827b023e3e8a052c01d1136453a031c0d3051a18f45a3836f0942029413d811f00c5029605280d30c7a12dc00e84ef039a226c37380ed1262527ca4788030a4a227407240ed853a457a052c0d3051a18f45a384b7008a007427782c106e20bcc702941b1542106498c879d050637340a6959511760bdc29285f10a46265c2ae94d68063007425b9003238d007606981171c7203b40698117003a2aec147401d806202ac00e8117014a) (ReplayFast.packedGroup 6 0x12067c0d90aaa044c7bf909480ef009403b8803003a327c8ae9111293e0074395911680ef13942c18425003a01dc6b8809480ef024440793e724a20634168939904421b2c3a88094804b00740129020804f00747d54025803a3c34013801f0c36009403b801d193e026c401880f019e054e0658faa819f0074600909480ef007400f8a331e1a327c04d88031f56227440786850a12522c09c84fb00aa4f9c928818d05a21b349f9864f0cba195c3e084ab0a7e182c9318076804b007c06580248163527c04e8039222d009e34284e5004e0e942be801d22ba007c17c868f0d6602c454a818102da1bac4d288fb052221444cd834104e102c6013801d1e1a1a1427283a5011e00748ae8153193e026c4018fab09f602c2013c01f02720cb4012c01d1f560074786801d193e033a00fc02529e6007a012c025004d0696046868509d214241c1948b08fa14c40d28c850bae1764981875f0ad9007e00f811e835311f4298931a834b1a1423e853104361a9a0b6c4e506a61d043d085be804b007c012816d003a3eac6fd85ae833b010c765808d00b610141c5416d803a3af46a28304804b0074012914c829f027c58f4025804a139420b801d230a009400f801d1e1a3b2c021820522ba00740a793e7102a210c84a823f2315053e00e8197212903fe27286850c1a05c40b5933f29cd009600f80ff004904d61628d8a81ff139400e8685074a02347864025803e0074342802501fe0a546c5915d052e420c896900f22660524093c5fd09ed03fe342801f004a007409380ab219e417c7a3818f0086227c07f412781561a1400f8025003a03e407f8d8b058a3c3207fd15d038a053c23b8b1f188e035c04f8235175903e60cb8202804b007430681211d961b047a38d451da605ac2bd819d01b603e48ae401f803e009416f8026819f46149519020818b00dcae140bf852a0a74062406389ca1a9c11c85b6803f009c3ff801d22d6007406781ad004e009430681210d8213940498685293e202c4418dfb02d6007c8ae82c7263650bc30e862d0c724cfc3c1879b05124bb438c81430ae219a403181fb231611541f980eb173d007e2728685293605aca7340178c121a14272882b22ba0e9400b801f127e462c22a8a0f040229140404025804a009c00e87ff22d5009601380ff003a00ec0498025017e040c31e934d008a0a3408b80d700fe563415694b882070094272809321060c147cb805526f6403c20b8855225903fe07f80cf2a2a200c930821d004e024c00e86850206425404980d72a2a20244218803101e202c4418299003a049c09a915d2bce114c28a847722ba3f941a083f316921f7c1568b68826b13943d381f304721a9a093c5c3003a074c7b6952d1fc9040e2728305084a36e42c193c91b2503fe00e9185019e0a6410e802709ca024c3428509074a11e41cc801f002e035c03e893f058e1e9c2be8607276a04742ab85e703921792067c027003a033c3ff91a8819f00740f78027019e429407f82df220103fe00e802703de033c852803b1c42139404984a10d0a08741828fbb09f60154306812102d64574395816510064de493080b1031a46fc9aa90330122160c0b89465034a50649cc8209041614742a882210f25033e71084e50d0a040c1d291bf019e440431e934d26363eec14a8514819f1a142728103074a46fc049821d060a3eec02a9313052a0a8c062cd8b22b902fe3a8837d06ee1d346eb82af017d00964e98024816b42ec9c091ea80cb016c146804500ca55ea013c01d004e460a02bcaed2af5009e00e80b5004e00c600e914c804f007402b803128ae200c40792511bf60b44403881f007613ec02a816726f206349b7861d0a56024c04380c5019e06bc09086850a124ae430593f3026a084435580270d4d033e407925100aa13ec055801d0902035c0c1830115fa0a340e1821f01b64082062c01d00ae00c4a2b88031bf620249408807103e00ec27d805502ce4de40c6880d0a564dbc02c80870d1e1acc24080cf018a187c311821f01ba049c6fe91850aea03fc18640c5824e12046fe91850aea03141864127a572037a067c0570062515c40188092502201c40f803b09f601540b39379031a4dbc30e852b0126021c00e8481024e087c06c80cf082e16242c581410316101c20186a8824f00c404980570156035c00e94571006203c9288dfb05a22024940803b09f601540b39379031a033c342850925721b349f9865d0f824eccad290f080af007402b914c81f7059c25d934b0f0615cc85a85a2818b14641cd85a280af0074996805722d502d6996916a80af00c4a2b88092502201c40f8803006e059c0498685003a01649b7861d016a43c414c80c5024e015c286936302da281419995371b25015e2959261006e059c04384811ade3db42bb80db0ff656b46ed821f01ee03c407d843100ae0cfc1b0416d8a1a522c0b64127818a14aca2b88092502201c40f880324c200dc00e8127035236e438d8d92824f14ac09341a9803a515c4049281019e4dbc30e852b28ae20249408807103e200c930803702ce06a438d902083531a14286948b0a56099c7fd85772b5a168c2f88783026a1a9a07fc6830b450316295801d018a04c46b68d7101be3f8c2ba94770bea3f9206fc4170c1606ac09a40c5a8ae2024940801d018a35b46dc81e1262a)) (q (ReplayFast.packedGroup 6 0x4040029179005e046c002917b023f545440492812629046e00280cb236a3c748db86010161040e9eb80e7800a4cb48b440b5802e04c49eb827a802f4f5c00b4095907e20f4418880f28f501e6a0a95591005005e06780051f520014877801706de025405a84e9011a1a142848411073211f4a4583830b0a06a429882c5190a06942ec875f030a19d403c94ba816b047c002801704f602549e08043016a227c23b917b2782010c44f86370236456c0ad810302ea160c0b68bfb0dce4f7205ac11f012a010c274801704f6001407382c501f65534a17860f02de071420980b5189e0c1c62d40e7823e00149968017012a4f048b4917b22b6039c13d813f02c645e209fc5fb032e010427a8a69107e20f44218847101e22cca4a960922f252bc180800b1ace1234117411f800a047c04a413382da0d040ad8bfa823f4f048a54103832e29a441e891b203d02d60c7819720a90266a6e9494812b001487780051f52025400291810dce452a04ac005002e09ec34280950de6040404c816122f1026634286f304f600148bc82bb265a180401c809710124a040129168812b001400b827b012a3c2c0ac932d04f60a4405a8f0b09ca1a1404c839908224b341c2950f03024f744d2409989ea00e404c8803101e54244048843114a0a4408d8103230238d471891d522c2065c9898d6b022a52540f1805308561f6c43a85d50af2174a08dc6050bf64862081c03901322024421918108ae4d1c0f3818d031e065c08990550aaa160c1a081410756220204ac005002e09ec080809502c2057c8ed4095800a45e400280b50072026440492811086200c930880f1016220c14895ef09ea09ec1b7860108c2040c04a811b05a20b9418882e1062a52549d9818b17aa07545cd411b8a120a44af7836f0d0a1b34367865d0f8224849d98555023640fc2c4818b027d046e13d82152301025613d803901322024421860109ea040ca118803101e542440288af25022294148932d0c1e047c04a81330236062c5ee411b812a016413d860105f20c4418d811b191a339468384571cee1c7a099c48d2c0635cc90c411b8c3a046a08fd1670322458208dc5430129040e042818b07ba044c5868b0303ce15949ee87ed03162c42080c0051e15025679791e323ce00e404a40ff8c02063cad940258a5600949b740fb80860812073d15b052e452a06dc15d1acd02d687780b51e15005e0028017278250848a580d922ed005e9eb8016817f150446783d4816315d451740958f16073a00bc0050d0a3abc05880951fb63974730816b000a3cf434291b3017e398472e8017240e03fc9519050802f00148d982c7002d025605880051d5e4cb4342836f01f645a401d81210c1a1b0407f816b0202527c403881f012a040c06d80e68207048430686c10822182408d92cc81b7036c373921881b71b9c951905a812b040487f8fb9228e455c818834102ca036c95180f7236e149404a4101920e43fc14e910e81f73c743738f42816302c4067c00522ed02c600290ef000a4cb47578f0b019e02c48da80df8dce484a058c0df0532455c05885ff2062515440492812b59037e07d86e701be416ca4f88092502257c28895ac81bf39e41b780df2876486207dd49f10124a048ab85ff016256b481840b19c3e0dbc06f852b0161039e3738fe081b31b9c8c040cfa34e1b9c8f340b58546456a058c835236d02562728186805f13942c18424803f14ac1a082d501ed001600293c1003d0016002802f0272045a017c005003e009e15b863d29ca2b541438aa12b72258c4cb4025a66e1692002c11f012a007400f8685000a1bcc15d92ff004e009405a8803101e04e4058802e816b02d488b908328d644aa05ac039212a50548c140b18d0a1424a4582bb0de614ea017c01f0d0a1bcc15d92ff052202c400e90bb23d200bc8f540b1803e1a14379801d230602c4408880528d64252058c01f05764944168832108c64dbc30e93270d5250b49f94027804e025600f801d02a5009e012801f0d0a001437982bb027213ec02a802703da00e40fe8803101e22749f3925105a202540c6833d0a121b349f9864f0cba1f04255853f05224ecc1908469290652041bf4095a7ce03e400e81d3219d009e00e90cd2256083c82e4025803e35f4002c11f003a00140a9801e800b0014012801d0d0a015401380b109c2105c64f84bb0c7613848ae8df30122026c0c5849b1006202400c880f2502110c04a84cd01f502c6002801d22ba00940138df3193e02c4401880f27ce49440c682d1016a14242c493f31242554a05ac01d1be602c4401880f00aa02d404a91850076015427d801d01ce425204ad0cd27024882013ceaf003d001600e84e5004a160c21280051d7a01543428091074a3d1c8ae80271dce4e040cb881510863d340ad80778bfa4382013c01d1a8e0252002c025000a13942c18425004d001600e95e7004a1a1427280050c7612ec2c1849b092e00642d98442800b015403b802501221a142728583070613b41d2801d22ba0014151912d222e420c01d8132800b015403b84e5004a1a1404883a5003a457404d880b1006201c4258883101e227440f93e724a202d401d8059003e0a440c682d101221a142728583070613b417c801d0206033c1a081410756088444083f10d961e0c32786a7095618743a581010e3e) (q (ReplayFast.packedGroup 6 0x8c405d94c7065219a40674077818e42c400a82bd04de040408183a12a4a4ec423a406f800a3c52020d3c1000a17e436d909d09ca01d46aa8ec3003a065c7a0829115763c04020806f070a3cb422b815b0682078c41f883d10862074423880f123622cc9c08edb2aaa002c004875d01ee005c246840d0a620b8c267879b052a1ab2018c0290c1e00042fc80050db600c404780cb23923c9c85684e9006a451c23b86370f16342c4e081070e5e1eb41f28507003a46ea01ac4e9058a350a018c6db0bf2013401891c91e4e3f0c856819700ee00d48a3407781f656cc81d40318db601dc36d85f900624f047a98ec31e5a065c01ac163006a088a018c01d09e20aec9e08f531d863d04044815d262a00c446484c12ab101de9e08eee809b3ce49e091b08003000436d8130805713943d38ca502ee0c3c20640018db6054c01586db000217e40148075000a04ac84e807915760a440268fcb1f3e115c0af82a30e56202c401880911064984421834107d24f2403b81e707563dd40c681130b0615540a0404d89e217e4002819727d6013405880912bde12dc01d84e5000a4774889875d02b2005ca2993791ad6187431c85311016002c6bd93590f36212c07586ad052a08ca026d043202e013496d872a816301340af925e80f304ac25b847f0db613940148075000a1e9c15d86f3194a08c426d8677052257bc206830f028605dca29880311be01bc82c40178cde19d432c875f08121c643cd801680df1e9c15d86f3194a08c434485310a96235a000c6db00520004002816b000a42748c8803b09e217e4a0a88031012229442192810321000601485f9000a000403780e528a6200c40488a510864a0403c80b11fd601348ef40b189e217e40c84079a1b2054485c406f81ca430c7eb91d923ee013401ac8cb14910006002800100de0aec14884f1006a0564a2988031012203c4218079032e02cc0f182d1273501e60588fea806b50ec86c4001a1863f5c8d891f7003a0aec0b091e5052201e40008035277a044c22f407982c2073c03c8783046100a607c86dd00510326064860d254e048414981b102f60832014c1370052032c8a641378db603e607c86e7026d05ee05c847282d7032c8d84153800a455209bc029026300140659154805304c436e8eaf00524532098c02901f300148c44029800a3abc07c86db00523b2c2fc80291d5e001437391b123923f0c6bc8b23207500a6014812d800a1b6c8cb406582fa1e9c272860d1c1e05aa014c0051d5e0dbc01480650db643e409686e70bf246c47938131120e451ca4f88030c1a49849aa81650682084c81d4131803a46ec715836f02fa183425840659d5e001403280f98db61b9c8e640659d5e019436d800501f104b63738fc281f33c542fc86e700df02c48e44065800a3abc36d86e7236100c62ba85948057001436d9172805300c4014808d09d24a4c9b894f5058627540bd81f5151a00ac1eb863d264e0f943d6872f0ae100ae45b86490ee24c0a014c029008a0a348c5801d01f24602014ce33006204b43d3879b00ca00144e08029026201bc09b83fb040e07ec0f8802b148a4fbc7688375008a054c58a9268826f18340834131825a5634014c0310f4e0ab4146874d008a019401880050c7a04c412486a10052086409b9342825b04b4022806500620014397863d051a04c416094010d4a0ab43d682490ee600a41c1813781f2143a098c28d026104b6146958c80cb001413b4031806204b40244031800a18f4958801700ca046c018914a825b18f400b8064809301248c0411b8dce1b748c44065808a0a34982958c809300748c5401789823772002c0170092061c28686850236001409b948b00b604b40324187809214349f982eb0d0a005c08d8005026e522c032410182022e343e98b8883031c5c0c041859a7220e2072c0e51b050606384886882df0bfc38f41178e8e0b72024c0170c7a0a3433a8017000a046c09b8117051a011431e804900360ab41244049802e53cc02480d7000a046c00b8137022e18f4146812105a50126002811b026e012400b41538c1a04849768570827f25e422086ca826f0dbc72e4131808a2bec55092bf01ad047e3e0844c8237046cab485050d0a196c1b1411b8d0a005c31e92b10a0a196ca7e818904fa4dca07cc061257d02d605a811b023e31ac86740d981f257fc7c1406b8a0a018406c806b2af502d605a953321a5047e2fe85f52199046e302878f0bf24352081cb650fb62e32080c7eb0fb22e62073c3c722b9037e0dc879881b31d4c37b40bd817a23bc1c78cf5079633ea067cd0f026e0e1c3ef8d10817b113c67788ee816b05bc1454069884610841ca92ce809b065c0af8076807b221c034938504fe1d845554017a7ae033c9eb8005002e43ba017c04d034d005e00b802f033a00f2017d3d7005e005c00280b501ce040405e847901b2037c0738101000a005c01780b5017a11e406c951510124a0413d86010dce56b482d40d9819609ec81891b50aee180451740bd802e02d413d810101ce00bc1b78005017a5454401926101b20c1490693c920a5036600286012a2a2024940811f2b5a415205ec017016a09ec073836f060a046a05ac0170a1a281406480bd1c020dbc342948b24c606c4041402f802e001401793d901b2032c8a5402fa7ae005c01780b50206) (ReplayFast.packedGroup 6 0x17242f3810b03d5046e07580d100860be40f780cb00920a4412b811b003a39047e68eaf25ba09ec03f8d91009e00448228589037a22340a0411b81d60344021825700ea012408d40eba7b2055203ac07501931b94075407582fa142407c80750afa032c064804301a2540c097857d0522181c96e82e51b6a238a0efc04f1c9906969ec806482fb4f640d2404983be01220a3d3d9227501260a3817d0091077e9eb8048828f01249eb816a827f52540f1800b028d01263ff932d009103e67578008809303e4024816c81f31b5c02480f881cb11a4af84049a65a0394024919b01ca012465340e580c242fc00440498d1e48b407286d7009239a489b404981ca4f6436b923521b2080c7f581970bf63a5c09f8f531c1a01240309429054e200c404880f108654249c094950522002c4e78113040a079430e814782de4972072c20327b21b5c73480e5213a018414889cf022618040b08da32a3a202442181df232e065c7d940e5827e0394777413f81a2468c96894d281cb180403080e5052203444e78f59028e044c0cb815d03be20fc41e8a3b027d08160308e6484071a3c065818884030be434786e301cd07ee373921e81db001407641f5881a32920f8c4f309e247320f6c01d035506a627285030afa06a46a7854c83a7463c0029190839714ac09b41c9ab5e3dca0e1c6db248106ce0008f608363139c04683a508fa181c34592ed260106be23e89e10a6e137c9d192470c6906ae0b5917c8353181c4f081a2834f007479f41a5803a1b5c8bf41018ea604020cecff50db63fda0c8d327095a4d5a0c4c39f01cd040e3708102830f203c0c3413fa79e04fa0c3c197027e1adca4a417f803a1b6c8c0417d803a00148be417b89e217cc2e841718056459a0b6c01d22fd05ae00e95dc82ab00743708f42807b55a401e413f8aea3a4201ec505095a196c2828887007a0084172813f24e21b2c26b94d882a74f1c0a041518002480a0a4d5b705664ac431e82872b9102e602d859b017201ea09bc62127d204dc44c84bd286104dea2e93e8826b15dc0aa947528a901262788048826300747d4411b803a4782062d3d722f100a630e8d7a8013002499680c48013046c062800927b200a208dc11b018a00140048131003a1b6c8dd413182364532090c2d722fd046e0628009000a046a062c0c5024204c400e91b900124f5c1cf4131818a1b840044121818a1b9c00440c5a29a461c3718009a316031400440eb803a4f648a540c9803a4f6478540c5803a4f648c0400981d60022032c01d1e81012627a95fa8013039c996812101ce0014024806122ae265c09880091e9a1b7c7b040098242183436080e722ae0014004836f00ca216406486df22ce3fe4921914525460d040b290790b0605c40b68bfd0a222ffa004c03701ce13943069157000a48c49158e872266019414c91670192059406283411fca200c40392a3101e207c8329279283200245984131a2ae039c78b8005231604c436f920282631b7c91e943b248504b68e6943b2391041e9fe809a820713fc2fb85751b12040c46486791d21040e0cb85751b12058c46488d3101e229474888452702542405985d30cfa078c0299441086e3f72073c0e722ad019e033888707bd0396975806101c904063a884b281cf039c8ce409589fe15ec0a480951bed03ae8c5942101d503ee00e920e81f300748be40f7a7ae326a075c01d2301039607292d10aae299426084ae81cf1b948c540b981721ee2072d5570982011c3b3849c81b315d40b085f729bd031e20e80e6814f018487140798b4e3dfa03bc043067101be00e917a80d3449c1a091dc80574cb4000401989ca1e9c15d86f31b4a1732000c00100324612012c16128d64a0c0124019825a00060008019000a03dc8c44019814e01dc2fe80010052001403c801922ba115c03491890f6e032c2728005057a09bc8ae802b0b0605d45b5899302da1ecc3189525182e32f41f08cf680574574002815b01b20714037802a80d3032c0008077014e01e4014806880df13941378c53176e16c43568c670efa0f4c62b40698032457478680b11f5500ae06c81c5005654ec62d402b81b2071462e401982721e9c15d86f3194a1a24015806f1b82388c197817f06fa0ddc03480c70032072c3d983be8057032c2fe80e50f6e039427e8ca50c3a00ac7d5815901d500ae37984db05761e9c11881391a8e00ac7638ed281d74fac6bd852503e64082072c6f30d0e1a2409c80051d0a3d2c97681f3273e418a053c0770bfa000401480050c1e03948ae8457014e11dc075878b1a16270468687b7231103ae91286dd2379039600080770052029c00280e50c1e03ac07bc6dd229903ae2fe8005244a470c2ba845901d628bc7a540eb8aea001474284e9058a057498a80bf1192187493086a90d564f243d1906302e609441fd8c1281cb46a436e91ee814f4f0405340cf94764c52053c07900ee000400280a7019617f48c18fab1e1a15d40b084ff032e568ca2940a78bfa1edc3e692251e9615d401d94e280f300048b5407780524254000c6e70001013625a8e728083186421d8aa6806322fc2a340018062000401480050db60134020915480df023427281350f4e05fc16284cf061e103435440418db613942fc8005008201bc15e80c704de093c85880a7002a05d403b85b10d52)))) (q (q (ReplayFast.packedGroup 6 0x65c0ac8098802700f4033804900be009427a8012804b00440028007014e00f4024802500ce0064003801d09ea004400291bb242e065c09080b3019e2042024c011000e1a3c0e9803d000e0064012805f0092004400081cd000a01a4021889f009e11dc31b9167228a490c0cb809520f2160c0ba813280d300440038025009200040028f6080bf01240088025000200648ab4025800e0074008800527b245fa00cc007007a0044002868f00920be402f801900ce009400086e911f6230492184f528d6200c4079509114a00740cb8d7302f6149c2a34063800a487a012c03d0032017c0338007003a004400293d9243e51ac40288af10124a040b08601003a0044002802526de0aecb0191dc8033012400880190002017c17c8005000e383401e868f009e1ba447d8eab2486065c4c7815910aa35ac08a88031012549c4078843292a10ac0f1401980be019c003803d003a00441b7800527b2449c9088e730c0e15f400c91dd02be0a8c395880b1106068c90f806308ae1e0c03483f280cf001c030c01d0022001402491e527b2054202fc0112782001c0028049036600449e08007000a0692003c6df0db6455c36d803d00ce001c23f805f0152466202fc05f2821001e0338075009200f4003803900c25054401818722dd0186024805f22d9001e033807500be00f40249119223602a40c380071006505202fc6db0dbe455c03c80670db600f400e84f5015600441b7805f08fe016401d812b0a2202240bf8061020246649f58e13205601ec048875d02e207d415d84cf1b15022636d90fa80f7065c044815f0e564de4401880900a2014c40788a5108602cc9a382db0d6e1af422888c680f31b6c36f915700eb004436d93c11e2d019e9ec817e80bf1b6c0249174809f00440028d38807b03e400880050611004e29580da802307b400880f70022454c027898900223ec402f801300ce004403a8c49007901d62fd819710aa077c6b5403d8026013c4c487150355004e033805f009e262400880131d8203449fb82b503360d347f48fdf0c0212dc1f181730391004e0088067008a017c00e807900ea013c07f803d01a24fdc0098e4902e6415a03cc0670022066c78940759ea2034403a40678022007403391b900c2221c0c4406783da013c4c4801100f6019c02f898f10124a044218803101e05640f693d900f20f04027801109ea54249eb80a1014617ec0cb9381262a35aca4a81e300a648e47478e93022a0b6c36d847a814307b49eb829109ea263c401880f2a122024421815927b201e40278011014617ec9f58197292a078c6538e0d1d42491483a816f0fce1f6c0bb8bcb13822f3203cc04f1312007400880791fbe01ee9eb819c80f300448b1807b009e4f649eb84f502be514c401880f2a122024421880b109600ec00880a105460d0405185fb0162065c42a8ea31d4e01e2051c011038648fa050c04f0022051c058914280f3525403c934680f70044027916302be514c40288af10124a0400e807b01f64dbcb01921c80f700440279163003a01ec90a80b1243901ee008801d224a458c1a082a30126181c90e82cf0c0a115c65a8111194101e60b794ac80cf0044033915280eb095c907403d809e11fc008836f034e3b649ec803d1eae02a47ae406780ce0344021801d04ae06aa033c011034e018444385ec80bf004402f909a801f0d0401d80f301de123400782ec80bf3abc00880092155013e02480f48023017c9eb804f13120044ae2405f803a013c4c480110b1d013e3728049009e017c065806680bf0124008819e809f004400e804902ae3f32008c0110156024c0b5804f00be0024037c0d71c91017e008816b009e02ac9ec805f27ae01840498eaf270e044c03781970bf635aa037c01d2bee1b6c8cc404fa45a05ac00884f5009e4f5c037936d0dae0a9ca1486211c1a200c404880f1086542437093d900ea490c75581972626056409f40759d5e0612037c16b00bf4f5c898404f82d601249eb844480230044916404b80124232008c3ed002203440218257019604c2008c01107da0344021825705f207bc14886d700963abc13d85fb003a021408e812300fe044c027805f2716050c25480a10982131c27382b9299e47747068e7102064842025c0d10086095c037402381ca0ca2009c0d1056a0f8a008c0c900ea0be406581ef01d6023402180d100220a1437a82b50982131402595a51d4a0f8c08e81230042008c02f84c3048604bc009831f021a07ac5a0404b81a21bd426082b527ee0a14021808d1c7a03340258fff00f607e44f1404b850a008c55082430c820352008c11b01d6034402182f903de032c03a80490522095c757827b00fe345c6c892dd009e01e4051810b0c42012c25b811902aa00447b5815d0aee02fa008c04f0022407a0aac4c322b504663c682a502c6072a025ceaf01a2010c12b80a304f6032c93f88f3112e225494088b12aa256b402584c31f49042e06880cb04a612dc7ca8011201a130c2c481bd028211041db83bb064d01e60688043052201fc02780850226095c757827b021601e425b917880f30344021825724fe224440780790232130c00e91da8233032c7d684f5003a50248294079a4fe225c41088991096188415280788097032c025410b803a448a03dc4c510020be40f7807b023207e40fb81e9063e) (ReplayFast.packedGroup 6 0x1ef434586c30a921c643af8672803b015427d880f113a4f9c928818d05a2092a00bd3d7002e004400e810d00124f5c033802300f601e4295815d00320a6c09b878700d1008e042802300ee01ec0388151053e056c00480790f1a00aa038c07b064a01c402a84fb00f257440644071857e14240558d2302e6131c30a828d0ca603840c693e7102a210c03c815d044e01a2015c7af08ee18dc500402380ee015403c806f0a564f8200ec10d00220074021802302a200ac03880858012019a038c15109ce010c046800900e214242be860708fa278416481750b8e11dc0c783f9017a18dc71d85b3196632c2038c043001211dc31b83c302a2056c00480ab018e0714623814f1759008e00480710046019a038c4e7011a14242be860703124df423e89e10d16027a011c07700f6015403781972702204440a886700d2210ca3391cf01d24fa400c401d802201dc14680090046540c75295a51b22019c2738dc10ca6023405580850a1215f40c4847d08ee0594097863702a2007403d8b6700d2190471d807114d9021605580c7038a11dc31b8b1e804700240338dc102a2194c14684e7011a056c01185090afa181c23e89e1010a027e09c92ec810b181c2be8dc109ce4ed42dc87ab013e56e2011cdc102a201ec037812700d1007630e94b90a5e11dcaa1848d16c5005e00e8023002e039407a81170a56055c068804302720a44757808525ba040408982e502ba0c8c15c815102060d041b684ca81cb0344021813905223abc93980851a2e4b741728327064610fc07294f71cce05440c381430a12076c26b85ac8287183c05a8b8a802f050c00b80f70c42150444b92810a563abc2688130804704e400880d1078a0ad426084c7050a3a941f1948b0045007608693d703220a4468b801c80bf19740e8401d852204e400e857d0c0e0044046804309ce0624197819908fa1a2c71d81fe803b3abc148819105f204e4055801d0022010c068832f2a064b740a883dd038a0b941938067087e031c3658b17163a2c9458d866306820d0caf18b26803b3abc310801700be007401e80250086034402a9381065e540c042881502a20294089884308ae551a0ccc5090cde19d432e87610ebe0cd417287c105ce1b3a0c8c19b002100ae14f823b0055063e3be838d0705062604684e70749061e3c4878d01dd05fe0da80088243207c9c140d78132012406b8f790241008e1598022814302840bf804e830b04ec0a083ad0afd02b632580ad208106069e891568297052c0b0812c818f063c063417f806e4dea0bec00101324fac075417b82224dec0544169831a0eac6ad40b9881e02e200fc169003d05d6b0381b080830c5402041658e1e060200fc03f003d04ae150810c801f0594095872b26d6003a063c1970145001e00380c682e3001c199416f800e06b20b6c00707b1043e003810e82d7001c6ca4157800e3a0a0aac0071cf90546003915c828f001c7a54143800e3d2209fc0071cbd04ce0038e5a8263001c773412d800e3b4a090c0071e99046e0038e888233001c7424117800e44ba088c0072411043600391868217001c9144103800e48ba080c00721a103fe00391c081f7001c8de40f7800e3d1207ac007244503be003922681db001c91040eb800e48aa06dc00723d1035e00391f081ab001c91840cf800e46fa066c0071bfd03260039020817f001c7b640a9800e4182053c00720c50296003900e8147001c82f40a1800e417204cc00720c9025600390508113001c819407b800e453203cc007230501de003917680eb001c8b5406f800e4612034c0072315019e003909480cb001c7d54063800e4622030c0071bf9017e0039120809f001c902404d800e46ca024c007241500f6003912c8057001c8804025800e44ca00ec0072105006600390f0802f001c77c4013800e3c7a008cf0d000f005c01e8025000e51ac4049281262a00ac0098011000a4f6400c86e72485001e0098011000a001c0528019802e009401d801100b211fc01e801d0032032c04380070026001434791c923760584a35860129864f644018809101a14fc0f891cd114a4a042ba81cf0252173c31388ab0e4e06643e68527022e09d2012c01300c1005e0098011000a012400c400780220dbc00380250a0e004c002801d009a239c32c808f2986152c20485390f4210343af87432686005c0c88dbf2b6900960098011000a009400e81fa809300ac03b8f1480570044002801302d9001e0128013000e03b4008402580220dbc0028019011e032c131802b22ad004e36f8013003300642e180110056001c7da4019800e3ebc9ec80070261004e0658644800f004400280ab000e00640128093003a004c00480d71c9207ec8dd4025800e004431e828d004a012417c80090032001c0558011000a01bc03240498032001c00880050c7a0a340098f27004b4dc41618aa1048a265c52994e480331b7c32280070027004414282b70c7a4c9ca988219002218f45508073008a001454040078022001401e801d000e006400980250b22019c02486e7009e065c6f486e7003a018c008404f807a00740038019002600942c88067009251ac40488431006203c0b0860101310126008800523764f640964025807a07340098007003a00441b7800500be1b9c91e9145243e54540d488031012490c0c2880f1086)) (q (ReplayFast.packedGroup 6 0x112c3a78051007a205c576803d00821d3c0658009102e011c24c84c104f202dca698725059613144b8844b00a21ffc02d89cf2766048c9678007038e012c029856708961f24035806c80a700f406580090c1d012e01e80cb0dda0b2c22580090cc650b44c581d1083e00b40a8818b0f9e0d5a003c44b007a032c00481bb0bb6178498381830ace262c0034041807a011c02d805329a6126439284c1098a0304020804b04b209944e780550bce15743394055807a014c02384990082016c26080c129a61c940258259139e09942b28672809700f406584c100b6030437682cb098a561c17784490b9217bc2ac855b00d2015497e8cbd1746314c0ea804a80ab1bb41658cb8808300f402d804701961ffc02984990982030405d94d30e4a1bb4165800900ae0dcc02087c900a9015e01e805b008e032c3ff80530932130406094d30e4a1bb4165958705de112402ac03d01960024073860f016a334c3ed8cb480a700f402d804700a616d4174879900a2205caf7805680a700f402d85b505d214343cc8051102e011c24c84c70526522c1bf40518ffe00f4065800900b625c408e89cf0cd2556c08e854f0ad9013e02795d90261013e0a68145025901362738d52807b002c0324039819601ea001c1fd000600e4052939d007901269e480c8806305742e5400d852a0be40df80f501b60a8406980f68017003403180690daa002c086800d00c64f0403d802b8dba01a2013c6d50131008626580688017002c008401d853a01ea00dc12b00f5005e6bd89df01e5002e00d800b003a03e40338159004201d400b80768043006c005898f10064f6440783a300dd002e006806300160082011c69f0ac207ca010c0f900cd002e011800b00424f640a8806f016201a2010c00b27b2008c012801d02fa263c4048843004a0564006802100f601bc03c82bb032e1a7c3d3817703e617c4034845d0abe0e1c0f140218016008c250852b0041003e9ec80a28017263c401880f004a02ac005800f004e01340b69250804f00640a48030801f002c012807b004e0062005c07b004614044c78803101e54244058883004a01640ac80ab005605441518341006204940078115001606540ea83e907e61da41d8887900ee018492882d90fe9002e0558023131e00940158151001e04541a082a30a02200c40795091016212c02c803727ce02bc059813f0016014c16d89fd261a08aa015c02b006300dc03b937b019100ae15d898f1012210c401880f02b201dc02a925127ce2154168818d00de0a442c480690642061422785550226079c2f886030d3e01e2012d4cb0219008e00e8074804335cc03b93d900dd0076996810d2996006e0068062802f0c6448f40158c7a50ca006c01502fe0014086820100f6019c002810d001a007400b801b27b2008404a80490aee058430187872ace4c44464800324c257ca010c01d002e006c11680c88037008c00a4017801a00840a8801d002e05842c88093000a4f6400d81110552547440588091106210c024894702d2088a00dc015001a00840a8801d002e05840498005004a040c3c5801a804b05842c8809305521e34a8e8107101620240c688832502356c1d583ef03b202b2010c01d002e00349ec80770272015427d8161006e263c9bc8803031a203c92882d10041005e00e8015001a00940a8815f012600149ec87ff009e03d4154809b020e202c0c688831ab603bc1d58016804b003400a80790b12181c0bb8a3e80471ffc03c401d803a008c00880150b220d6a011c0150272003400884e3019a011c0488399093211f49dd401b8b22062c0a887af1626006c22b818d182a356c2c58439148a52fc2aa401d802a00743ff835b01ed007600a800d0272007407b8155284d007600685890122142400a84df0c0e06ba006c067004600740ac806f000a009400681a1022100360d0800c804b00540238d730a4a12642609255258d00366b985f70aea065c27f813f026600dca2b88550a5a14a49888803001a01443c288a50b1a04a433d80308047007400a87ff01da215402a80c4803b4f5c00e8011002a534c292806700f201bc9f0805500ed007600a93b70021006e26a93e6802f057c4a34015800a01d400b93d7002a043400e800900ce0074011898f1006203c00e93e7031a494409c82d100aa215401d937b012600ac00d80890dc6035a00dc98f10124a040ac809300121ff400d828d00f214ac9e88c550049006e284858913ce020c6c8801b024604742c5814100be0dfc1d9818a8057033c37180ea803b024c275803b003a03d408881670a5613ec02a82911d5e04040bd8d7326de4de4085861d031a0e6433786c5005500767578067131e20249408159003a013c29593d1009100764c78803101e4f9c0c6925105a2015442a8809250205647578093003a00ac05080d70a564f42015c1390a120a442c480210316356c09d89210b5a1552010c589067a0a440c28021005a15544a893b30766118c08f401d82b203b429593d101d5005600b93d7003a04340048067012600243fe898f1006203c00a8023959a013200ac05524a24f9c42a82d10272063403785090afa181cad5954911c62bb496e8083003600544a893b2803b005c9eb801d1d5e019a00ec077131e200c148813900aa2154037880f27ce0634af785090afa181c2f5801d0bce) (q (ReplayFast.packedGroup 6 0x16c06580070006000428581bb0b12146c004800b14fa154c2c4855502a5002e2c481bb0a16016c6e78552801315842ab92c28003004400480070a4a00f4065800113121bb403a87ff00f2057401b800b013a033c40492810c4d0006002800d007200ac00080d4801b0044004803d01961ffc03c807b0017001c292816f0085000e0e6800300f2013c00580110ffe01d4a29880324c20124037400b800601e401e87ff00ea26242728007011e142c303801f0afa089434389e1013d000e008814b0012001c292800b02e2000c006859e8007073446488d324c22034001400d8bee01ba005c14b000e1494005807528a6202494080c92436180c034400b807a142c0a58005011e001c40b8535006e025c4038809103e4a04005816b014e00bc01380a88017001c2928020801300f4008800b131201d43ff80790012057401e805b1c9a0062004c00b000a002408c81570daa046a004c011000a00f4005898900ea1ffc03c80070a4a032c00981510036003406c864314ca131403780450816016c06581bb0a360de41778a7d0012097c6cd824907fa04f2006c03d0016262403a929f007a06e400981510766262403a8007008a131424a8141027a00b41468d9a80170044022803d000a001c292808f00b6004c0a881cd156e0b0403a800d00f2058400b800f001600cc26084c5005a085c6bd861d002a06e421740158816016c065800905de06dc060400f839a004455b800d00f2058403a80070a4a514c40492810c4e00549ec800f016a04d200acab700ea0044002800d00f2058400385251af6187400981510582011401e808f00b6005407e803e802f001c37d87090a79003655b80750022001c292801302a200340a680171af61874216401780260544006814d000e14e42998ab700ea00f42058525005219fa006c03d00b6008c4cb4005807a00144c48075000e00340878011008e023c02d80c314261be47408a75106601f400b8109084d0036003803d000a262403a87ff0a4a032c0ac800d01fe03eca2b880925020602006c03d000a262403a80070ffe05642928037001a201c404881f2502007401880f5004202a2018c03d000a262403a87ff00f2001401e898900ea1ffc0038159001a201c40f88092502007401b85250dc60264010d3832826075c12e401d807a00144c480750ffe0564006880b10ca007401e80070a4a00144c480750ffe05640068809250201e4313806e803b00f402d80df000a262403a810f019614342c481bb0a36006c4f382d105d24ecc4e7826b00a60c2a006c03d0136515c0064019806e001c292803d0196006c04e8807103e4e0c064401786f61c1a009c013007a001c010803100320104008800500c600640e68ab700ea00e40af94531012210c403881f003a001c2928d810c3a200c01d8059010e11fc00284530082011401e805b01960f04146808100c2044c00b938301e203cc0f381dd2556085c06480dd068606343d98ba10d02530428d80c100de13b40bc401d808200f4065801c806326240184041807a001c71680318a6e01d2010c013003200840188045007a016c1e081cd0082056c0c5804d00ea262400280790016130405d804b2511013601e80cb07822adc4884031807a032c14a8079003a00c49468074804300f406580c30042007600e8010804300f40618011007a001c29280cb004203eca8e88092502132c8ab4021800e14940108079008703640374021807a030c0ad809b1016219422983c1039a062c00980190042011401e804317a9008601e80130032001c29283c1009a01d4a4f880900f24a04010404d8186032c55b82cc8087142c02d80cb0086020441280511499010e285826b073a0c2c02b8470803f023c2f14013827200f40e6801f0ffe01d44c483c1043a001c1ed80cb0026013402180c300ba02e41a0805508a601ea02ac0c31691004e0ad803d003e1ffc03a8989000e14e42998013019a4d62009c007002616cc1e0803d01961ffc03a898909ca087429282c70d5e18746bd8010802700f41e0821d01960b1c01e80cb0026015200fc01f00f1015e1688050803f00f400f80c3078207340c5803d0196004c0b1821d058e01561e0821d000e0f6c1a08bd0803f0f040e6801f007a032c10e803100ea50949464031807a0734245898909d2002a012c03d1d0252ec0c98074803f00f4065801302b608741e0818b058e2bfa009c3c1120e0a5c009400b807a002c03a80251a864f1414a806f131200d40a88e2d262a007c00c402580ea14ac01280112b0a01ba012c00b0062032c048850b0b120e0c03a815d004a514c00840258d6606ec9e68075004a1a1c285858913ce078440388950a8218740038d0906f2475c3378aed0892154a01fc28d068a265a018c0750062018a00fc8d1119a212c40f801e806300144c4803c801701d402a803d0a56002c2c8803113120014045803f028d002e00580a7000a262201fc03f0aee514c4829477100e075c0904033806614742f4405183820302005c00b017d001e003803d00a2018c02ac02b0071014e22c8068807300e401e401f94ea09ac00f4051800a262403a4041a87e00f2004c24d00e6442c12240079f92011c020800709321c9426084c7007a002401e80cb292d012e02d80cb088e02dc53e807e8013205c02386cf016e522c08240078082) (ReplayFast.packedGroup 1 0x3e4033801302a200f4003805b011e00040618035004a26240b980750a6a284c8d18dc914ea0a0430b811d01c6109a000c005007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34460 : (runProg 6 (evenMask 217) (s34460,get4 s34460 0) p34460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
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
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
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
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h38 h52 h56 h68 h74 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3347,Z7297,(R u1 Z3 1)⟩,⟨Z820,Z4306,(R Z7767 u128 128),Z820⟩,⟨Z1533,Z5127,Z1533,Z1533⟩,⟨Z2450,(R (R Z6425 u21 21) u85 85),Z2450,Z2450⟩⟩,⟨⟨(R (R u68 Z191 68) u100 100),Z3602,Z7402,(R (R u68 Z191 68) u100 100)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z4530,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5363 u100 100),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2714 37),(R Z6618 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3833,(R Z7504 u104 104),(R u27 Z531 27)⟩,⟨(R u56 Z1208 56),(R Z4754 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1974 37),(R Z5708 u100 100),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2933 121),Z6957,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4094,(R (R (R Z7604 u21 21) u85 85) u128 128),(R Z718 u74 74)⟩,⟨Z1394,(R Z4877 u8 8),Z1394,Z1394⟩,⟨(R u101 Z2310 101),Z6238,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3155,Z7072,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3417,(R (R (R Z7324 u21 21) u85 85) u104 104),(R u65 Z25 65)⟩,⟨Z894,Z4368,(R Z7803 u104 104),Z894⟩,⟨Z1550,Z5162,Z1550,Z1550⟩,⟨Z2560,(R Z6464 u104 104),Z2560,Z2560⟩⟩,⟨⟨Z294,Z3645,Z7424,Z294⟩,⟨Z1111,(R Z4578 u100 100),Z1111,Z1111⟩,⟨Z1765,Z5436,Z1765,Z1765⟩,⟨Z2788,Z6703,Z2788,Z2788⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3875,(R Z7531 u104 104),(R u108 (R u68 Z609 68) 108)⟩,⟨(R Z1249 u120 120),(R Z4776 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2109 121),Z5841,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2949 57),Z6976,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z747,Z4132,Z7633,Z747⟩,⟨(R u91 Z1427 91),(R Z4956 u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2353 u38 38),Z6286,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3201,(R Z7094 u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3471,Z7347,(R u1 Z45 1)⟩,⟨Z929,(R Z4432 u100 100),(R Z7847 u128 128),Z929⟩,⟨(R u91 Z1590 91),Z5193,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2582 116),Z6536,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z352,Z3719,Z7450,Z352⟩,⟨Z1139,Z4620,Z1139,Z1139⟩,⟨(R u101 Z1889 101),Z5474,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2824,Z6898,Z2824,Z2824⟩⟩,⟨⟨Z670,(R Z3992 u8 8),Z7564,Z670⟩,⟨(R u10 Z1324 10),(R Z4811 u8 8),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2181,Z6064,Z2181,Z2181⟩,⟨(R u121 Z2982 121),Z7007,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z770,Z4170,(R Z7664 u104 104),Z770⟩,⟨Z1500,Z5079,Z1500,Z1500⟩,⟨Z2381,(R Z6345 u128 128),Z2381,Z2381⟩,⟨Z3257,Z7115,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3540,(R Z7374 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z977 91),Z4486,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1631,Z5301,Z1631,Z1631⟩,⟨Z2646,(R Z6572 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z450 65),Z3776,(R Z7482 u128 128),(R u65 Z450 65)⟩,⟨Z1181,Z4688,Z1181,Z1181⟩,⟨(R u101 Z1937 101),Z5552,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 Z2873 56),Z6935,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z686,(R Z4040 u8 8),(R (R Z7583 u21 21) u85 85),Z686⟩,⟨(R u27 Z1377 27),(R (R Z4849 u8 8) u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2262 108),(R (R Z6117 u21 21) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7036 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z800,Z4242,Z7735,Z800⟩,⟨Z1517,Z5099,Z1517,Z1517⟩,⟨Z2427,(R Z6397 u128 128),Z2427,Z2427⟩,⟨Z3276,(R Z7144 u128 128),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R (R Z7307 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z825,Z4316,(R Z7773 u104 104),Z825⟩,⟨Z1537,Z5135,Z1537,Z1537⟩,⟨Z2465,(R (R Z6438 u21 21) u85 85),Z2465,Z2465⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3614,Z7409,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u68 Z1029 68),Z4542,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5388,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2734 101),(R (R Z6628 u104 104) u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3854,Z7510,(R u91 Z550 91)⟩,⟨(R u56 Z1219 56),(R (R Z4758 u8 8) u100 100),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z1998 101),Z5735,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2937 121),(R (R Z6961 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4102,(R (R (R Z7610 u21 21) u85 85) u104 104),(R Z722 u74 74)⟩,⟨(R u27 Z1398 27),(R Z4886 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),Z6246,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3173,Z7080,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3434,(R (R Z7330 u21 21) u85 85),(R u65 Z29 65)⟩,⟨Z901,Z4388,(R Z7809 u104 104),Z901⟩,⟨(R u27 Z1554 27),Z5171,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2564 u52 52),Z6484,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z298,Z3666,Z7429,Z298⟩,⟨Z1115,(R Z4588 u100 100),Z1115,Z1115⟩,⟨Z1788,Z5445,Z1788,Z1788⟩,⟨(R Z2801 u120 120),(R Z6708 u128 128),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z621,Z3881,(R Z7538 u128 128),Z621⟩,⟨(R Z1253 u120 120),(R Z4782 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u10 Z2124 10),Z6030,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 Z2953 57),Z6982,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z753,Z4144,(R Z7644 u104 104),Z753⟩,⟨Z1446,Z5058,Z1446,Z1446⟩,⟨Z2365,Z6293,Z2365,Z2365⟩,⟨(R Z3205 u128 128),(R (R Z7098 u21 21) u85 85),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,Z7357,(R u65 Z67 65)⟩,⟨Z933,Z4446,Z933,Z933⟩,⟨(R u91 Z1597 91),(R Z5212 u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2586,Z6550,Z2586,Z2586⟩⟩,⟨⟨(R u68 Z384 68),Z3742,Z7458,(R u68 Z384 68)⟩,⟨(R Z1143 u85 85),Z4646,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1893 101),Z5481,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2853 u120 120),(R (R Z6919 u21 21) u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z674,(R Z4004 u8 8),(R (R Z7568 u21 21) u85 85),Z674⟩,⟨Z1351,(R Z4827 u8 8),Z1351,Z1351⟩,⟨(R u108 Z2197 108),Z6078,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7013 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z774,Z4180,Z7676,Z774⟩,⟨Z1504,Z5085,Z1504,Z1504⟩,⟨Z2389,(R (R Z6350 u21 21) u85 85),Z2389,Z2389⟩,⟨(R Z3262 u128 128),Z7123,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3568,Z7385,(R u65 Z129 65)⟩,⟨Z985,Z4506,Z985,Z985⟩,⟨Z1643,Z5315,Z1643,Z1643⟩,⟨(R u116 Z2688 116),Z6582,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u10 Z472 10),Z3787,(R (R Z7489 u21 21) u85 85),(R u10 Z472 10)⟩,⟨Z1193,Z4704,Z1193,Z1193⟩,⟨(R u101 Z1941 101),Z5584,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 (R Z2881 u52 52) 56),Z6940,(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4048 u8 8),(R (R Z7588 u21 21) u85 85),(R u10 Z690 10)⟩,⟨(R u91 Z1381 91),(R Z4856 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6134,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u57 Z3112 57),Z7058,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z804,Z4252,(R Z7742 u104 104),Z804⟩,⟨Z1521,Z5106,Z1521,Z1521⟩,⟨Z2431,(R (R Z6404 u21 21) u85 85),Z2431,Z2431⟩,⟨Z3280,Z7160,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,Z7314,(R u1 Z16 1)⟩,⟨Z830,Z4328,Z7785,Z830⟩,⟨Z1541,Z5139,Z1541,Z1541⟩,⟨(R u57 Z2490 57),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3632,(R (R Z7413 u21 21) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u116 (R u68 Z1034 68) 116),Z4550,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R Z1735 u38 38),Z5415,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u56 Z2754 56),Z6662,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z560,Z3861,Z7519,Z560⟩,⟨Z1230,(R Z4765 u8 8),Z1230,Z1230⟩,⟨(R u56 Z2028 56),Z5751,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u121 Z2941 121),(R (R Z6966 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z728,Z4116,(R (R Z7621 u21 21) u85 85),Z728⟩,⟨(R u27 Z1403 27),(R Z4892 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,Z6258,Z2329,Z2329⟩,⟨Z3180,Z7084,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3443,Z7334,(R u65 Z33 65)⟩,⟨Z907,Z4412,(R (R Z7817 u104 104) u128 128),Z907⟩,⟨(R u27 Z1565 27),Z5177,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2571 116),Z6497,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3691,Z7435,(R Z323 u8 8)⟩,⟨Z1121,Z4598,Z1121,Z1121⟩,⟨(R Z1814 u100 100),(R Z5454 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2805 u120 120),Z6886,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z645,(R Z3974 u8 8),(R Z7544 u104 104),Z645⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4792 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2138 u44 44),Z6044,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2974 121),(R Z6993 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z758,(R Z4152 u100 100),Z7650,Z758⟩,⟨(R Z1473 u21 21),Z5066,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2371,Z6304,Z2371,Z2371⟩,⟨Z3209,(R (R Z7104 u21 21) u85 85),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3510,(R Z7362 u104 104),(R u1 Z99 1)⟩,⟨(R u27 Z941 27),Z4460,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1618,Z5219,Z1618,Z1618⟩,⟨(R Z2616 u52 52),Z6562,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u68 Z391 68),Z3747,(R Z7465 u104 104),(R u68 Z391 68)⟩,⟨Z1148,Z4662,Z1148,Z1148⟩,⟨(R u101 Z1897 101),Z5492,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2857 u120 120),Z6923,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4014 u8 8),(R (R Z7573 u21 21) u85 85),(R u10 Z678 10)⟩,⟨(R Z1357 u74 74),(R Z4833 u8 8),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2222,Z6084,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7024,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z780,Z4188,Z7685,Z780⟩,⟨Z1508,Z5089,Z1508,Z1508⟩,⟨Z2404,Z6364,Z2404,Z2404⟩,⟨Z3268,Z7131,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3577,Z7390,(R u68 Z175 68)⟩,⟨(R (R Z1012 u4 4) u52 52),(R Z4514 u100 100),(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨Z1653,Z5324,Z1653,Z1653⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6595,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u10 Z481 10),Z3805,(R (R (R Z7493 u21 21) u85 85) u104 104),(R u10 Z481 10)⟩,⟨(R Z1197 u85 85),Z4726,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1960 37),(R Z5598 u100 100),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2918 57),(R Z6945 u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z701,Z4070,(R (R Z7594 u21 21) u85 85),Z701⟩,⟨(R u91 Z1385 91),(R (R Z4865 u8 8) u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z6140 u104 104),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u121 Z3136 121),Z7063,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z811,Z4270,(R (R Z7747 u104 104) u128 128),Z811⟩,⟨Z1525,Z5110,Z1525,Z1525⟩,⟨Z2435,(R (R Z6412 u21 21) u85 85),Z2435,Z2435⟩,⟨(R u56 Z3284 56),Z7165,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R (R Z7320 u21 21) u85 85),(R u65 Z21 65)⟩,⟨(R u65 Z866 65),Z4358,(R Z7790 u128 128),(R u65 Z866 65)⟩,⟨Z1545,(R Z5150 u100 100),Z1545,Z1545⟩,⟨(R u121 Z2532 121),Z6454,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3639,(R (R Z7418 u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨Z1107,(R Z4560 u100 100),Z1107,Z1107⟩,⟨(R Z1760 u100 100),Z5428,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u56 Z2768 56),(R Z6670 u128 128),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u68 Z596 68),Z3866,Z7525,(R u68 Z596 68)⟩,⟨Z1239,(R Z4769 u8 8),Z1239,Z1239⟩,⟨Z2086,Z5796,Z2086,Z2086⟩,⟨(R u121 Z2945 121),Z6971,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z734,Z4124,(R (R (R Z7626 u21 21) u85 85) u128 128),Z734⟩,⟨(R u91 Z1423 91),(R Z4902 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨Z3184,Z7089,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,Z7340,(R u1 Z41 1)⟩,⟨Z918,Z4424,Z7840,Z918⟩,⟨(R u91 Z1580 91),Z5185,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2578 116),Z6510,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z347,Z3708,Z7442,Z347⟩,⟨Z1135,Z4612,Z1135,Z1135⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z5461,(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨(R u56 Z2811 56),Z6890,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z665,(R Z3982 u8 8),(R Z7556 u128 128),Z665⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4804 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2155 108),Z6054,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2978 121),Z6999,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z764,Z4162,Z7657,Z764⟩,⟨(R Z1494 u85 85),Z5073,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2377,(R Z6318 u104 104),Z2377,Z2377⟩,⟨Z3233,Z7109,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3528,Z7368,(R Z113 u4 4)⟩,⟨(R u91 Z967 91),Z4468,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1626,(R Z5258 u100 100),Z1626,Z1626⟩,⟨(R u116 Z2623 116),(R Z6568 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z406,Z3756,Z7477,Z406⟩,⟨Z1167,Z4670,Z1167,Z1167⟩,⟨(R u101 Z1902 101),Z5507,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2863 56),Z6929,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4024 u8 8),(R (R Z7578 u21 21) u85 85),(R u10 Z682 10)⟩,⟨(R u27 Z1364 27),(R Z4842 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2255 108),(R Z6100 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3074 u52 52),Z7029,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z787,Z4210,Z7695,Z787⟩,⟨Z1512,Z5093,Z1512,Z1512⟩,⟨Z2414,Z6378,Z2414,Z2414⟩,⟨(R u56 Z3272 56),(R Z7136 u128 128),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3593,(R Z7397 u128 128),(R u68 Z184 68)⟩,⟨Z1016,Z4522,Z1016,Z1016⟩,⟨(R Z1657 u128 128),(R Z5342 u100 100),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u37 Z2703 37),(R Z6600 u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u10 Z485 10),Z3826,(R (R Z7499 u21 21) u85 85),(R u10 Z485 10)⟩,⟨Z1201,(R (R Z4741 u8 8) u100 100),Z1201,Z1201⟩,⟨(R u37 Z1970 37),(R Z5610 u100 100),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2929 57),(R Z6951 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z711,(R Z4082 u100 100),(R (R Z7599 u21 21) u85 85),Z711⟩,⟨(R u91 Z1390 91),(R Z4870 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2287 37),Z6162,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3143 121),Z7068,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z816,Z4288,Z7760,Z816⟩,⟨Z1529,Z5115,Z1529,Z1529⟩,⟨Z2443,(R (R (R Z6417 u21 21) u85 85) u104 104),Z2443,Z2443⟩,⟨Z3322,(R Z7172 u128 128),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,(R Z7299 u104 104),(R u1 Z5 1)⟩,⟨Z821,Z4308,(R Z7768 u128 128),Z821⟩,⟨Z1534,Z5129,Z1534,Z1534⟩,⟨Z2451,(R (R Z6426 u21 21) u85 85),Z2451,Z2451⟩⟩,⟨⟨(R (R u68 Z192 68) u100 100),Z3603,(R Z7403 u104 104),(R (R u68 Z192 68) u100 100)⟩,⟨Z1026,Z4532,Z1026,Z1026⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5375 u100 100),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2722 u21 21),(R Z6620 u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u91 Z541 91),Z3835,Z7506,(R u91 Z541 91)⟩,⟨(R u56 Z1210 56),(R Z4755 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z1995 101),(R Z5710 u100 100),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2934 121),(R Z6958 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4096,(R (R (R Z7606 u21 21) u85 85) u104 104),(R Z719 u74 74)⟩,⟨(R u27 Z1395 27),(R Z4882 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2311 101),(R (R Z6241 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3158,(R Z7074 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3418,(R (R Z7326 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z895,Z4372,(R Z7805 u104 104),Z895⟩,⟨Z1551,Z5163,Z1551,Z1551⟩,⟨Z2561,Z6469,Z2561,Z2561⟩⟩,⟨⟨Z295,Z3658,Z7425,Z295⟩,⟨Z1112,(R Z4580 u100 100),Z1112,Z1112⟩,⟨Z1773,Z5441,Z1773,Z1773⟩,⟨Z2797,(R Z6705 u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3876,Z7533,(R u108 (R u68 Z611 68) 108)⟩,⟨(R Z1250 u120 120),(R Z4777 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2112,Z5851,Z2112,Z2112⟩,⟨(R u57 Z2950 57),Z6977,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z749,Z4134,Z7637,Z749⟩,⟨(R u91 Z1428 91),Z4965,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2354 u38 38),Z6288,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3202,(R (R Z7095 u21 21) u85 85),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3472,Z7351,(R u68 (R u65 Z62 65) 68)⟩,⟨Z930,Z4436,(R Z7848 u128 128),Z930⟩,⟨(R u91 Z1591 91),Z5206,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2583 116),(R Z6538 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u68 Z380 68),Z3721,Z7451,(R u68 Z380 68)⟩,⟨Z1140,Z4622,Z1140,Z1140⟩,⟨(R u101 Z1890 101),Z5478,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2843,Z6899,Z2843,Z2843⟩⟩,⟨⟨Z671,(R Z3996 u8 8),(R Z7565 u128 128),Z671⟩,⟨(R u10 Z1326 10),(R Z4813 u8 8),(R u10 Z1326 10),(R u10 Z1326 10)⟩,⟨(R Z2191 u44 44),Z6066,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z2998,(R Z7008 u128 128),Z2998,Z2998⟩⟩,⟨⟨Z771,Z4177,(R Z7665 u104 104),Z771⟩,⟨Z1501,Z5080,Z1501,Z1501⟩,⟨Z2382,(R Z6347 u128 128),Z2382,Z2382⟩,⟨(R Z3258 u128 128),Z7116,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3543,(R Z7375 u104 104),(R u65 Z125 65)⟩,⟨(R u91 Z979 91),Z4496,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1634,Z5302,Z1634,Z1634⟩,⟨(R u116 Z2675 116),Z6577,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R Z455 u74 74),Z3780,Z7486,(R Z455 u74 74)⟩,⟨Z1182,Z4690,Z1182,Z1182⟩,⟨(R u101 Z1938 101),Z5557,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2874 56),Z6936,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z687,(R Z4042 u8 8),(R (R Z7585 u21 21) u85 85),Z687⟩,⟨(R u91 Z1378 91),(R Z4850 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2265 108),(R (R Z6118 u21 21) u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3105,Z7054,Z3105,Z3105⟩⟩,⟨⟨(R Z801 u8 8),Z4246,Z7736,(R Z801 u8 8)⟩,⟨Z1518,Z5100,Z1518,Z1518⟩,⟨Z2428,(R Z6400 u128 128),Z2428,Z2428⟩,⟨Z3277,(R Z7147 u104 104),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3378,Z7310,(R u1 Z10 1)⟩,⟨Z826,Z4320,(R (R Z7775 u104 104) u128 128),Z826⟩,⟨Z1538,Z5136,Z1538,Z1538⟩,⟨(R u108 Z2468 108),(R (R Z6440 u21 21) u85 85),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3615,(R Z7410 u128 128),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1030 116),Z4544,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1712,Z5389,Z1712,Z1712⟩,⟨(R u101 Z2738 101),Z6653,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3858,(R Z7511 u128 128),(R u91 Z554 91)⟩,⟨(R Z1222 u8 8),(R Z4759 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1999 101),Z5736,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2938 121),(R (R Z6962 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4110,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),(R Z723 u74 74)⟩,⟨(R u27 Z1399 27),(R Z4887 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2320 101),Z6249,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3174,(R Z7081 u128 128),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3436,(R (R (R Z7331 u21 21) u85 85) u128 128),(R u65 Z30 65)⟩,⟨Z904,Z4394,(R (R Z7811 u104 104) u128 128),Z904⟩,⟨(R u27 Z1558 27),Z5172,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2567 u52 52),Z6488,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z300,Z3670,Z7431,Z300⟩,⟨(R Z1116 u21 21),Z4590,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1791,Z5451,Z1791,Z1791⟩,⟨(R Z2802 u120 120),(R Z6711 u128 128),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z639,Z3882,(R Z7540 u104 104),Z639⟩,⟨Z1254,(R Z4783 u8 8),Z1254,Z1254⟩,⟨(R u10 Z2135 10),Z6032,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 Z2954 57),Z6986,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z754,Z4146,Z7646,Z754⟩,⟨Z1447,Z5059,Z1447,Z1447⟩,⟨Z2367,(R (R Z6297 u21 21) u85 85),Z2367,Z2367⟩,⟨(R Z3206 u128 128),(R (R (R Z7099 u21 21) u85 85) u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,Z7359,(R u65 Z68 65)⟩,⟨Z934,Z4448,Z934,Z934⟩,⟨(R u91 Z1598 91),Z5213,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2587,Z6552,Z2587,Z2587⟩⟩,⟨⟨(R u68 Z385 68),Z3743,(R Z7460 u128 128),(R u68 Z385 68)⟩,⟨(R Z1144 u85 85),Z4648,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1894 101),Z5487,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2854 u120 120),Z6920,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z675,(R Z4006 u8 8),(R (R Z7569 u21 21) u85 85),Z675⟩,⟨(R Z1354 u74 74),(R (R Z4828 u8 8) u100 100),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2198 108),Z6080,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7014 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z775,Z4182,Z7679,Z775⟩,⟨Z1505,Z5086,Z1505,Z1505⟩,⟨Z2392,(R (R Z6352 u21 21) u85 85),Z2392,Z2392⟩,⟨Z3265,Z7126,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,Z7386,(R u65 Z130 65)⟩,⟨Z989,Z4508,Z989,Z989⟩,⟨Z1644,(R Z5317 u100 100),Z1644,Z1644⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z6589,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u10 Z475 10),Z3789,(R (R Z7490 u21 21) u85 85),(R u10 Z475 10)⟩,⟨Z1194,Z4706,Z1194,Z1194⟩,⟨(R Z1957 u104 104),Z5585,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u56 (R Z2882 u52 52) 56),Z6941,(R u56 (R Z2882 u52 52) 56),(R u56 (R Z2882 u52 52) 56)⟩⟩,⟨⟨Z691,Z4052,(R (R (R Z7589 u21 21) u85 85) u104 104),Z691⟩,⟨(R u91 Z1382 91),(R Z4857 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2272 108),Z6136,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3116 57),Z7059,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z805,Z4256,(R Z7743 u104 104),Z805⟩,⟨Z1522,Z5107,Z1522,Z1522⟩,⟨Z2432,(R (R Z6405 u21 21) u85 85),Z2432,Z2432⟩,⟨(R u56 Z3281 56),Z7161,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z7315,(R u1 Z18 1)⟩,⟨(R u1 Z833 1),Z4342,(R Z7786 u128 128),(R u1 Z833 1)⟩,⟨Z1542,Z5141,Z1542,Z1542⟩,⟨(R u57 Z2493 57),(R (R (R Z6447 u21 21) u85 85) u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z247,Z3633,(R (R Z7414 u21 21) u85 85),Z247⟩,⟨(R u116 (R u68 Z1035 68) 116),Z4552,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R Z1737 u38 38),Z5416,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2755 56),Z6663,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z565,Z3862,Z7520,Z565⟩,⟨Z1232,(R Z4766 u8 8),Z1232,Z1232⟩,⟨(R (R Z2033 u8 8) u38 38),Z5752,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2942 121),(R (R Z6968 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z729,Z4118,(R (R (R Z7622 u21 21) u85 85) u128 128),Z729⟩,⟨(R u27 Z1404 27),(R Z4893 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2335,(R Z6262 u104 104),Z2335,Z2335⟩,⟨Z3181,Z7085,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3445,(R Z7335 u104 104),(R u65 Z34 65)⟩,⟨Z908,Z4414,Z7834,Z908⟩,⟨(R u27 Z1566 27),Z5180,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2573,Z6498,Z2573,Z2573⟩⟩,⟨⟨(R Z324 u8 8),Z3692,Z7438,(R Z324 u8 8)⟩,⟨Z1132,Z4602,Z1132,Z1132⟩,⟨(R Z1815 u100 100),Z5455,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2806,Z6887,Z2806,Z2806⟩⟩,⟨⟨Z647,(R Z3976 u8 8),(R (R Z7545 u104 104) u128 128),Z647⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4800 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2144 108),Z6048,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2975 121),Z6995,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z759,Z4154,(R Z7652 u104 104),Z759⟩,⟨Z1476,Z5067,Z1476,Z1476⟩,⟨Z2374,Z6305,Z2374,Z2374⟩,⟨(R Z3210 u128 128),(R (R Z7105 u21 21) u85 85),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3512,Z7364,(R u1 Z100 1)⟩,⟨(R u27 Z945 27),Z4462,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1620,Z5221,Z1620,Z1620⟩,⟨(R Z2618 u52 52),Z6564,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z393,Z3749,(R (R Z7467 u104 104) u128 128),Z393⟩,⟨Z1154,Z4664,Z1154,Z1154⟩,⟨(R u101 Z1898 101),Z5493,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2858,(R Z6924 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z679,(R Z4016 u8 8),(R (R Z7575 u21 21) u85 85),Z679⟩,⟨(R Z1358 u74 74),(R Z4836 u8 8),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2250 108),Z6090,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7025,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z781,Z4194,(R Z7686 u128 128),Z781⟩,⟨Z1509,Z5090,Z1509,Z1509⟩,⟨Z2406,Z6366,Z2406,Z2406⟩,⟨(R u56 Z3269 56),Z7132,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3578,(R Z7391 u128 128),(R u68 Z178 68)⟩,⟨(R (R Z1013 u4 4) u52 52),(R Z4516 u100 100),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R Z1654 u128 128),Z5325,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z6596,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u10 Z482 10),Z3813,(R (R Z7495 u21 21) u85 85),(R u10 Z482 10)⟩,⟨(R Z1198 u85 85),Z4728,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1961 37),Z5601,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2925 57),(R (R Z6946 u21 21) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z705,Z4072,(R (R Z7595 u21 21) u85 85),Z705⟩,⟨(R u91 Z1387 91),(R (R Z4866 u8 8) u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,Z6146,Z2276,Z2276⟩,⟨(R u121 Z3137 121),Z7065,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z813,Z4272,Z7754,Z813⟩,⟨Z1526,Z5112,Z1526,Z1526⟩,⟨Z2437,(R (R Z6413 u21 21) u85 85),Z2437,Z2437⟩,⟨Z3317,(R Z7166 u128 128),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R (R Z7321 u21 21) u85 85),(R u65 Z22 65)⟩,⟨(R Z878 u85 85),Z4360,Z7794,(R Z878 u85 85)⟩,⟨Z1546,(R Z5154 u100 100),Z1546,Z1546⟩,⟨Z2537,Z6456,Z2537,Z2537⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3641,(R (R Z7420 u21 21) u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨Z1108,(R Z4564 u100 100),Z1108,Z1108⟩,⟨(R Z1761 u100 100),Z5431,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2771,(R Z6672 u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u108 Z598 108),Z3868,Z7526,(R u108 Z598 108)⟩,⟨Z1241,(R Z4770 u8 8),Z1241,Z1241⟩,⟨(R u121 Z2096 121),Z5805,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,Z6972,Z2946,Z2946⟩⟩,⟨⟨Z738,Z4126,(R (R Z7630 u21 21) u85 85),Z738⟩,⟨(R u91 Z1424 91),Z4906,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2348,Z6274,Z2348,Z2348⟩,⟨Z3192,Z7090,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,Z7341,(R u1 Z42 1)⟩,⟨Z920,Z4426,(R Z7841 u128 128),Z920⟩,⟨(R u91 Z1584 91),Z5190,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2579 116),Z6512,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z348,Z3713,(R Z7445 u104 104),Z348⟩,⟨Z1136,Z4614,Z1136,Z1136⟩,⟨(R u37 Z1879 37),Z5462,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2813 56),Z6891,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z666,(R Z3984 u8 8),Z7558,Z666⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4806 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2157 108),Z6056,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2979 121),(R Z7000 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z765,Z4164,Z7658,Z765⟩,⟨(R Z1495 u85 85),Z5074,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2378,Z6325,Z2378,Z2378⟩,⟨Z3234,(R Z7110 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3531,(R Z7369 u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z970 91),Z4472,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1627,Z5261,Z1627,Z1627⟩,⟨(R u116 Z2626 116),(R Z6569 u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3757,(R Z7478 u128 128),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1168,Z4672,Z1168,Z1168⟩,⟨(R u101 Z1903 101),Z5508,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2867 56),Z6930,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4028 u8 8),(R (R Z7579 u21 21) u85 85),(R u10 Z683 10)⟩,⟨(R u27 Z1367 27),(R Z4843 u8 8),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2256 108),Z6106,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7030 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z796,(R Z4214 u100 100),Z7699,Z796⟩,⟨Z1513,Z5094,Z1513,Z1513⟩,⟨Z2418,Z6381,Z2418,Z2418⟩,⟨(R u56 Z3273 56),(R Z7137 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3594,(R (R Z7398 u21 21) u85 85),(R u68 Z188 68)⟩,⟨(R u68 Z1018 68),Z4524,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1658 u128 128),Z5354,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u37 Z2706 37),(R Z6606 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3828,(R (R (R Z7500 u21 21) u85 85) u128 128),(R u27 Z518 27)⟩,⟨Z1202,(R Z4751 u8 8),Z1202,Z1202⟩,⟨(R u37 Z1971 37),Z5661,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2930 121),Z6953,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z712,(R Z4084 u100 100),(R (R Z7600 u21 21) u85 85),Z712⟩,⟨(R u91 Z1391 91),(R Z4874 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2291 37),(R Z6166 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3144 121),(R (R Z7069 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z817,Z4292,Z7761,Z817⟩,⟨Z1530,Z5116,Z1530,Z1530⟩,⟨Z2444,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2444,Z2444⟩,⟨Z3331,(R (R Z7294 u21 21) u85 85),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,Z7301,(R u1 Z6 1)⟩,⟨Z822,Z4310,(R Z7770 u104 104),Z822⟩,⟨Z1535,Z5131,Z1535,Z1535⟩,⟨Z2455,(R (R Z6429 u21 21) u85 85),Z2455,Z2455⟩⟩,⟨⟨(R (R u68 Z193 68) u100 100),Z3604,Z7405,(R (R u68 Z193 68) u100 100)⟩,⟨(R u68 Z1027 68),Z4534,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5383,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2729 101),(R Z6624 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3837,Z7507,(R u91 Z544 91)⟩,⟨(R u56 Z1214 56),(R Z4756 u8 8),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z1996 101),(R Z5714 u100 100),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2935 121),(R (R Z6959 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4098,(R (R (R Z7607 u21 21) u85 85) u104 104),(R Z720 u74 74)⟩,⟨(R u27 Z1396 27),(R Z4883 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),(R (R Z6242 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3166,Z7077,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3432,(R (R Z7327 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z896,Z4380,(R Z7806 u104 104),Z896⟩,⟨Z1552,Z5165,Z1552,Z1552⟩,⟨(R Z2562 u52 52),Z6472,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z296,Z3661,(R Z7426 u104 104),Z296⟩,⟨Z1113,(R Z4584 u100 100),Z1113,Z1113⟩,⟨Z1786,Z5443,Z1786,Z1786⟩,⟨Z2799,(R Z6706 u128 128),Z2799,Z2799⟩⟩,⟨⟨Z618,Z3879,Z7536,Z618⟩,⟨(R Z1251 u120 120),(R Z4778 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2117,Z5872,Z2117,Z2117⟩,⟨(R u57 Z2951 57),Z6979,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z751,Z4138,Z7640,Z751⟩,⟨(R u91 Z1429 91),(R Z4981 u100 100),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2355 u38 38),(R Z6289 u128 128),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3203,(R (R Z7096 u21 21) u85 85),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3475,Z7353,(R u68 (R u65 Z64 65) 68)⟩,⟨Z931,Z4442,(R Z7852 u128 128),Z931⟩,⟨(R u91 Z1592 91),Z5207,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2584,(R Z6540 u104 104),Z2584,Z2584⟩⟩,⟨⟨Z381,Z3722,(R Z7452 u128 128),Z381⟩,⟨Z1141,Z4638,Z1141,Z1141⟩,⟨(R u101 Z1891 101),Z5479,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2845,(R Z6900 u128 128),Z2845,Z2845⟩⟩,⟨⟨(R u10 Z672 10),(R Z4000 u8 8),(R Z7566 u128 128),(R u10 Z672 10)⟩,⟨Z1329,(R Z4815 u8 8),Z1329,Z1329⟩,⟨(R Z2193 u44 44),(R Z6070 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7010 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z772,Z4178,Z7673,Z772⟩,⟨Z1502,Z5081,Z1502,Z1502⟩,⟨Z2386,(R Z6348 u128 128),Z2386,Z2386⟩,⟨(R Z3259 u128 128),Z7118,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,(R (R Z7376 u104 104) u128 128),(R u65 Z126 65)⟩,⟨(R u91 Z980 91),Z4502,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1635,Z5305,Z1635,Z1635⟩,⟨(R u116 Z2677 116),Z6578,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u10 Z462 10),Z3782,(R Z7487 u128 128),(R u10 Z462 10)⟩,⟨Z1183,Z4692,Z1183,Z1183⟩,⟨(R u101 Z1939 101),Z5566,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2875 56),Z6937,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4044 u8 8),(R (R Z7586 u21 21) u85 85),(R u10 Z688 10)⟩,⟨(R u91 Z1379 91),(R Z4852 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2268 108),Z6125,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3106 57),(R (R Z7055 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4248,Z7739,(R Z802 u8 8)⟩,⟨Z1519,Z5101,Z1519,Z1519⟩,⟨Z2429,(R (R Z6401 u21 21) u85 85),Z2429,Z2429⟩,⟨(R u56 Z3278 56),(R (R Z7151 u104 104) u128 128),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3380,Z7311,(R u1 Z11 1)⟩,⟨Z828,Z4324,Z7782,Z828⟩,⟨Z1539,Z5137,Z1539,Z1539⟩,⟨(R u108 Z2474 108),(R (R Z6441 u21 21) u85 85),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3616,(R (R Z7411 u21 21) u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 (R u68 Z1031 68) 116),Z4546,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨Z1726,Z5397,Z1726,Z1726⟩,⟨(R u101 Z2740 101),Z6654,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3859,Z7512,(R u91 Z555 91)⟩,⟨Z1228,(R Z4761 u8 8),Z1228,Z1228⟩,⟨(R u101 Z2000 101),Z5737,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2939 121),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z724,Z4112,(R (R Z7618 u21 21) u85 85),Z724⟩,⟨(R u27 Z1400 27),(R Z4888 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2322 101),Z6250,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3178,(R (R Z7082 u21 21) u85 85),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3437,Z7332,(R u65 Z31 65)⟩,⟨Z905,Z4396,(R Z7815 u104 104),Z905⟩,⟨(R u27 Z1559 27),Z5175,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2568 116),(R Z6490 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R Z321 u8 8),Z3689,Z7432,(R Z321 u8 8)⟩,⟨(R Z1117 u21 21),Z4592,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z1812 u100 100),Z5452,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2803 u120 120),(R Z6712 u128 128),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z640,Z3883,(R Z7541 u104 104),Z640⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4787 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u10 Z2136 10),Z6038,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u57 Z2955 57),Z6990,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z755,Z4148,Z7647,Z755⟩,⟨(R Z1469 u21 21),Z5062,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2368,(R (R Z6298 u21 21) u85 85),Z2368,Z2368⟩,⟨(R Z3207 u128 128),(R (R Z7101 u21 21) u85 85),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3508,Z7360,(R u65 Z71 65)⟩,⟨Z935,Z4450,Z935,Z935⟩,⟨Z1603,Z5214,Z1603,Z1603⟩,⟨Z2592,Z6558,Z2592,Z2592⟩⟩,⟨⟨Z387,Z3745,(R Z7462 u104 104),Z387⟩,⟨(R Z1145 u85 85),Z4650,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1895 101),Z5488,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2855 u120 120),Z6921,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4008 u8 8),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u10 Z676 10)⟩,⟨Z1355,(R Z4831 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2201 108),Z6081,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7015 u104 104) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z777,Z4184,Z7680,Z777⟩,⟨Z1506,Z5087,Z1506,Z1506⟩,⟨Z2401,Z6354,Z2401,Z2401⟩,⟨(R u56 Z3266 56),Z7128,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3572,(R Z7387 u128 128),(R u68 Z172 68)⟩,⟨(R Z1010 u4 4),Z4510,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1646,Z5318,Z1646,Z1646⟩,⟨(R (R u116 Z2695 116) u120 120),Z6590,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u10 Z478 10),Z3791,(R (R Z7491 u21 21) u85 85),(R u10 Z478 10)⟩,⟨(R Z1195 u85 85),Z4722,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1958,Z5587,Z1958,Z1958⟩,⟨(R u57 Z2915 57),Z6943,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z699,Z4060,(R (R Z7591 u21 21) u85 85),Z699⟩,⟨(R u91 Z1383 91),(R (R Z4859 u8 8) u100 100),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z6138 u104 104),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u57 Z3118 57),(R Z7060 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z806,Z4260,(R Z7745 u104 104),Z806⟩,⟨Z1523,Z5108,Z1523,Z1523⟩,⟨Z2433,(R (R Z6406 u21 21) u85 85),Z2433,Z2433⟩,⟨(R u56 Z3282 56),(R Z7162 u128 128),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,Z7317,(R u65 Z19 65)⟩,⟨(R u1 Z840 1),Z4344,Z7788,(R u1 Z840 1)⟩,⟨Z1543,Z5146,Z1543,Z1543⟩,⟨(R u121 Z2516 121),(R (R (R Z6448 u21 21) u85 85) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z264,Z3635,(R (R (R Z7415 u21 21) u85 85) u104 104),Z264⟩,⟨Z1095,(R Z4554 u100 100),Z1095,Z1095⟩,⟨Z1755,Z5417,Z1755,Z1755⟩,⟨Z2758,Z6664,Z2758,Z2758⟩⟩,⟨⟨(R u10 Z577 10),Z3863,Z7522,(R u10 Z577 10)⟩,⟨Z1235,(R Z4767 u8 8),Z1235,Z1235⟩,⟨Z2064,(R Z5768 u100 100),Z2064,Z2064⟩,⟨(R u121 Z2943 121),(R (R Z6969 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z732,Z4120,(R (R Z7624 u21 21) u85 85),Z732⟩,⟨(R u91 Z1421 91),(R Z4895 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2341,(R Z6264 u104 104),Z2341,Z2341⟩,⟨Z3182,Z7086,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z35,Z3446,Z7337,Z35⟩,⟨Z909,Z4416,Z7835,Z909⟩,⟨(R u27 Z1570 27),Z5181,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2574,Z6499,Z2574,Z2574⟩⟩,⟨⟨Z331,Z3696,Z7439,Z331⟩,⟨Z1133,Z4604,Z1133,Z1133⟩,⟨Z1817,Z5457,Z1817,Z1817⟩,⟨(R u56 Z2808 56),(R (R Z6888 u21 21) u85 85),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z648,(R Z3978 u8 8),Z7554,Z648⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4801 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2145 108),(R (R Z6050 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2976 121),Z6996,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z760,Z4156,Z7654,Z760⟩,⟨Z1483,Z5071,Z1483,Z1483⟩,⟨Z2375,Z6306,Z2375,Z2375⟩,⟨Z3211,(R (R (R Z7106 u21 21) u85 85) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3514,Z7365,(R u1 Z101 1)⟩,⟨(R u27 Z954 27),Z4464,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1621,Z5233,Z1621,Z1621⟩,⟨(R Z2619 u52 52),(R Z6565 u128 128),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u68 Z396 68),Z3750,Z7474,(R u68 Z396 68)⟩,⟨Z1156,Z4666,Z1156,Z1156⟩,⟨(R u101 Z1899 101),Z5500,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2861 56),Z6926,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z680,(R Z4020 u8 8),(R (R Z7576 u21 21) u85 85),Z680⟩,⟨(R u27 Z1362 27),(R Z4837 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2252 108),Z6096,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3052,(R Z7026 u128 128),Z3052,Z3052⟩⟩,⟨⟨Z783,Z4196,Z7688,Z783⟩,⟨Z1510,Z5091,Z1510,Z1510⟩,⟨Z2407,(R Z6370 u104 104),Z2407,Z2407⟩,⟨Z3270,Z7134,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3579,Z7395,(R u68 Z179 68)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4518,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R Z1655 u128 128),Z5326,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),(R Z6598 u128 128),(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u10 Z483 10),Z3816,(R (R Z7496 u21 21) u85 85),(R u10 Z483 10)⟩,⟨Z1199,Z4730,Z1199,Z1199⟩,⟨(R u37 Z1962 37),Z5606,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2926 57),Z6947,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z706,Z4078,(R (R (R Z7596 u21 21) u85 85) u128 128),Z706⟩,⟨(R u91 Z1388 91),(R (R Z4867 u8 8) u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),Z6150,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3138 121),Z7066,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z814,Z4280,Z7756,Z814⟩,⟨Z1527,Z5113,Z1527,Z1527⟩,⟨Z2438,(R (R Z6414 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3319,Z7170,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R (R Z7322 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z883,Z4364,(R Z7795 u128 128),Z883⟩,⟨Z1547,Z5158,Z1547,Z1547⟩,⟨Z2541,Z6457,Z2541,Z2541⟩⟩,⟨⟨(R Z272 u38 38),Z3642,(R (R Z7421 u21 21) u85 85),(R Z272 u38 38)⟩,⟨Z1109,(R Z4568 u100 100),Z1109,Z1109⟩,⟨(R Z1762 u100 100),Z5432,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2778 u38 38),Z6678,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3873,Z7528,(R u108 (R u68 Z600 68) 108)⟩,⟨Z1244,(R Z4771 u8 8),Z1244,Z1244⟩,⟨(R u121 Z2100 121),Z5815,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),Z6973,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z739,Z4128,(R (R (R Z7631 u21 21) u85 85) u128 128),Z739⟩,⟨(R u91 Z1425 91),(R Z4911 u100 100),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2350 u38 38),Z6276,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3193,Z7092,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3469,(R Z7342 u128 128),(R u10 (R u1 Z43 1) 10)⟩,⟨Z924,Z4428,(R Z7842 u128 128),Z924⟩,⟨(R u91 Z1585 91),Z5191,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2580 116),Z6513,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z349,Z3716,Z7447,Z349⟩,⟨Z1137,Z4616,Z1137,Z1137⟩,⟨(R u37 Z1885 37),Z5463,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2815 56),(R Z6893 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z668,(R Z3988 u8 8),Z7559,Z668⟩,⟨Z1307,(R Z4807 u8 8),Z1307,Z1307⟩,⟨(R Z2168 u74 74),Z6060,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2980 121),(R Z7001 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z766,Z4166,(R Z7661 u104 104),Z766⟩,⟨(R Z1498 u85 85),Z5076,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2379,Z6328,Z2379,Z2379⟩,⟨Z3251,Z7112,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3536,(R Z7371 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z971 91),(R Z4476 u100 100),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1628,Z5297,Z1628,Z1628⟩,⟨(R u116 Z2627 116),(R Z6570 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3763,Z7480,(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1170 u21 21),Z4682,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1904 101),Z5529,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 Z2868 56),(R Z6931 u128 128),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4032 u8 8),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u10 Z684 10)⟩,⟨(R u27 Z1368 27),(R Z4846 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2259 108),Z6110,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7034,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z798 u8 8),Z4220,Z7703,(R Z798 u8 8)⟩,⟨Z1514,Z5095,Z1514,Z1514⟩,⟨Z2420,Z6382,Z2420,Z2420⟩,⟨Z3274,Z7140,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z3596,Z7399,(R (R u68 Z189 68) u100 100)⟩,⟨(R u116 Z1019 116),Z4526,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1659,Z5360,Z1659,Z1659⟩,⟨(R u37 Z2708 37),(R Z6608 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z520 27),Z3829,Z7502,(R u27 Z520 27)⟩,⟨(R u56 Z1205 56),(R Z4752 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z1972 37),Z5705,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2931 121),Z6954,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z713,Z4088,(R (R Z7602 u21 21) u85 85),Z713⟩,⟨(R u91 Z1392 91),(R Z4875 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2304 101),Z6233,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3149 121),Z7070,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z818,Z4302,(R Z7762 u128 128),Z818⟩,⟨Z1531,(R Z5117 u100 100),Z1531,Z1531⟩,⟨Z2445,(R (R (R Z6419 u21 21) u85 85) u104 104),Z2445,Z2445⟩,⟨Z3337,Z7295,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,Z7304,(R u1 Z7 1)⟩,⟨Z823,Z4312,(R Z7771 u104 104),Z823⟩,⟨Z1536,Z5132,Z1536,Z1536⟩,⟨(R u108 Z2462 108),(R (R Z6430 u21 21) u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3613,Z7408,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u116 Z1028 116),Z4536,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5387,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2732 101),(R (R Z6626 u104 104) u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3839,Z7509,(R u91 Z546 91)⟩,⟨(R u56 Z1216 56),(R Z4757 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z1997 101),Z5732,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2936 121),(R (R Z6960 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z721,Z4100,(R (R (R Z7609 u21 21) u85 85) u104 104),Z721⟩,⟨(R u27 Z1397 27),(R Z4884 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),Z6245,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3172,Z7079,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3433,(R (R Z7329 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z898,(R Z4384 u100 100),(R (R Z7807 u104 104) u128 128),Z898⟩,⟨Z1553,Z5170,Z1553,Z1553⟩,⟨(R Z2563 u52 52),Z6482,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z297,Z3663,Z7428,Z297⟩,⟨Z1114,(R Z4586 u100 100),Z1114,Z1114⟩,⟨Z1787,(R Z5444 u100 100),Z1787,Z1787⟩,⟨(R Z2800 u120 120),(R Z6707 u128 128),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z619,Z3880,Z7537,Z619⟩,⟨(R Z1252 u120 120),(R Z4781 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2122,Z5918,Z2122,Z2122⟩,⟨(R u57 Z2952 57),Z6980,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z752,Z4140,Z7643,Z752⟩,⟨(R u91 Z1430 91),Z5057,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2358,(R Z6290 u128 128),Z2358,Z2358⟩,⟨Z3204,(R (R Z7097 u21 21) u85 85),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3489,Z7356,(R u68 (R u65 Z65 65) 68)⟩,⟨Z932,Z4444,Z932,Z932⟩,⟨(R u91 Z1596 91),Z5211,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,Z6546,Z2585,Z2585⟩⟩,⟨⟨Z382,Z3724,Z7455,Z382⟩,⟨(R Z1142 u85 85),Z4644,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1892 101),Z5480,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2850,Z6917,Z2850,Z2850⟩⟩,⟨⟨Z673,(R Z4002 u8 8),(R (R Z7567 u21 21) u85 85),Z673⟩,⟨Z1344,(R Z4826 u8 8),Z1344,Z1344⟩,⟨(R Z2194 u44 44),(R Z6072 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7011 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z773,Z4179,Z7675,Z773⟩,⟨Z1503,Z5082,Z1503,Z1503⟩,⟨Z2388,(R (R Z6349 u21 21) u85 85),Z2388,Z2388⟩,⟨(R Z3260 u128 128),Z7122,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,Z7383,(R u65 Z127 65)⟩,⟨(R u91 Z982 91),Z4504,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1640,Z5312,Z1640,Z1640⟩,⟨(R u116 Z2682 116),Z6581,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u10 Z471 10),Z3784,(R Z7488 u128 128),(R u10 Z471 10)⟩,⟨Z1184,Z4700,Z1184,Z1184⟩,⟨(R u101 Z1940 101),Z5570,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2879 56),(R Z6938 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4046 u8 8),(R (R (R Z7587 u21 21) u85 85) u128 128),(R u10 Z689 10)⟩,⟨(R u91 Z1380 91),(R Z4853 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z6130,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u57 Z3110 57),Z7056,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4250,(R Z7740 u128 128),(R Z803 u8 8)⟩,⟨Z1520,Z5103,Z1520,Z1520⟩,⟨Z2430,(R (R Z6402 u21 21) u85 85),Z2430,Z2430⟩,⟨(R u56 Z3279 56),Z7158,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R Z7312 u104 104),(R u1 Z15 1)⟩,⟨Z829,Z4326,Z7784,Z829⟩,⟨Z1540,(R Z5138 u100 100),Z1540,Z1540⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R (R Z6445 u21 21) u85 85) u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3620,(R (R Z7412 u21 21) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u116 Z1033 116),Z4548,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1734 u38 38),Z5401,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2753,Z6661,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z557 91),Z3860,Z7513,(R u91 Z557 91)⟩,⟨Z1229,(R Z4762 u8 8),Z1229,Z1229⟩,⟨(R Z2009 u104 104),Z5750,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2940 121),(R (R Z6965 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z726,Z4114,(R (R Z7620 u21 21) u85 85),Z726⟩,⟨(R u27 Z1402 27),(R Z4891 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,Z6254,Z2325,Z2325⟩,⟨Z3179,Z7083,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3441,Z7333,(R u65 Z32 65)⟩,⟨Z906,Z4410,(R (R Z7816 u104 104) u128 128),Z906⟩,⟨(R u27 Z1564 27),Z5176,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2570 116),Z6494,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3690,Z7434,(R Z322 u8 8)⟩,⟨(R Z1119 u21 21),Z4596,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1813 u100 100),Z5453,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2804,Z6885,Z2804,Z2804⟩⟩,⟨⟨Z643,Z3886,(R Z7543 u104 104),Z643⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4789 u8 8) u100 100),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u10 Z2137 10),Z6040,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2973 121),Z6992,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z757,(R Z4150 u100 100),Z7649,Z757⟩,⟨Z1470,Z5065,Z1470,Z1470⟩,⟨Z2369,(R (R Z6300 u21 21) u85 85),Z2369,Z2369⟩,⟨(R Z3208 u128 128),(R (R Z7102 u21 21) u85 85),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3509,(R Z7361 u128 128),Z88⟩,⟨Z936,Z4458,Z936,Z936⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨Z2594,Z6560,Z2594,Z2594⟩⟩,⟨⟨(R u68 Z390 68),Z3746,(R Z7463 u104 104),(R u68 Z390 68)⟩,⟨(R Z1146 u85 85),Z4652,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1896 101),Z5491,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2856 u120 120),Z6922,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4012 u8 8) u100 100),(R (R Z7572 u21 21) u85 85),(R u10 Z677 10)⟩,⟨(R Z1356 u74 74),(R Z4832 u8 8),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2203 108),Z6082,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7022,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z778,Z4186,(R Z7681 u128 128),Z778⟩,⟨Z1507,Z5088,Z1507,Z1507⟩,⟨Z2403,Z6357,Z2403,Z2403⟩,⟨Z3267,(R Z7129 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3575,Z7389,(R u68 Z173 68)⟩,⟨(R Z1011 u52 52),Z4512,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1649,Z5320,Z1649,Z1649⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6591,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u10 Z480 10),Z3792,(R (R Z7492 u21 21) u85 85),(R u10 Z480 10)⟩,⟨(R Z1196 u85 85),Z4724,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1959 37),Z5596,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2916 57),Z6944,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z700,Z4068,(R (R Z7592 u21 21) u85 85),Z700⟩,⟨(R u91 Z1384 91),(R (R Z4861 u8 8) u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z6139 u104 104),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 Z3132 121),Z7062,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z809,Z4264,(R Z7746 u104 104),Z809⟩,⟨Z1524,Z5109,Z1524,Z1524⟩,⟨Z2434,(R (R Z6410 u21 21) u85 85),Z2434,Z2434⟩,⟨Z3283,Z7164,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,Z7318,(R u65 Z20 65)⟩,⟨(R u65 Z859 65),Z4348,Z7789,(R u65 Z859 65)⟩,⟨Z1544,Z5147,Z1544,Z1544⟩,⟨(R u121 Z2523 121),Z6449,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3637,(R (R Z7417 u21 21) u85 85),(R (R Z269 u8 8) u38 38)⟩,⟨Z1106,(R Z4556 u100 100),Z1106,Z1106⟩,⟨(R Z1759 u100 100),Z5424,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u56 Z2766 56),Z6667,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3864,(R Z7523 u104 104),(R (R Z590 u4 4) u44 44)⟩,⟨Z1238,(R Z4768 u8 8),Z1238,Z1238⟩,⟨(R u57 Z2067 57),(R Z5773 u100 100),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2944 121),(R (R (R Z6970 u21 21) u85 85) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z733,Z4122,(R (R Z7625 u21 21) u85 85),Z733⟩,⟨(R u91 Z1422 91),(R Z4901 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2342,Z6270,Z2342,Z2342⟩,⟨Z3183,(R Z7087 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3449,Z7338,(R u10 (R u1 Z40 1) 10)⟩,⟨Z911,Z4420,(R Z7836 u128 128),Z911⟩,⟨(R u27 Z1571 27),Z5182,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2577,Z6509,Z2577,Z2577⟩⟩,⟨⟨Z334,Z3706,Z7441,Z334⟩,⟨Z1134,Z4610,Z1134,Z1134⟩,⟨Z1819,Z5458,Z1819,Z1819⟩,⟨(R u56 Z2810 56),Z6889,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z657,(R Z3980 u8 8),Z7555,Z657⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4803 u8 8) u100 100),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2154 108),(R (R Z6052 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2977 121),Z6998,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z761,Z4158,Z7655,Z761⟩,⟨Z1489,Z5072,Z1489,Z1489⟩,⟨Z2376,Z6312,Z2376,Z2376⟩,⟨Z3219,Z7108,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3515,Z7367,(R u1 Z104 1)⟩,⟨(R u91 Z964 91),Z4466,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1622,Z5257,Z1622,Z1622⟩,⟨(R u116 Z2621 116),(R Z6567 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z403 u104 104),Z3752,Z7476,(R Z403 u104 104)⟩,⟨Z1158,Z4668,Z1158,Z1158⟩,⟨(R u101 Z1901 101),Z5506,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2862 56),Z6927,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z681,(R Z4022 u8 8),(R (R (R Z7577 u21 21) u85 85) u128 128),Z681⟩,⟨(R u27 Z1363 27),(R Z4838 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2253 108),(R Z6098 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7028,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z784,Z4200,Z7694,Z784⟩,⟨Z1511,(R Z5092 u100 100),Z1511,Z1511⟩,⟨Z2409,(R Z6372 u104 104),Z2409,Z2409⟩,⟨Z3271,Z7135,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3589,(R Z7396 u128 128),(R u68 Z181 68)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4520,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R Z1656 u128 128),Z5337,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2700,(R Z6599 u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u10 Z484 10),Z3823,(R (R Z7498 u21 21) u85 85),(R u10 Z484 10)⟩,⟨(R Z1200 u85 85),Z4732,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1969 37),Z5607,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2927 57),Z6949,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z707,Z4080,(R (R (R Z7597 u21 21) u85 85) u104 104),Z707⟩,⟨(R u91 Z1389 91),(R Z4869 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),Z6160,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3142 121),(R Z7067 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z815,Z4286,Z7757,Z815⟩,⟨Z1528,Z5114,Z1528,Z1528⟩,⟨Z2439,(R (R Z6416 u21 21) u85 85),Z2439,Z2439⟩,⟨Z3321,(R Z7171 u128 128),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,(R (R Z7323 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z892,Z4366,(R Z7796 u128 128),Z892⟩,⟨Z1548,Z5159,Z1548,Z1548⟩,⟨Z2551,Z6460,Z2551,Z2551⟩⟩,⟨⟨Z287,Z3644,(R (R (R Z7422 u21 21) u85 85) u128 128),Z287⟩,⟨Z1110,(R Z4572 u100 100),Z1110,Z1110⟩,⟨Z1763,(R Z5433 u100 100),Z1763,Z1763⟩,⟨Z2784,(R Z6688 u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u68 Z608 68),Z3874,Z7529,(R u68 Z608 68)⟩,⟨Z1248,(R Z4773 u8 8),Z1248,Z1248⟩,⟨(R u121 Z2106 121),Z5816,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2948 57),(R Z6974 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z744,Z4130,(R (R (R Z7632 u21 21) u85 85) u128 128),Z744⟩,⟨(R u91 Z1426 91),Z4955,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2351 u38 38),Z6282,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3194,Z7093,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3470,Z7344,(R u10 (R u1 Z44 1) 10)⟩,⟨Z927,(R Z4430 u100 100),Z7846,Z927⟩,⟨(R u91 Z1586 91),Z5192,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2581 116),Z6534,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z350,Z3718,Z7448,Z350⟩,⟨Z1138,Z4618,Z1138,Z1138⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5471 u100 100),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2816 56),Z6895,(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨Z669,(R Z3990 u8 8),(R Z7560 u128 128),Z669⟩,⟨(R u10 Z1321 10),(R Z4810 u8 8),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2170,Z6062,Z2170,Z2170⟩,⟨(R u121 Z2981 121),Z7006,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z768,Z4168,(R Z7662 u104 104),Z768⟩,⟨(R Z1499 u85 85),(R Z5078 u100 100),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2380,Z6338,Z2380,Z2380⟩,⟨Z3252,Z7113,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3539,(R Z7372 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z973 91),Z4484,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1629,Z5300,Z1629,Z1629⟩,⟨Z2639,(R Z6571 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z443 65),Z3775,Z7481,(R u65 Z443 65)⟩,⟨Z1180,Z4684,Z1180,Z1180⟩,⟨(R u101 Z1936 101),Z5535,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2869 56),(R (R Z6933 u21 21) u85 85),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z685,(R Z4038 u8 8),(R (R Z7582 u21 21) u85 85),Z685⟩,⟨(R u27 Z1369 27),(R Z4847 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2261 108),Z6113,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7035 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z799 u8 8),Z4226,Z7721,(R Z799 u8 8)⟩,⟨Z1515,Z5096,Z1515,Z1515⟩,⟨Z2424,Z6392,Z2424,Z2424⟩,⟨(R u56 Z3275 56),Z7142,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3599,Z7401,(R (R u68 Z190 68) u100 100)⟩,⟨(R u116 Z1022 116),Z4528,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5361,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2712 37),(R Z6610 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3830,Z7503,(R u27 Z522 27)⟩,⟨Z1206,(R Z4753 u8 8),Z1206,Z1206⟩,⟨(R u37 Z1973 37),Z5706,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2932 121),Z6956,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z717,Z4090,(R (R Z7603 u21 21) u85 85),Z717⟩,⟨(R u91 Z1393 91),(R Z4876 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),Z6236,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3150 121),Z7071,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z819,Z4304,Z7766,Z819⟩,⟨Z1532,Z5120,Z1532,Z1532⟩,⟨Z2449,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2449,Z2449⟩,⟨Z3341,Z7296,Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34460 ok34460)
