import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s20266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213658980392) (lf 57349) (lf 57349)) (node (lf 12416524453) (lf 9372080998813587701818) (lf 12416524453) (lf 12416524453)) (lf 15906480269) (lf 8389566565)) (node (node (lf 13490266249) (lf 1144024269602144328) (lf 13490266249) (lf 13490266249)) (node (lf 11216124835161333661736) (lf 103363488743436) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 14295834777) (lf 139654889996480)) (node (node (lf 7822230218758660702340) (lf 774704905868115996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738222026805) (lf 1441840) (lf 35738222026805) (lf 35738222026805)) (lf 15369789605) (lf 3342661)) (node (node (lf 855771350710796430) (lf 9372080983420424912926) (lf 855771350710796430) (lf 855771350710796430)) (lf 1441187619047702576) (lf 9298226494919463764140) (lf 3473789))) (node (node (node (lf 1335443) (lf 1135014320024813612) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 1035944470581657684) (lf 103915728511141) (lf 103915728511141)) (lf 14966972559) (lf 8523849851)) (node (node (lf 1171471) (lf 1080989267981631588) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136868) (lf 129751768203276) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 14698569883) (lf 3293453)) (node (node (lf 10330428896601853558792) (lf 8412553052910864777244) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570810925) (lf 129755526299716) (lf 68723570810925) (lf 68723570810925)) (lf 16040911075) (lf 3424599)) (node (node (lf 88255274414894044026257412) (lf 9298059825442386935848) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1459221259681832964) (lf 140203773452463) (lf 954870333587488792))) (node (node (node (lf 13221568645) (lf 1026927929504596020) (lf 13221568645) (lf 13221568645)) (node (lf 26941189316623) (lf 7231754255613330292744) (lf 26941189316623) (lf 26941189316623)) (lf 5839167571) (lf 16980598973)) (node (node (lf 14026907785) (lf 6198817663272125448220) (lf 14026907785) (lf 14026907785)) (node (lf 1515687) (lf 6493947549655459119124) (lf 1515687) (lf 1515687)) (lf 53332690001951) (lf 3309861)) (node (node (lf 8043618172539944263818) (lf 9298113862040845713436) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103915996946589) (lf 103365904662576) (lf 103915996946589) (lf 103915996946589)) (lf 126459139653800) (lf 3424615)) (node (node (lf 1368103) (lf 8265096202707324796972) (lf 1368103) (lf 1368103)) (lf 14027399365) (lf 1657386792527724592) (lf 954848892238331932))) (node (node (node (lf 10134560903) (lf 963877535526600768) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715618958) (lf 6936714436824497684488) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16443416725) (lf 140204578824415)) (node (node (lf 1220629) (lf 7379454319987958022172) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 122055723565076) (lf 12416622761) (lf 12416622761)) (lf 15101321425) (lf 3424567)) (node (node (lf 846763051944411276) (lf 1035913684256079900) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 8707746005082144538672) (lf 4228243487) (lf 4228243487)) (lf 68727060930661) (lf 3506547)) (node (node (lf 26940786647049) (lf 9298194936729743179822) (lf 26940786647049) (lf 26940786647049)) (lf 1679499) (lf 16174948529) (lf 878307491057238046)))) (node (node (node (node (lf 1106053) (lf 878300894926897196) (lf 1106053) (lf 1106053)) (node (lf 12416524425) (lf 8486403099391829803072) (lf 12416524425) (lf 12416524425)) (lf 7449747535) (lf 7852433461)) (node (node (lf 221195) (lf 116561319755860) (lf 221195) (lf 221195)) (node (lf 132504104607919) (lf 129751768203276) (lf 132504104607919) (lf 132504104607919)) (lf 117661972889752) (lf 3252619)) (node (node (lf 5838675991) (lf 7084333436405832597532) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504365) (lf 1818718) (lf 33539064504365) (lf 33539064504365)) (lf 15906676933) (lf 3342663)) (node (node (lf 999903581552427150) (lf 7822194198753371848744) (lf 999903581552427150) (lf 999903581552427150)) (lf 12953575613) (lf 62129856929839) (lf 3408255))) (node (node (node (lf 872488965) (lf 954870335063883822) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 1135023662652391508) (lf 130304007577741) (lf 130304007577741)) (lf 12396716473473078771784) (lf 17114833147)) (node (node (lf 9961593105864873598986) (lf 1080990367493259366) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 101716973625493) (lf 1163278) (lf 101716973625493) (lf 101716973625493)) (lf 6107602973) (lf 3244303)) (node (node (lf 101715094446217) (lf 9371783744745506291740) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557187757) (lf 129757271130206) (lf 106115557187757) (lf 106115557187757)) (lf 15504023753) (lf 3195229)) (node (node (lf 99517413531813) (lf 9371900844932887904296) (lf 99517413531813) (lf 99517413531813)) (lf 8412634141899923931268) (lf 8855513644349823500462) (lf 756690508633669660))) (node (node (node (lf 11074183301) (lf 1144021519816441908) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567662002214) (lf 81372987424776) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 14295916691) (lf 16980484285)) (node (node (lf 114358739894408) (lf 7822131141761518780444) (lf 114358739894408) (lf 114358739894408)) (node (lf 1368215) (lf 90169885884436) (lf 1368215) (lf 1368215)) (lf 105785658228184424664121374) (lf 3506473)) (node (node (lf 1946378261) (lf 9371909845535072895004) (lf 1946378261) (lf 1946378261)) (node (lf 7084401006900703232156) (lf 130853695766576) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 7449976939) (lf 3178861)) (node (node (lf 11342766243) (lf 9298167914032467279916) (lf 11342766243) (lf 11342766243)) (lf 13490495625) (lf 1974511) (lf 1008913529384468508))) (node (node (node (lf 747680011046158471) (lf 107215269593152) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 35737416622125) (lf 122054918258696) (lf 35737416622125) (lf 35737416622125)) (lf 1540282755446358038) (lf 17114833137)) (node (node (lf 46732801187861) (lf 8412471988117571960860) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416524441) (lf 103364428267546) (lf 12416524441) (lf 12416524441)) (lf 7181492323) (lf 3440955)) (node (node (lf 846763051944411276) (lf 9372026939125384740892) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 8707863116264642429008) (lf 12953575599) (lf 12953575599)) (lf 13429788193594314408036) (lf 3408249)) (node (node (lf 10920688686960707141640) (lf 7379562419573154644020) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1695883) (lf 2056437) (lf 1026927928028200990)))) (node (node (node (node (lf 1597573) (lf 900827139401121836) (lf 1597573) (lf 1597573)) (node (lf 59926672416805) (lf 8265096218100487585864) (lf 59926672416805) (lf 59926672416805)) (lf 647183) (lf 16980549813)) (node (node (lf 1155085) (lf 1026938375871692886) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 8191093036038052151308) (lf 12953460909) (lf 12953460909)) (lf 778331) (lf 3178761)) (node (node (lf 14429659287) (lf 8264925057125391384604) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860077) (lf 114361021104176) (lf 68723570860077) (lf 68723570860077)) (lf 15369543845) (lf 3178833)) (node (node (lf 15235080355) (lf 9297942731852075089960) (lf 15235080355) (lf 15235080355)) (lf 12953526449) (lf 61030076833839) (lf 3539327))) (node (node (node (lf 2483134469) (lf 107214061633582) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884109) (lf 1135030259722158176) (lf 130304812884109) (lf 130304812884109)) (lf 1513271053890756680) (lf 16846250171)) (node (node (lf 7600842271574514024582) (lf 1135039060579942512) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 846777897163456660) (lf 122055320911886) (lf 846777897163456660) (lf 846777897163456660)) (lf 8389304349) (lf 3375385)) (node (node (lf 828746454143238280) (lf 8265042150715703230492) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139100906021037) (lf 103365099356196) (lf 139100906021037) (lf 139100906021037)) (lf 15503794345) (lf 3277151)) (node (node (lf 125905692565637) (lf 7084333445201925619756) (lf 125905692565637) (lf 125905692565637)) (lf 1468229558850879494) (lf 1974385) (lf 783712106397941788))) (node (node (node (lf 1006706695) (lf 963877535123947578) (lf 1006706695) (lf 1006706695)) (node (lf 131404458762415) (lf 96766150443016) (lf 131404458762415) (lf 131404458762415)) (lf 5704933445) (lf 1720444884832075870)) (node (node (lf 114361021595784) (lf 8855148809891132719132) (lf 114361021595784) (lf 114361021595784)) (node (lf 8120639541) (lf 107762072190996) (lf 8120639541) (lf 8120639541)) (lf 8265145767599913156766) (lf 3211569)) (node (node (lf 33537050976269) (lf 1008892086491807772) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 129754989428796) (lf 1564735) (lf 1564735)) (lf 16040960235) (lf 3342701)) (node (node (lf 11745419427) (lf 7379562416274619760686) (lf 11745419427) (lf 11745419427)) (lf 745551) (lf 16175194289) (lf 1080971123422527516))) (node (node (node (lf 9740205152083657170950) (lf 954873085252239432) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 62126769446959) (lf 5682263784414951669772) (lf 62126769446959) (lf 62126769446959)) (lf 15101255893) (lf 17114734785)) (node (node (lf 117108525670547) (lf 9371702679952213475356) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414197357364863002) (lf 1343524) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 8634112179769926238370) (lf 3408193)) (node (node (lf 52228882915343) (lf 7379454321087469649950) (lf 52228882915343) (lf 52228882915343)) (lf 12819325087) (lf 13429788193594314358828) (lf 3506553)) (node (node (lf 92919941079177) (lf 8855337977568157040698) (lf 92919941079177) (lf 92919941079177)) (lf 1794187) (lf 2056403) (lf 878300894658461736)))) (node (node (node (node (lf 1597575) (lf 1026927928967725100) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 1080973869785677896) (lf 33538124849165) (lf 33538124849165)) (lf 14966989007) (lf 25233924212)) (node (node (lf 9887652997285959254020) (lf 1026943873429831776) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8855301943827497320616) (lf 103363488743436) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 6376087579) (lf 3178765)) (node (node (lf 14429642887) (lf 9297942725255005323292) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311925) (lf 129754989428796) (lf 68723839311925) (lf 68723839311925)) (lf 9003074083391570215076) (lf 3293521)) (node (node (lf 55528357437477) (lf 9297996775047603634216) (lf 55528357437477) (lf 55528357437477)) (lf 1859779) (lf 132507192058031) (lf 878300893584719896))) (node (node (node (lf 4630814725) (lf 900827139937992756) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877965025420) (lf 9372081028500401651824) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 15101206729) (lf 8389566525)) (node (node (lf 11879440521) (lf 1144052853146370172) (lf 11879440521) (lf 11879440521)) (node (lf 1098981675319459988) (lf 8781442890692871716878) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1567320846488993820) (lf 3195163)) (node (node (lf 102815008792731) (lf 8265096193911231774748) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472885) (lf 8707655926492527198244) (lf 139101174472885) (lf 139101174472885)) (lf 16174882985) (lf 3457381)) (node (node (lf 8412490009117514285188) (lf 9297996777246626889772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4899512329) (lf 62129722499121) (lf 878304192388087836))) (node (node (node (lf 1543626759) (lf 1135014320964337722) (lf 1543626759) (lf 1543626759)) (node (lf 855780697969049742) (lf 122054918258696) (lf 855780697969049742) (lf 855780697969049742)) (lf 14295916693) (lf 17114816751)) (node (node (lf 14161191059) (lf 6346436651858344083484) (lf 14161191059) (lf 14161191059)) (node (lf 3825541145) (lf 130851816718356) (lf 3825541145) (lf 3825541145)) (lf 1843297) (lf 3375413)) (node (node (lf 86322065875085) (lf 8855464061865049227292) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523358271) (lf 122059750096976) (lf 8523358271) (lf 8523358271)) (lf 16846282987) (lf 3457393)) (node (node (lf 15503515783) (lf 8265096203806836424750) (lf 15503515783) (lf 15503515783)) (lf 1695949) (lf 16175177937) (lf 1135014318951071772))) (node (node (node (lf 10268778629) (lf 1035937878545055816) (lf 10268778629) (lf 10268778629)) (node (lf 62126769446953) (lf 6936669403027247153164) (lf 62126769446953) (lf 62126769446953)) (lf 15101255833) (lf 16980385985)) (node (node (lf 117110136316053) (lf 8264916049926136627228) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004373065261210) (lf 114360215797796) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 59930162274341) (lf 3178821)) (node (node (lf 105014032031887) (lf 8855392005370522796062) (lf 105014032031887) (lf 105014032031887)) (lf 17114325151) (lf 9298240007368016167116) (lf 3375485)) (node (node (lf 101716705222821) (lf 9298113878533520130106) (lf 101716705222821) (lf 101716705222821)) (lf 15906513101) (lf 8389599349) (lf 954870334661230632))))) (node (node (node (node (node (lf 90119) (lf 1135014319756378152) (lf 90119) (lf 90119)) (node (lf 11342749833) (lf 7822320312737077985344) (lf 11342749833) (lf 11342749833)) (lf 1062963875027648652) (lf 8389566549)) (node (node (lf 7379454317793297612932) (lf 1008922877850550356) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702701) (lf 107761535320076) (lf 11879702701) (lf 11879702701)) (lf 15101141145) (lf 1144052859925168320)) (node (node (lf 7822230220957683957892) (lf 9297933718055750565916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738222026797) (lf 1540156) (lf 35738222026797) (lf 35738222026797)) (lf 130307497681093) (lf 3162439)) (node (node (lf 999886538786652302) (lf 6420241649148895789096) (lf 999886538786652302) (lf 999886538786652302)) (lf 1441187619047669808) (lf 9298240007367613317292) (lf 3539325))) (node (node (node (lf 1597587) (lf 1144021519279570988) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 1080980466855444564) (lf 97318390243469) (lf 97318390243469)) (lf 16040714383) (lf 8389615675)) (node (node (lf 9961448981879698046982) (lf 125357412778084) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11363716799950966136852) (lf 8707655913298387664908) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 16846119067) (lf 3326221)) (node (node (lf 84122774184073) (lf 8855274910680699322396) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570810909) (lf 130855037943876) (lf 68723570810909) (lf 68723570810909)) (lf 16040911015) (lf 3473751)) (node (node (lf 99517413499043) (lf 8265096200508301541416) (lf 99517413499043) (lf 99517413499043)) (lf 1459221260487139332) (lf 140203773255855) (lf 1080971123154092056))) (node (node (node (lf 10000375941) (lf 1080971125033140276) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 7674476113383164837896) (lf 61026184060943) (lf 61026184060943)) (lf 6107619411) (lf 139105067180221)) (node (node (lf 14027202701) (lf 6346391615862070296604) (lf 14027202701) (lf 14027202701)) (node (lf 1515671) (lf 6936669407425293664276) (lf 1515671) (lf 1515671)) (lf 69825498701855) (lf 3375401)) (node (node (lf 8043618171440365453450) (lf 9371900838335818137628) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971885) (lf 107763951239216) (lf 139100905971885) (lf 139100905971885)) (lf 131956832010408) (lf 3457383)) (node (node (lf 3154452519) (lf 954857687056285740) (lf 3154452519) (lf 3154452519)) (lf 114912455598217) (lf 16175194349) (lf 954870333855924252))) (node (node (node (lf 11208302727) (lf 1026927930309902400) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 8191093033839028895752) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1098995421161226388) (lf 140204578824383)) (node (node (lf 29139004497941) (lf 7822176177757792567324) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 129752305074196) (lf 12416622745) (lf 12416622745)) (lf 1843409) (lf 3522871)) (node (node (lf 86321998758028) (lf 9298194926834138529820) (lf 86321998758028) (lf 86321998758028)) (node (lf 8523341871) (lf 8781532981377116962864) (lf 8523341871) (lf 8523341871)) (lf 62129722662957) (lf 3228021)) (node (node (lf 31338833158153) (lf 1135002771931463726) (lf 31338833158153) (lf 31338833158153)) (lf 1695939) (lf 1007715) (lf 900827138461597726)))) (node (node (node (node (lf 1138821) (lf 837764098019508268) (lf 1138821) (lf 1138821)) (node (lf 6789194545579406164104) (lf 8855337980866691924032) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5436465167) (lf 112434676557187076642734132)) (node (node (lf 1155211) (lf 1135023663659057236) (lf 1155211) (lf 1155211)) (node (lf 16174686383) (lf 130851279847436) (lf 16174686383) (lf 16174686383)) (lf 123159665246360) (lf 3514795)) (node (node (lf 5838725143) (lf 7379481341585722294300) (lf 5838725143) (lf 5838725143)) (node (lf 33539064504349) (lf 1933420) (lf 33539064504349) (lf 33539064504349)) (lf 15906676901) (lf 3162443)) (node (node (lf 1335331) (lf 8855211866882985787432) (lf 1335331) (lf 1335331)) (lf 12953575601) (lf 69826572574823) (lf 3441023))) (node (node (node (lf 2483101701) (lf 1008913530592428078) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 1144030862041350228) (lf 103915460010125) (lf 103915460010125)) (lf 1513262256791076936) (lf 16980599019)) (node (node (lf 10671480967) (lf 126456924405862) (lf 10671480967) (lf 10671480967)) (node (lf 103915996881045) (lf 96766553096206) (lf 103915996881045) (lf 103915996881045)) (lf 8389402709) (lf 3326223)) (node (node (lf 10268876937) (lf 7379562406379015110684) (lf 10268876937) (lf 10268876937)) (node (lf 106115557187741) (lf 130856782774366) (lf 106115557187741) (lf 106115557187741)) (lf 15504023721) (lf 3277149)) (node (node (lf 125905692598437) (lf 9298167911833444024360) (lf 125905692598437) (lf 125905692598437)) (lf 8412670170696942895236) (lf 9372026984762365821102) (lf 878294296783290396))) (node (node (node (lf 13221666949) (lf 878307492936286266) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 84671522357256) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14430134419) (lf 139104664527037)) (node (node (lf 936845489046913160) (lf 7895918118056491204636) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 104465954029718) (lf 1212436) (lf 104465954029718) (lf 104465954029718)) (lf 140202833862815) (lf 3359023)) (node (node (lf 33537051025421) (lf 8412724189696705167388) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401697964) (lf 107764756545596) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8255283307) (lf 3195245)) (node (node (lf 11745435815) (lf 9372080991117006307372) (lf 11745435815) (lf 11745435815)) (lf 1712329) (lf 16175194321) (lf 1026927927893983260))) (node (node (node (lf 1122313) (lf 1135014321366990912) (lf 1122313) (lf 1122313)) (node (lf 62125695688749) (lf 129751499767816) (lf 62125695688749) (lf 62125695688749)) (lf 14967038163) (lf 17114833121)) (node (node (lf 83418980840616371454885892) (lf 8855193845887406506012) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 864792845361676440) (lf 107762474844186) (lf 864792845361676440) (lf 864792845361676440)) (lf 15504023779) (lf 3522875)) (node (node (lf 103364630315148) (lf 1134992876326813724) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953575583) (lf 8781650092559614853200) (lf 12953575583) (lf 12953575583)) (lf 13429734148749317144620) (lf 3424633)) (node (node (lf 10920724715757726105608) (lf 8412580087702768582708) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1794243) (lf 2007267) (lf 1144021518340046878)))) (node (node (node (node (lf 1138823) (lf 954857688331354156) (lf 1138823) (lf 1138823)) (node (lf 33538393350157) (lf 9298113886230101524552) (lf 33538393350157) (lf 33538393350157)) (lf 7449862223) (lf 16443547861)) (node (node (lf 1206980094170578948) (lf 117660831383638) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16174686381) (lf 8707601870102859120652) (lf 16174686381) (lf 16174686381)) (lf 745555) (lf 3211529)) (node (node (lf 10671546515) (lf 8412499009715336232988) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860061) (lf 122057602613296) (lf 68723570860061) (lf 68723570860061)) (lf 134706081079493) (lf 3211601)) (node (node (lf 124255955353763) (lf 7084360464600666636328) (lf 124255955353763) (lf 124255955353763)) (lf 869299194305118384) (lf 69826438324271) (lf 109964249595915))) (node (node (node (lf 4630618117) (lf 1135014320159031342) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580074636) (lf 1135033558257041510) (lf 846773498580074636) (lf 846773498580074636)) (lf 14027432137) (lf 9372081034554964132026)) (node (node (lf 9597722761) (lf 1144046259834699888) (lf 9597722761) (lf 9597722761)) (node (lf 1098981675520925860) (lf 129751902421006) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1567305452923551772) (lf 3490073)) (node (node (lf 1269787) (lf 8855337961075482624028) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 107763145932836) (lf 139100906021021) (lf 139100906021021)) (lf 16175112393) (lf 3318163)) (node (node (lf 125906229436549) (lf 7379481350381815316524) (lf 125906229436549) (lf 125906229436549)) (lf 1468229559387799558) (lf 62129856946257) (lf 878297595318222876))) (node (node (node (lf 1543577607) (lf 1008913531397734458) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221903) (lf 103363220307976) (lf 131403519221903) (lf 131403519221903)) (lf 7852433477) (lf 1720444884832075838)) (node (node (lf 1812111379) (lf 711654511084814364) (lf 1812111379) (lf 1812111379)) (node (lf 4362543145) (lf 114359142055956) (lf 4362543145) (lf 4362543145)) (lf 9371954918371161194654) (lf 3244337)) (node (node (lf 1946329101) (lf 9298167905236374257692) (lf 1946329101) (lf 1946329101)) (node (lf 4362592315) (lf 114362363281476) (lf 4362592315) (lf 4362592315)) (lf 15906726115) (lf 3162479)) (node (node (lf 15503515811) (lf 8412616113201252728878) (lf 15503515811) (lf 15503515811)) (lf 876623) (lf 1974509) (lf 85771236081692))) (node (node (node (lf 9740205152083657170948) (lf 963880284506996808) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 35737416605737) (lf 81373255860236) (lf 35737416605737) (lf 35737416605737)) (lf 14430150857) (lf 17114603713)) (node (node (lf 99516339658901) (lf 6420241642551826022428) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001394393243) (lf 96768029491236) (lf 138001394393243) (lf 138001394393243)) (lf 1876069) (lf 3440961)) (node (node (lf 10551960982613777399830) (lf 9297942726354516951070) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 17114325179) (lf 132507057823917) (lf 3539321)) (node (node (lf 11342766245) (lf 9298059835337991585850) (lf 11342766245) (lf 11342766245)) (lf 1925259) (lf 1859795) (lf 878304193193394216)))) (node (node (node (node (lf 1204363) (lf 1080971124496269356) (lf 1204363) (lf 1204363)) (node (lf 59927477723173) (lf 9298239987019668127816) (lf 59927477723173) (lf 59927477723173)) (lf 16040730831) (lf 206716307144760)) (node (node (lf 11611119757) (lf 123158389522528) (lf 11611119757) (lf 11611119757)) (node (lf 1482805) (lf 107761535320076) (lf 1482805) (lf 1482805)) (lf 14967070931) (lf 3195149)) (node (node (lf 7895918115861830975622) (lf 9371729701549977747484) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738221912093) (lf 130854501072956) (lf 35738221912093) (lf 35738221912093)) (lf 1892455) (lf 3342673)) (node (node (lf 55528894308389) (lf 7379562412976084877352) (lf 55528894308389) (lf 55528894308389)) (lf 1613893) (lf 140203907735727) (lf 878304192119652376))) (node (node (node (lf 9463472261) (lf 954870335466537012) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763625100) (lf 1144052852273938552) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 16174948553) (lf 8389500989)) (node (node (lf 14026924169) (lf 1144052856904466556) (lf 14026924169) (lf 14026924169)) (node (lf 516153) (lf 8707800029585975410702) (lf 516153) (lf 516153)) (lf 1826911) (lf 3326235)) (node (node (lf 102815008776339) (lf 8412670146501176623132) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557073053) (lf 8191291207615796346916) (lf 106115557073053) (lf 106115557073053)) (lf 131956832239816) (lf 3539301)) (node (node (lf 8412526037914533249156) (lf 7379562415175108132908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5436416009) (lf 1657386792662171728) (lf 878307490923020316))) (node (node (node (lf 2617368583) (lf 1144021520219095098) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176731410598) (lf 129751499767816) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 117112149942421) (lf 17114816735)) (node (node (lf 10403111059) (lf 6420223628153316507676) (lf 10403111059) (lf 10403111059)) (node (lf 8120639529) (lf 6936714443421567451156) (lf 8120639529) (lf 8120639529)) (lf 6510338129) (lf 3391797)) (node (node (lf 103914386186389) (lf 1026906485001322524) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228341807) (lf 129757271130206) (lf 4228341807) (lf 4228341807)) (lf 1941613) (lf 3482023)) (node (node (lf 8486285992611741450374) (lf 954858786567913518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1679555) (lf 16175177905) (lf 1144021518205829148))) (node (node (node (lf 110511187370117) (lf 1080973874818842696) (lf 110511187370117) (lf 110511187370117)) (node (lf 11215908654132681343016) (lf 90169349013516) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 14430052505) (lf 16175079617)) (node (node (lf 117110136348821) (lf 8412490002516081475612) (lf 117110136348821) (lf 117110136348821)) (node (lf 137451571470490) (lf 122056797306916) (lf 137451571470490) (lf 137451571470490)) (lf 13134604257418382426148) (lf 3195205)) (node (node (lf 122606218076303) (lf 9298113863140357341214) (lf 122606218076303) (lf 122606218076303)) (lf 1581121) (lf 9298240007368016167084) (lf 3391869)) (node (node (lf 97318121808009) (lf 9298194943326812946490) (lf 97318121808009) (lf 97318121808009)) (lf 14027432077) (lf 8121131109) (lf 1008913530189774888))))) (node (node (node (node (node (lf 155655) (lf 1144021519011135528) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 8265042170506912530496) (lf 12416589993) (lf 12416589993)) (lf 663631) (lf 8389566517)) (node (node (lf 106507) (lf 1026937276360065108) (lf 106507) (lf 106507)) (node (lf 11879702697) (lf 114358605185036) (lf 11879702697) (lf 11879702697)) (lf 123159665344712) (lf 139654084690112)) (node (node (lf 1237015) (lf 9371720694350722990108) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 1605700) (lf 35738222026781) (lf 35738222026781)) (lf 125909316706469) (lf 3211591)) (node (node (lf 999903581552459926) (lf 7084324435803647606824) (lf 999903581552459926) (lf 999903581552459926)) (lf 1441187618913452080) (lf 1957999) (lf 3359103))) (node (node (node (lf 1597603) (lf 878307492130979886) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 9298239993616737894484) (lf 130304007577765) (lf 130304007577765)) (lf 1712209) (lf 8523833435)) (node (node (lf 9961593097067773902854) (lf 1135032463510175844) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11363716797751741415444) (lf 81373390077966) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 6510305365) (lf 3162383)) (node (node (lf 10268893333) (lf 837755300651417628) (lf 10268893333) (lf 10268893333)) (node (lf 68723570745373) (lf 122059750096976) (lf 68723570745373) (lf 68723570745373)) (lf 130857387704486) (lf 3490135)) (node (node (lf 125905692565667) (lf 8486457129393218813992) (lf 125905692565667) (lf 125905692565667)) (lf 8412670172896167502018) (lf 9372026984762366017742) (lf 107212585238552))) (node (node (node (lf 11074117765) (lf 107214464286772) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 78074452492296) (lf 61026049777679) (lf 61026049777679)) (lf 14430150867) (lf 16980549869)) (node (node (lf 14027202697) (lf 6420178592157042720796) (lf 14027202697) (lf 14027202697)) (node (lf 1564839) (lf 7674539170375017906196) (lf 1564839) (lf 1564839)) (lf 69825364451359) (lf 3424553)) (node (node (lf 8043618172539877081226) (lf 8265105201110486532124) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905971869) (lf 114361021104176) (lf 139100905971869) (lf 139100905971869)) (lf 131956697792680) (lf 3506535)) (node (node (lf 6912548903) (lf 9298113870836938735660) (lf 6912548903) (lf 6912548903)) (lf 1646789) (lf 16175194349) (lf 963877533110681628))) (node (node (node (lf 10134610055) (lf 1035935129564659776) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 8707601867903835865096) (lf 1450033) (lf 1450033)) (lf 1761367) (lf 140203773386943)) (node (node (lf 46731190542357) (lf 7895963154052764991516) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526441) (lf 8781496937186935144468) (lf 12953526441) (lf 12953526441)) (lf 1859683) (lf 3359035)) (node (node (lf 103364630364308) (lf 1080949680529866780) (lf 103364630364308) (lf 103364630364308)) (node (lf 8523341855) (lf 8707800048277673082928) (lf 8523341855) (lf 8523341855)) (lf 68727060930605) (lf 3252619)) (node (node (lf 31339370061833) (lf 9372080992216517935150) (lf 31339370061833) (lf 31339370061833)) (lf 1794255) (lf 811091) (lf 963877533244899358)))) (node (node (node (node (lf 1204357) (lf 878304193461829676) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 900825486644019264) (lf 1417261) (lf 1417261)) (lf 778319) (lf 16980549861)) (node (node (lf 1171595) (lf 1135023667417153620) (lf 1171595) (lf 1171595)) (node (lf 106114751766697) (lf 90169349013516) (lf 106114751766697) (lf 106114751766697)) (lf 123159531028632) (lf 3547567)) (node (node (lf 10268893331) (lf 7822203199355556839452) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860085) (lf 1949806) (lf 68723570860085) (lf 68723570860085)) (lf 16443547845) (lf 3195211)) (node (node (lf 11208532131) (lf 7379481348182792060968) (lf 11208532131) (lf 11208532131)) (lf 106115557171377) (lf 62129856897071) (lf 3473791))) (node (node (node (lf 4630585349) (lf 1026927929101942830) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 9372081013107238862932) (lf 130304812884133) (lf 130304812884133)) (lf 1513271052884099144) (lf 16980598971)) (node (node (lf 11745222791) (lf 1135033563021803622) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460757) (lf 103363622961166) (lf 134702859460757) (lf 134702859460757)) (lf 6510256157) (lf 3277077)) (node (node (lf 12416393365) (lf 8855301932278463594524) (lf 12416393365) (lf 12416393365)) (node (lf 139101174472891) (lf 130857722298476) (lf 139101174472891) (lf 139101174472891)) (lf 16175128777) (lf 3293533)) (node (node (lf 125906229469349) (lf 9298194933431208296488) (lf 125906229469349) (lf 125906229469349)) (lf 8412670172895966150788) (lf 9372026984762097385646) (lf 774704907143184412))) (node (node (node (lf 13221798021) (lf 900827140340645946) (lf 13221798021) (lf 13221798021)) (node (lf 97318524477583) (lf 90169080578056) (lf 97318524477583) (lf 97318524477583)) (lf 8043744303020015894674) (lf 1139548161054703804)) (node (node (lf 114361021612172) (lf 8264852999531353325596) (lf 114361021612172) (lf 114361021612172)) (node (lf 4362543157) (lf 96766955749396) (lf 4362543157) (lf 4362543157)) (lf 140202699579551) (lf 3457327)) (node (node (lf 1946378253) (lf 8486511165991677591580) (lf 1946378253) (lf 1946378253)) (node (lf 9298023808194401697948) (lf 114361826410556) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 7449960547) (lf 3244397)) (node (node (lf 11342766215) (lf 7379508373079091216430) (lf 11342766215) (lf 11342766215)) (lf 14027399305) (lf 16175194289) (lf 1035935127148740636))) (node (node (node (lf 9740205143286557491204) (lf 1144021520621748288) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737416622121) (lf 8781442887394336833544) (lf 35737416622121) (lf 35737416622121)) (lf 14967038103) (lf 17114833089)) (node (node (lf 83418980840616371656237060) (lf 756690507358601244) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1414197357364871227) (lf 114359544709146) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 15369789603) (lf 3350935)) (node (node (lf 1302559) (lf 1144000075715772444) (lf 1302559) (lf 1302559)) (lf 17114341567) (lf 13429788193594314407980) (lf 3449251)) (node (node (lf 10920724719606218145800) (lf 8855337974269622157364) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1925315) (lf 2007251) (lf 878296496611885096)))) (node (node (node (node (lf 1204359) (lf 954870334929666092) (lf 1204359) (lf 1204359)) (node (lf 59927477755949) (lf 8855446071655795523656) (lf 59927477755949) (lf 59927477755949)) (lf 6375989263) (lf 16443547829)) (node (node (lf 1206988890263601156) (lf 1135024766928781398) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12953460905) (lf 8781388846397831544844) (lf 12953460905) (lf 12953460905)) (lf 1007707) (lf 3227913)) (node (node (lf 14429642899) (lf 8855220867485170778140) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977645) (lf 129754184122416) (lf 35738221977645) (lf 35738221977645)) (lf 130307497435301) (lf 3244369)) (node (node (lf 1351717) (lf 7379535391378320605224) (lf 1351717) (lf 1351717)) (lf 1614019) (lf 69826438291503) (lf 878287699444989976))) (node (node (node (lf 2483200005) (lf 878304193998700596) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877965025444) (lf 9372081023002843512934) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 15101206733) (lf 2072701)) (node (node (lf 11879440525) (lf 138551552344184) (lf 11879440525) (lf 11879440525)) (node (lf 1098981675520925844) (lf 130851414065166) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 1567320846489042972) (lf 3522841)) (node (node (lf 32437673631771) (lf 900805695434719260) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557138605) (lf 114360215797796) (lf 106115557138605) (lf 106115557138605)) (lf 16175112361) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 8855220876281263800364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1646665) (lf 62129856946225) (lf 878300893853155356))) (node (node (node (lf 2617319431) (lf 107214866939962) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 107761266884616) (lf 131403384938639) (lf 131403384938639)) (lf 5704818709) (lf 1720444884831944766)) (node (node (lf 10134659219) (lf 9297870667660967264284) (lf 10134659219) (lf 10134659219)) (node (lf 4362543129) (lf 122055723565076) (lf 4362543129) (lf 4362543129)) (lf 9371954918371161129118) (lf 3309873)) (node (node (lf 4093878293) (lf 9371954881531346681884) (lf 4093878293) (lf 4093878293)) (node (lf 4362592303) (lf 129755526299716) (lf 4362592303) (lf 4362592303)) (lf 16846266603) (lf 3285391)) (node (node (lf 11745419399) (lf 8855337970971087274030) (lf 11745419399) (lf 11745419399)) (lf 876635) (lf 16175177937) (lf 107212853674012))) (node (node (node (lf 10268778631) (lf 1008916280780783688) (lf 10268778631) (lf 10268778631)) (node (lf 62125695672361) (lf 6936642381429482881036) (lf 62125695672361) (lf 62125695672361)) (lf 14430150809) (lf 16980517089)) (node (node (lf 117108525703317) (lf 6862963500321660567580) (lf 117108525703317) (lf 117108525703317)) (node (lf 104466222637210) (lf 103365099356196) (lf 104466222637210) (lf 104466222637210)) (lf 59930162520133) (lf 3522881)) (node (node (lf 87421577519247) (lf 7379562407478526738462) (lf 87421577519247) (lf 87421577519247)) (lf 12819226783) (lf 139104396091565) (lf 3187075)) (node (node (lf 11879653543) (lf 8855392020763685584954) (lf 11879653543) (lf 11879653543)) (lf 8634058124478226382986) (lf 137455329886418) (lf 878307491728326696)))) (node (node (node (node (lf 1335435) (lf 107213927415852) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 8412724220483030745172) (lf 59926403915789) (lf 59926403915789)) (lf 14027448463) (lf 25233924152)) (node (node (lf 13758734477) (lf 1135030264486920288) (lf 13758734477) (lf 13758734477)) (node (lf 33538661720085) (lf 114358605185036) (lf 33538661720085) (lf 33538661720085)) (lf 16846151899) (lf 3244301)) (node (node (lf 1253401) (lf 7822257242551085383708) (lf 1253401) (lf 1253401)) (node (lf 68723839311917) (lf 114362363281476) (lf 68723839311917) (lf 68723839311917)) (lf 7449927779) (lf 3359063)) (node (node (lf 55528894341157) (lf 8265042157312772997160) (lf 55528894341157) (lf 55528894341157)) (lf 55531042054213) (lf 140203773485231) (lf 878307490654584856))) (node (node (node (lf 10000343173) (lf 963877534721294388) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488437388) (lf 76974940848136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16175079633) (lf 14020088513050675347516)) (node (node (lf 14027202703) (lf 7379481339386699038744) (lf 14027202703) (lf 14027202703)) (node (lf 1396149973103722518) (lf 8781713106670514438158) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 53332690034775) (lf 3440927)) (node (node (lf 6862900449933387776138) (lf 8855392004271011168284) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472877) (lf 8707863092075386617892) (lf 139101174472877) (lf 139101174472877)) (lf 131956832239784) (lf 3359079)) (node (node (lf 8412526040113556504708) (lf 8855301941074556616748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 44535120437257) (lf 1657386792662171696) (lf 900805696709787676))) (node (node (node (lf 122887) (lf 900827140743299136) (lf 122887) (lf 122887)) (node (lf 1071953480082833550) (lf 130851011411976) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 16443416773) (lf 17114718431)) (node (node (lf 14161240211) (lf 6862945485923151052828) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 8191093040436098662420) (lf 8120639513) (lf 8120639513)) (lf 15101321425) (lf 3522869)) (node (node (lf 103914386186381) (lf 9298185919634883772444) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341791) (lf 130857722298476) (lf 4228341791) (lf 4228341791)) (lf 68727060930667) (lf 3391859)) (node (node (lf 1384489) (lf 9298113871936450363438) (lf 1384489) (lf 1384489)) (lf 1794253) (lf 1974481) (lf 878296495940796446))) (node (node (node (lf 11342651529) (lf 109964249989192) (lf 11342651529) (lf 11342651529)) (node (lf 11216124826914795126824) (lf 1146892) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 15101239497) (lf 139654890127584)) (node (node (lf 6641530511650192507012) (lf 8486276978811053899804) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 137451705688218) (lf 129753378816036) (lf 137451705688218) (lf 137451705688218)) (lf 15906676963) (lf 3227973)) (node (node (lf 122606218043535) (lf 9298194927933650157598) (lf 122606218043535) (lf 122606218043535)) (lf 11806208975238779568176) (lf 8855504637150434525356) (lf 3416479)) (node (node (lf 11879653541) (lf 9298239979323086733370) (lf 11879653541) (lf 11879653541)) (lf 15906480325) (lf 8121131093) (lf 1026927928699289640))))) (node (node (node (node (node (lf 286739) (lf 878297596391964716) (lf 286739) (lf 286739)) (node (lf 11879653513) (lf 8412616123096857378880) (lf 11879653513) (lf 11879653513)) (lf 6376005711) (lf 7852564565)) (node (node (lf 122891) (lf 1080980471888609364) (lf 122891) (lf 122891)) (node (lf 12953460911) (lf 122055186694156) (lf 12953460911) (lf 12953460911)) (lf 123159665344664) (lf 138554573062336)) (node (node (lf 2080579607) (lf 6862972507520915324956) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311931) (lf 1704016) (lf 68723839311931) (lf 68723839311931)) (lf 16443613413) (lf 3227975)) (node (node (lf 999903581552459918) (lf 7379472340983537303592) (lf 999903581552459918) (lf 999903581552459918)) (lf 106115691421873) (lf 62129856929895) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 900827139535339566) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812916909) (lf 9372026969911710318676) (lf 130304812916909) (lf 130304812916909)) (lf 62128917192777) (lf 8523833403)) (node (node (lf 9961593105863866925062) (lf 1144039662764933220) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103916265447573) (lf 90169483231246) (lf 103916265447573) (lf 103916265447573)) (lf 8389402715) (lf 3211535)) (node (node (lf 10268893321) (lf 9297996768450533867548) (lf 10268893321) (lf 10268893321)) (node (lf 106115557187765) (lf 129756331606096) (lf 106115557187765) (lf 106115557187765)) (lf 16175128805) (lf 3539287)) (node (node (lf 125906229436579) (lf 9298113868637915480104) (lf 125906229436579) (lf 125906229436579)) (lf 7822338331541218279556) (lf 9372026984762366017710) (lf 1135014318682636312))) (node (node (node (lf 13221601413) (lf 1135014320561684532) (lf 13221601413) (lf 13221601413)) (node (lf 61027123585039) (lf 78074452492296) (lf 61027123585039) (lf 61027123585039)) (lf 14698586323) (lf 16980549821)) (node (node (lf 96766553849992) (lf 6862900449926877265948) (lf 96766553849992) (lf 96766553849992)) (node (lf 1564823) (lf 8707556838504631844884) (lf 1564823) (lf 1564823)) (lf 69825364418591) (lf 3457321)) (node (node (lf 1286173) (lf 963856090218020892) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 129754184122416) (lf 139100905906333) (lf 139100905906333)) (lf 1925227) (lf 3539303)) (node (node (lf 6912598055) (lf 9371900847131911159852) (lf 6912598055) (lf 6912598055)) (lf 13490495625) (lf 132507192107185) (lf 1008892087766876188))) (node (node (node (lf 11208351879) (lf 1080971125838446656) (lf 11208351879) (lf 11208351879)) (node (lf 26941189365801) (lf 114358336749576) (lf 26941189365801) (lf 26941189365801)) (lf 6376054867) (lf 1148555359906676926)) (node (node (lf 46732801155093) (lf 8264898035527627112476) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526425) (lf 1261594) (lf 12953526425) (lf 12953526425)) (lf 6913040483) (lf 3391803)) (node (node (lf 103364630364300) (lf 9298239962830412316700) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953575611) (lf 8781587035567761784900) (lf 12953575611) (lf 12953575611)) (lf 68726792429613) (lf 3375481)) (node (node (lf 10920724719606218145828) (lf 8855274923874838855732) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1925327) (lf 1666398940121808978) (lf 1008913529518686238)))) (node (node (node (node (lf 1335429) (lf 878307491996762156) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 9298059838636526469184) (lf 26941055082509) (lf 26941055082509)) (lf 909391) (lf 16980549845)) (node (node (lf 1269899) (lf 1008923977362178134) (lf 1269899) (lf 1269899)) (node (lf 11879686313) (lf 7231862344203410636812) (lf 11879686313) (lf 11879686313)) (lf 1794139) (lf 3383707)) (node (node (lf 10671562903) (lf 7895990175650529263644) (lf 10671562903) (lf 10671562903)) (node (lf 33539064438813) (lf 107763951239216) (lf 33539064438813) (lf 33539064438813)) (lf 16443547813) (lf 3342667)) (node (node (lf 15235063971) (lf 7822203205952626606120) (lf 15235063971) (lf 15235063971)) (lf 12953559217) (lf 69826572574767) (lf 3506559))) (node (node (node (lf 1409392645) (lf 1080971124630487086) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 9298185957018279116896) (lf 130303739076749) (lf 130303739076749)) (lf 1513271053890756686) (lf 17114816699)) (node (node (lf 11745353871) (lf 131954482544752) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 107761669537806) (lf 134702322458773) (lf 134702322458773)) (lf 8389402653) (lf 3326229)) (node (node (lf 12416393353) (lf 7822320292945868685340) (lf 12416393353) (lf 12416393353)) (node (lf 103916399599773) (lf 96768029491236) (lf 103916399599773) (lf 103916399599773)) (lf 16175128745) (lf 3342685)) (node (node (lf 125906229502117) (lf 9372080988917983051816) (lf 125906229502117) (lf 125906229502117)) (lf 1468220762757857286) (lf 9372022478413690945710) (lf 878296495806578716))) (node (node (node (lf 1105927) (lf 954870335869190202) (lf 1105927) (lf 1105927)) (node (lf 131403519221927) (lf 1114120) (lf 131403519221927) (lf 131403519221927)) (lf 1744981) (lf 2089087)) (node (node (lf 114361021612168) (lf 8412426952121298173980) (lf 114361021612168) (lf 114361021612168)) (node (lf 3825639449) (lf 103364025614356) (lf 3825639449) (lf 3825639449)) (lf 9371954918371161194702) (lf 3178801)) (node (node (lf 4093878299) (lf 8855446047466539712540) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808193998979228) (lf 122058407919676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8255299691) (lf 3309933)) (node (node (lf 15503532199) (lf 9297996778346138517550) (lf 15503532199) (lf 15503532199)) (lf 1646729) (lf 16175194321) (lf 1080949681804935196))) (node (node (node (lf 9740205152082650513412) (lf 954873081494143048) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62125695688745) (lf 78074720927756) (lf 62125695688745) (lf 62125695688745)) (lf 122060220809366) (lf 17114734817)) (node (node (lf 99516071190675) (lf 9297915703657241051164) (lf 99516071190675) (lf 99516071190675)) (node (lf 11585104751533025091610) (lf 129752707727386) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 15504007331) (lf 3375425)) (node (node (lf 52228882915351) (lf 9372080982320913285148) (lf 52228882915351) (lf 52228882915351)) (lf 12819325103) (lf 13429788191944845590572) (lf 3473785)) (node (node (lf 97318121824421) (lf 7379562422871689527354) (lf 97318121824421) (lf 97318121824421)) (lf 1925339) (lf 2056419) (lf 878297596123529256)))) (node (node (node (node (lf 1335431) (lf 963877534184423468) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 9298167929425630068808) (lf 59926672416781) (lf 59926672416781)) (lf 7449731087) (lf 16443416757)) (node (node (lf 1206988891270258698) (lf 1144031966183538774) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16174817457) (lf 96766418878476) (lf 16174817457) (lf 16174817457)) (lf 745499) (lf 3326217)) (node (node (lf 14429708439) (lf 783712105122873372) (lf 14429708439) (lf 14429708439)) (node (lf 35738221977629) (lf 130853695766576) (lf 35738221977629) (lf 35738221977629)) (lf 134705543946405) (lf 3260753)) (node (node (lf 29140078370853) (lf 7822257249148155150376) (lf 29140078370853) (lf 29140078370853)) (lf 1728707) (lf 110621361578709332567638062) (lf 878296495538143256))) (node (node (node (lf 4630683653) (lf 878307492533633076) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693858444) (lf 1135039055815180400) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 16174948557) (lf 68727732019261)) (node (node (lf 14026924173) (lf 139651063988344) (lf 14026924173) (lf 14026924173)) (node (lf 1098979476296204436) (lf 114358739402766) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1567320846086340636) (lf 3162395)) (node (node (lf 85232590831888008332066826) (lf 9298059818845317169180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557138589) (lf 129753378816036) (lf 106115557138589) (lf 106115557138589)) (lf 15369576617) (lf 3391845)) (node (node (lf 8412526040113757855906) (lf 7822257251347178405932) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 5436416069) (lf 62129856716849) (lf 837755301926486044))) (node (node (node (lf 73735) (lf 1135009370007896122) (lf 73735) (lf 73735)) (node (lf 131404458745999) (lf 114358336749576) (lf 131404458745999) (lf 131404458745999)) (lf 14295916741) (lf 1720444884026638398)) (node (node (lf 10403094675) (lf 9371657643955939688476) (lf 10403094675) (lf 10403094675)) (node (lf 8120705081) (lf 129752305074196) (lf 8120705081) (lf 8120705081)) (lf 9371954918370892693662) (lf 3326257)) (node (node (lf 4093878285) (lf 8486529180390187106332) (lf 4093878285) (lf 4093878285)) (node (lf 4362592287) (lf 130855037943876) (lf 4362592287) (lf 4362592287)) (lf 16040943843) (lf 3441009)) (node (node (lf 15503581351) (lf 900815591039369262) (lf 15503581351) (lf 15503581351)) (lf 1486246157188972554) (lf 16175177905) (lf 1134992877333479452))) (node (node (node (lf 110511187370119) (lf 1026930679290298440) (lf 110511187370119) (lf 110511187370119)) (node (lf 62126769446957) (lf 84671790792716) (lf 62126769446957) (lf 62126769446957)) (lf 15101255881) (lf 16980517057)) (node (node (lf 99516071190661) (lf 7822194192156302082076) (lf 99516071190661) (lf 99516071190661)) (node (lf 137451705696443) (lf 107763145932836) (lf 137451705696443) (lf 137451705696443)) (lf 64328745918533) (lf 3547567)) (node (node (lf 122606218076311) (lf 8855337962174994251806) (lf 122606218076311) (lf 122606218076311)) (lf 17114325167) (lf 139104127590573) (lf 3219847)) (node (node (lf 11342766217) (lf 954865383637680186) (lf 11342766217) (lf 11342766217)) (lf 14027432133) (lf 2007157) (lf 900827139132686376)))) (node (node (node (node (lf 1597579) (lf 1135001673426501676) (lf 1597579) (lf 1597579)) (node (lf 59927477723149) (lf 9298185950421209350228) (lf 59927477723149) (lf 59927477723149)) (lf 16040845519) (lf 2056315)) (node (node (lf 7527046286980775231620) (lf 1144037463741677664) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 122055186694156) (lf 64324987297813) (lf 64324987297813)) (lf 14967070875) (lf 3260685)) (node (node (lf 1261038683667218452) (lf 8264979100320919928860) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723839311901) (lf 122058944790596) (lf 68723839311901) (lf 68723839311901)) (lf 1612349146651181094) (lf 3408215)) (node (node (lf 88255274378863047984037892) (lf 8855337967672552390696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1459212463588810756) (lf 140203773452495) (lf 900827138058944536))) (node (node (node (lf 11074084997) (lf 1008913530995081268) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 76974940848136) (lf 1433647) (lf 1433647)) (lf 8855446076609906966728) (lf 16980599021)) (node (node (lf 11879424137) (lf 7379562404179991855128) (lf 11879424137) (lf 11879424137)) (node (lf 1564857) (lf 84672327663636) (lf 1564857) (lf 1564857)) (lf 69825498701911) (lf 3227941)) (node (node (lf 8043492070650799079562) (lf 954848890963263516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472861) (lf 8781650068370359042084) (lf 139101174472861) (lf 139101174472861)) (lf 1080990369708572840) (lf 3408231)) (node (node (lf 8412526040113757855876) (lf 8855337969871575646252) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14027399365) (lf 1657386792661942320) (lf 900827138327379996))) (node (node (node (lf 9597689991) (lf 954870336271843392) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176731410574) (lf 90169080578056) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14295802005) (lf 17114718399)) (node (node (lf 945840594210685075) (lf 7084306414808068325404) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12953526453) (lf 96766955749396) (lf 12953526453) (lf 12953526453)) (lf 1843423) (lf 3359031)) (node (node (lf 103914386137229) (lf 9371972895929856196636) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341883) (lf 7674728336952530599984) (lf 8523341883) (lf 8523341883)) (lf 68726792478821) (lf 3473779)) (node (node (lf 22542605918217) (lf 9298167915131978907694) (lf 22542605918217) (lf 22542605918217)) (lf 1925325) (lf 1974449) (lf 878304192522305566))) (node (node (node (lf 13490135177) (lf 1135017070347386952) (lf 13490135177) (lf 13490135177)) (node (lf 11216124835161333678124) (lf 96766418878476) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 15101239449) (lf 139654890127552)) (node (node (lf 7822122132367603810436) (lf 8855211860285916020764) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548349) (lf 130852890460196) (lf 1548349) (lf 1548349)) (lf 15369789637) (lf 3260741)) (node (node (lf 122608365592719) (lf 9298239963929923944478) (lf 122608365592719) (lf 122608365592719)) (lf 1441187619047702584) (lf 9298240007368015970476) (lf 3441021)) (node (node (lf 101716168319113) (lf 1135009369001230394) (lf 101716168319113) (lf 101716168319113)) (lf 13758931085) (lf 8121131061) (lf 1080971124227833896))))))
set_option maxRecDepth 524288 in
private def p20266 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d842f3470b8ebe179a1ebc70d07ad1b8638583d6857b1b8415e4b8f8822021c5c74c1380820ea2607c395181d30360458c1296ff0d8c60644d7872a135a4c9c2db132505060478140827b023c09e4143811e050a0a2c08f02891d560468b7e81630234058413f811e04fa226c3970899027e045809e874f0e541d344f1873213c21d2c39507490eb61ca83ac87570e541d543a9872a0ea232bc3950cad1cc63aa873099071bec349450d89fe14342fa40a780ba021c34986a70e0a01b403780a5014e0ebc084836103860072640c033043a13e45d54c7f80c231fa63dc08518f531fe03182ca803b308403682d90039290e52181e698fb2df42b54c79876e00cc63c842c98f700a463d46978dda1a5a63dcc7718f31c4c34d809298ef0eec2164c75843a2cc2639c057184131c61e5848a837f137c34241b7837e003c0db4c6f8c1a19325b5c2df05ce03f20bac17505952bb6206840f16d52a1610482ca82972a140a58aec98db1d9c30c46e3857a1bdc3714c6b80420402634c2e50725319e3c58c658ed618625d6c48d0a8a2eb429d4c638a8a150c275852498c300fc10181be98bf0e541fb83a698bb2a04574c14d15d1316e10b8a9898b31a4c34dc7770d351cae26e843e8dff1cac3aa86fe98af197c12b85aa98ab0dc417c4c5382ae053c53b4c518fda203c1368806989f18ec2b647418eda1d0236bc6ed0dad1d763ae85e6985f137c31a8c2e989b005c0dc4c4b8cf623fa617c5c918951d2e3a587770e2501ce61785aa80e301cc0008070858f0b1c1c94bcd8bba2f32625c65d0cf91ade35b87750df11c863b687209893197426f8c478b9219f2615c65d185531162ac85570be9310e16f839298830e5402083c7075130fe08e80fe987b17ac2f7864c9877173c61cc65d0b5530de31682f6986b0e642fa4c3385ce0e4a618c2a9020130be11f837b04fd1a8e37686a2985b172432c85aa8e531ddc3944c2b89be1352614c39507fe011c28883a8984f00a404a4c2587a63072611c5cd0b513086014806e983f03fc19b81008ba317442d546478c82191c2fa4c1d8e66025260dc45f01fd30662e486868e5b1d3c3964733971215b236ac7330da92fb60198bec982f08240948082982b07145b6474f8e661d3a609c3ff013d135e02683aa89a7135c1f284d298230f9c1f784d0981f01041e383aa981b18842c78652981703cc604c2e30569301e0a68a7e8e1f1c3c1eb4c058df61c4a601c033180302545ffc42b17cb1a8c376871a9017025434e806f0d2b1d9434a47b790161edc18887ac90170c4c192880a8f0b2f943c24bf98eee1d2a36fc6df05452ee6045808d00fe031a1f4cbf9177217741f0808b07d2023421f83cd018d007e1f883e9003e0db42674bfd832e2cba5fdc13505dd2fe62718bb897ef01f40634bf58f0e1e1224cc49902e204da5f9cbeb01292fc635386fb8eee1bea5f7c5cb087d2fb6049839f17d71a8c37687008d531c1c3b286a881cf039c15146e58f0e1b925f4c14d14952d4e27e85f4830f061c151425f96a6097a5e7c3e907c22f361e5843e972317fc1688bce8e870ddc2d4471d8bfa2e1430d8be50e3900760f382bd17221b0a005c01d00162f5415b833503711b765e687428d1b1a3436e4be7876e2a125e6c08f01162f32090cbdf02411ace19c82df0c220ad2345c6b30d161dc430d4be58f0e1d9a5edc2db17b52f8e5eb81ec8d8f1d6c3634be18de61dae3b6876a97bf2f143b84bdd8b360972391c08f0e452f6e0f68bd98c362f5e363875b0edd2f5616f82b497a72bc4585821d14f92f4616d85ff032e2f3e30d82a1030f1b6c3b4418383060b1c0c34bcd82a62f1e0a48a768e87023c04587429587053456146f58d1a1bd23a1cbc7157d1c8e1b382f48de31c8c3ad87428dbf1bc436dc77d0db51a3e34786df05791b163b686c48e7b1e1c39e4bbb823e0af45c886b08eb31d6c3ac410d8c5217d2009c01300162eea00fc3f107d2023c046801f003a004c00584d1021a06025e5c52305952f2630a82b6978f05345394bc58d161aca5e1c62f0be92d4e1dd83b916a52f060958082952f2cbc5a3821d152d2efe10f8b40977b0d6c31182ec97770f3c0414bb9811a022c0664bb78332079a521c73d0f0e1b0a520c7870e39097e0458a4104be297a520ca43076e290212fc21d14d5097612e82c504bd2ed60c681da8d5b1d54356499385ae0b444c94bb38c1e19325d8c2bd17221bba5d7c39107160b2a5bec74d0dfb1d9437e4657808e2df2125c3630cae092c366c78d0eb61b32086c10f021a13441f88026975b0ba45c14bab812a1a2634e86890dfa0e825d4c69f174f1d543954ba589f20e825d1c4f900720e825d0c3f9004a007420d8b9f8aa20fd2360c7330d812e761218b949737127c1fa4b8780622e1c04ac08501292e6601c81e107722e5e02b806e972b021c053471f88d2179c38f877d0eb91c0e3ba8702972716d42b54b918f0e1b7a5c7c05d014d2e3634c86a58eea1a925c5c7750d6d1ae635c87770d4d2e263a787330d412e1e0cf869d0d7f1d9435f4b85888211a25c1c1cf05952e061b9862f05f12dfe21180b096fb0ffc1d44b7b86ae0e0a5bcc5a116ef075c29249eb85a20b5c4f54b7588de04442464b73813605aa5b8c28f013608f2102c20503ea0b2a5b7c2cd06020df25b6c4e70a3d) (ReplayFast.packedGroup 6 0x2eb42a282bf00fa04c21d6c047075936561e68d93825612326c8c057077201b202ac0550d1d31ae0248c6b03792f665ec81e69b1f026c11c4d35854a1b6c3b48d3497ff2ffc0494d8d887a15126c5c3bd085536260248101004206ea6c3c35319e5361620883ae9b07102c2154d818bfa186a6bec21f1af9322e0288c8b00dd35fe1098bbf168d35f610c8b369af708541088b309af300b463d8d769adb03e46b64d77877a00b40364d75806602526b9c40b172934762e48544800b2e2c3528415000917162e28d1c999b00cc6664d71822a009a6b7c5210b5135b630b82b69ad730142164ceb8bfe33aa6b4c76b0ead359e37287789acb0f3c2454d6380662fcc1cf4d61880a10b26afc05100dd357602480fc9ab731fc0414bef88362fba6acc54908121b826abc5b9085d174632e85d09aab085c2da856c9aa705b42684ba982a6351c5d484b29aa3124420383d69a9f01741d847338e6602621d7c05d075d353631d84b681a7125c06946bb8d761cba6a5cbe5085d3086014805116de0294610806d06c2041c13381c30039352609482a701f9351e01781530125351602b83ae9a8730141cf4d41829a34fe01980928b0717ec30c457b8af60f7c2c14d3d893e05020e8c02703a20b2a69dc0af031134e61b186529a6f0edc2154d358bfe186a699c62705dd34c631086529a5f180c16a831901cd1a2e2fe868b023d34b61ac837e9a570d5c1bf4c1387ee304a694c3451815349e2fe8d0e98ab04e462a4d2586ae348e16b861b17c20dfa1e9c3d30e2a10b2690c5b90ec9347e205842d0e362e5268ec5510afd346e2ea8ba587f210fa521c69d0d361bf45d28a4307411796018821d0129077e21581df0212179268ccd030ec9345e111809e9a2b113466145e589b61792689c44d19891c8637087490ad917962de87570e821c8428f85e508d1290e02b86930e0a01b403783b105b2290a229c0570922114a674cce9185934461f7857c9a1f186c5f0837c9a1b05646164137883e04da645cc8b0d21330e2c1857d0c56330a685c50919351c6e355871a9a131b843884d078d2e1c6a682c5b10ed9340e38387149a0310842684cff97ca0252367c6a50d9d33f600a808299f7127c0c44cf98aa216aa5f8cbf1074133b630a8cec85f318b417c4cf78d2e01ba67ac4eb0be9140e24e849b0a0533ce371877299e312741fa4c3f80ba10440524493805a0e7c61f806c88a71254249802d07720ebc036810908a530fe2278c3e8e3f13642464453873e0e841d783b108a6139c38f4cef85920622676c1af056532b61e48cac99a3050c668813e973b105c5ce4ceb85a2186a674c371028532ae01b8caa8a271d4c31e45038a06144c2fa4b9382da30b2542c549172504be0fb8a84824f04bc09382ca99cf104c3704ce58d120262671c25504ae0b2a0bfc17d02fe0b2a318c3f5028618c417b4ce18d261a6c60b44ff874e0ea427f8c9499bf069c0134cdd825a30c60c682ca8a0b04b4618417980ca019c165404d809a0f7425184a10a0a0eb20bac17902e9290e0e28a431829336e02583fd08be0e9a5cdcc45173533662d585270b5d335e0968125059533560958aec978300f45e0446b88d611325c6c0a5171a024a669c5511737023c5cd4cd186e230da667c05100d933363448092987710041178045013d2fae5f58c3a8d5b1ab434f4ccb841e0252656c3fd1959331e6638b8e999303f430b80fe998f1a9c34d8094998b1554661c5530be9330630b82b2997f0ec411f851b0b5132f61ca83fd07e9306e0258c1a997700840dc4cb987621aa45c74cb7984e3164610473f894217d239bc4e7038a147c303873f0e6e13ea65ac36f186d32ce0a984550eed32c637d8695192332446134caf8c8a17d2656c509182532ae22a839e995314241e286568a2b013428a83ac994f1a1c3428ca58c52199a5a9c50716a51c2e27d87390e15328e1ec8ca187ce15f264fc04b0a12117c1d64c9d8aa2171c2be4c77882e31da64dc5510b8615f264ccc8d192f15542a98c9588ae11742fa4c938d46024a648c033077231cc0cc83a0991f175c285857c9907010422f8c82991b0ff42eb85090af904de32e84ce81a7034c0a4813699171a940524c898c26118a643c6130a3132162f985189737107c5cd4c83878e0e9a63dcc8307411abe357875098ef01445ce4bcd831e2f3262bc66505951d763ae873e8f2311941d946eb8dd61e4228bc153005e0262282c5050a2e17d261dc455074530b606b813e982f00a40494bed842e309a5e6c5010a4213c25b7c05117292bb606b80fe8f0f080c041477d8c5e0dcc17b449984862e3a002c1710932001405245978a92090c2cb477b80a21a643528b94803b00a400e4777810a2fb23bac03317551db62028c7a8ecb101463b400b85be002a3b1c42318ad1d862718bcc8ebf1564616475b807a305a39ac41f187512660448498826f022409b40a9810e02a2051c0870145029604380a48def0d4c5b74093810a024a04bc085012d026604280988ddb101457646eb8dee1baa35ac6f70d690af63b682bc8d771bb435d46af8dda1aba355c6ed0d550f5e3bb83d68e4b1cd439247398eb61ce23aec77d0eb91d4e3be877a8e6f1df439b46e78efa1b9a365c7870d95182e3b2860a8e0f1d9438346e18eea1b82386c7750ea5182e3b1860a8bcf)) (q (ReplayFast.packedGroup 6 0x36ae255839e9b2f0a9c175454f8d2a1c0c6cb454d8a9a153a6d4c1f7079e3894245444188822c1a06ac0d5004d114e38184530dc136260108d5c9aef152420786e09a43152420783d68e43085431d872097cf01b4037811d03ba362206cc45901b1110672c8be7088239823aec7151b151d1611f85a68883110458047378b92169231bc057080a00b438987110e2a1bec38186951b560e846d4873700dd11062208b0b07a62bc2220cb0b0882293a249c2151605110669087130e221c5437d86950c6e110402280571956397c565849315cd1106202802d0e261bec1d084f31b56113c2208cab1cc62b6231bc585005a1c4c37d83a10e2a1a5438887030b7210146de8d451b5235dc0f281090adb305427ac74508d72f146ff4441805a1c4c37d83a109ea13dc6d587110e062fe42dc8b1b1c2636f46a28da9042a15b42208c150c6e1d7206cc0d908d539a62e4853c9b2f35146cb8d769c27015c7094e5f8112397a733c2150c7639962a4856c9cc70114115815f0556040c01081bc9cc339640684e13880a00b438987110e2a1bec38186951b560e846d48d4500de181c0e284410a950f4e2dc83d2825304a47094787807e0f3c3c34e5f892e356272ec319172131f601c84f9042231f272dcbd703d539660598a7c837f19740df41ff8a3615020f8c1ff03e20b2a72bcc450b5539561e78bc09c270aa46ae413b879e384a091c12301aa046a089c11302750f4e5d1803909f2084437e83d318f9393601f81ff1c99394e01081b49ca30ddc1b48680989f08546274be7876e2f9c72847218a9216d43904e518772299a5f3c0b317cd393e0fb85230a85036e06d8144976b148c5da4e4d855206d2725c0d702b203fa66fc0d702b6357209dc3710276061255fc153029a2afa65dc1b319bd314e0068cba95d302446298ae8966b086459a4e2b82d638ac0b34e4987ba0fbc2bf4acf82ae054c5674e4782ae2c6a35bccab0d6e034a722ccff0859390e26584cd090d05f6032817d08da0354092811a9c83103c6a245db8bb610841298551187138fe1558c6b036e38f608e81dd00e138ee2eb8da287a312d425c83d1073a10aa71cc113021e357271bc3b7085938d61db8d609c67138c21f4b9382b62e4a718c0d702b6012415581028e7f128c39f4e2f87ba0fbc2c04e2d802200940da4e2b81ae0512714c3d907ce1602713c6150565389608b82ca9c4716ac710c66d053130161d08c051c19387e15581b69a4f0b5c69344ff878a13fa687c2791a1d35e61de8d788d170b743454d258bf234922cbc5b50b2d38762fd861a9aff0bfc6bf4bbf842e2efa6a4c03d1a9131d610f8c749a770dd469d4c8f844a323a6dbc03f1b6d37761ac8dd49a9f10446a74dd186be37426cfc4191b3d34ce1af8d3288d7126c2354c7d98fa0e825eac33717a9366e19c8ddc9adb011c6cd43ad87fe0eb2694c2e31ad92f363088d288aaf155c5e64e1b885a30141d04e19879e15126dcc4f30a8933560878188982700f466a47438e861692606c0491b712fae0198beb1a8d15be0238c0c87870f0c60943d5896e0f542b74d7780ae35da70bc405077636a270ac49117511cbe39786a31a8d1e4628d879109a1384e093808295db113c5764e11876e2e8a707c0ef004d383620384db085530d61cb8c348927056406b84929c170f146144e09881216cc216440d892210343704e05808e0ff41e08e049c0f124425b4e058a120ea2701c509074914561fe85149c031be438086fd0d4a1a5c38a8b9500de09bc2164dff9956047a6fec043013d33de67b870099cf12446734331866232d22d6c35f0c4e0bb437586528b4f16b41f385a68b47035c09e459d8b3a168c1fa4dfb8c02188c2b0863c9bdf18046f74df9811e022c62ecc5318b937de2608b849beb185c07c8c0882d303cc0b44df3838e16345b6400b8c2e03e40054df185b6186a6f7c5670c460c4431e4ded85ba36026f5c2db0c3937a6379876b0c39379e31382ec80b70d7c02d4c6598ca1dfa6f2c109023d343e16985ff1a1d378e2fc861a9bc3070c0f34ddf8c0a0a8a6eec2df1bb718441594dd981e605826ebc62305dd3756310865486df0dbc17e4dd38ea61da2691c5f91a453746313865499c300a40288ce100dd0ade1708615035a0ada02dc6270986195202cc05900b60af265fc411197d2f5630b80fb17a9373e2ed86490afd373636281e69b972ebc33f4169811e022c0b44dc984fa0b4c13f4ccb8062332a02ac05300a91b3e63b82430d9e09f26e3c0450456027a6e2c2e9041536f602b83bb1b79370e164820a9b7b36f43b24dc185c60ac26dfc3ed004d34266848428989b00246264dbd9a0e01ba6ddc2e1056136e615581b49b6f07c40c681b49a97352c6a34db589b6101c2174d1187ba34426d9c35d0dc5308e2118253184536c620485b3085d0ebe20883ae8e171024216454f8a92153c3854daf8f1619526d6c50b080208bc64d4cbf80ba1a943818cbf172936ae01683bd073d354e019839e8a97139c2a5875d16d90ebe38186a500ba0ebc05284651aa536a602b83b09b4f085c04a4c25842e30926d2c5eb08c5368e285857a9b43138c2ee8686992712d4649872e9b3f0fe427085d9087d3676324857a970b042c5c246518c4219426cdc3ff074d366603e82e90261365e232811d090d2eb624684850222) (ReplayFast.packedGroup 6 0x330a51fc5090e151cce15c82b105c214f42f582c10a49026605c8a3f017202645358031010a15242d9821d1492054c28b87330d3218d4673838f0bbe2964229c4df0d0d026620780b902d6114c04c8a6b817229aa04cc0310b66087404c86a10e9e3a042798e45076a177c59a88fe97570ff41e28e0294cf02e45334b6f85b6079a58cc809033620620d0c29d03411d2e3a58e80958735ac5d146b794e61adc53b4a6989b62a1a52fc157158507e663a81f888a7114c5244a4b99f6050a523c341020107e66be8b5083df07e40f782ca8e7f055c58c463784322d422a7ca5f160515362028d36895307440ea82ca803b32cc00e8aca88a705445294451880a362c0ffc4050066021438987110e2a1a6c37d8695192218dc1d0839f08a6181c228854c803b12a40ff801d148d12a60ff854f003a00cc744873f175612a41478e7489532adc1e585d7194600cc04a869f174e1a646b185d707f210fc26c857b0afa18d42a384a9096a124453444a9810a12a420a8a58800b29a40028a4a8e7f153c00e80e100663a1461386990d3a1a9434a80331abe104416c805116de02940e1873e8e17175c385454f83fe00742a78a478066025434e86fd074213cc10385d71c31153e00e854f1962291a55bc3cb1b3d153e00e8ab70066025434d87131c1a2ac452284df080a153a5ddc6b5023d2cd614785448e17089c6ce41ff803a2cd438582070066025434c869d0e061bf41d084f3079e07fa5d0c033012a1a7437e83a10d361c4c34c87030d4a358c7418e931b052aee35287031d251c2e59a801d018a07ec55d8405040e00cc04a86990d3a1a6c38186fd0e260e8438584f3079e395429f804f0a360ec259ac01d1d1232c40fd8a5a8e7f041c1b08bba803b3a5c39f820d003a081c7528a5f84322bc200ece970bae083439f821904ca2aa452f804903fa142c68881b91d122e840198b0d149e055c00e4a5f9d2e297c1fc820d0e7e0864554826502ae33342798c9d17e1297e39f8219155200cc0ab80930d362cd452f840b18412e56292853c8e7f2c0c5ca80c5172a2aa474b83f90e7e051c645473f9d2e0fe4554873f191733840fe8c8a99c30fe47518c8b999a083413284f3193a2fc40cc8ce1149d2fc60198a4d003a2bfa39fce9707f22aa42f080330e7e07740fe8ea915e2293c5f88d5f09e631ea39fce9707f22aa42f080331d463aa45788a4f17e213cc27e850707421be4352873f185a05b461f4bf180a2083464e8d11161a30b420b816d191602940cc8bf09d5305345734ea7829a2bba68acd111a293a860958cde972b2aa45ca8e889d273a643784b9596062c1c1068e970bae3a84103820d081600cc7538e93172a013c72a4ea78d4e1a9437d8711073e12b46c14ea58a1631347374ea38a16387a750cccd09e6367274dc63f0be92af626c838f0c921a1a385c5b10b9a1c2c55e4be197c20e1274bc1fb161503560c580d483ff07fc6a747458a361d12378cd4f1b0a30fc5c781c716da1bc46fb4d5d843e2c0a0fdcd5d03f6031458341fb9aba02e46ae8e9703f6081c3ba84f31d36347274bc1fb1aba081c01987751ce213cc74b8ab483f7087c0fd8b029d370f3c6ae424f849e3a6a0fdcd5d03f61dd427982070bbe386274fc15b18593a761c38c7e9d2f3a0c2d88e189d2708fc74941fb9d2e32046ae81fb041a303400b8e6e9d3709441654e99971e16346a74e75879639d26aeca43149d320610e8af09487290c6408cb18066025434e86950796358c227877509e632c2640ca43017a320410f81fd1aba3a5e6598aca9abb08340198aa91606387c1558c0d09e600841d08ccd0e02051c34b8d5d023a333a72bc4df026d0a9e15682a71cad3a5638186989d27177c7464e579cae0b2a748c5df0a79290e5218b069cf72fd432a4a43949e09940198e7b1ce2290c04a4e578cca036472b4bb580ce2ed2747c5df0a8939ee7448c8103fa087c1068e8f1cf62c0c58685cd1d193a3e0428253080a2c342a48e090e261c4438a86fb0d2a114a746c38f053132066408af09d1711b409b4e89812203225ecc2db17b1105620a86e09d0f088414c4c098c2a302200ec01d012536261558d8898431a4c3538c209b1336246064e85984e31646674e1f8442387a5d5c4f317553a0e2058e44803b105c02886990d3a1a9434a80a5172a00740364e818a9216cc2b54e7f8e7e05126a1cd43085939f673c860d0a8906de2878611036d39ee01980851c12152420487130e221b8434d86fb182e12a41cf4e798a8a150c2758518803b041c1b082450039290e0198a42814708fc0b680a29cef14042fa4e758bba1512739c4e30919337e1558cde996317742718cb09ad716cc2048d6a9ce316cc2048e449cdf04ac3c34d4d88aa12446a6432d86ce0cb461b4e6d877231ca282c0490a0910c62188b069cd70e640c780269cc7137c730c46d1ac910c61db84309c7b183428c4cff8f0a194a0dfc5c9037d32c62468e3d0a89309667f8d608a9f00cc04a8d630d321a74227854e8c6f1c4c38a8cb10c6d290e2028a4288830b7c1654431960211040198b0b0b72085c6d38d630d361c4c21684310956309272ccd990a892cde1078b369c2716d42a48cab16fa313a35dc461055e04022cdc59b0b4214f2259c4b30d76034a396c72d0ae12d762db8b5c8967125c22a81490965))) (q (q (ReplayFast.packedGroup 6 0xa265b785f9100907be144872305c60d9c17b82cb072618c42f482b503821df461b8c311afa177c171839303de09940ca8df50fde223440188b517af17f45ec480597ae18623f7c7ef1bc61f523f7c5f90c321d9c3b78bf50d8e2dbc3f787ff16fe20126f1c4b11111370e241854485130b8c1b382cb07261df461b863105ea0a24126818909be19f24a2c56516a118c65b38c0a85eb370c1b38631185a0bd2318c3e507d618c2465c8cb1bc6251426389549bc7130c26089489197233446584bf11ad370e1718367056a2d9e2f482f696c72d9c5b185b316bd2d9e2dc85b516cd36c647c8903095623da089c36718620624089839300ce02e401380490261367e65d8e269afb03dc70741cd839a35f263ac1cb015e31d26cec2e91b3201f46e1463187ba18c26c9c3ef026d1a260168689184d362e20586f90dfa1a943818715187e3614260842a9aff06a41c24d7d8392009a6b5c45f1b2535a62e984fc99cb00cc0ab8ce4973f02342118b9e998b17fc67585138a261da227ec4fd198a1914283857a89fb15f42bf850709fa3a6a4c0c4ed032517be2f485ef0a3125ce4bf89730b1e2602652cca50c35359e2c786530b7e35563ac878c9a5b057c696463185ea0bdc06b84a30c61353616282bf04152aee3bb8ccd18f21a6c55d8d4c9aa730fc38d854c9a9b1c4c2a64cbd8aa2107c65e4d3b8dca341a214c1530851011e023850d07fe107c64b474b8e9636c269bc3ef197d33c620c843e95772aec34c4c97872a33c427f450d87be325a12bc2570ea9128625184a10a1934b620082311bf9349e2138deb194b35a42df4c618c4618f46b382ee976f070c1338bb6870b0b846ed4381839631821bbc37719490aee1c282bb07011b7e16686df1a59346648d826f12d12a662ff8187830e33aa0fcc1f91531345e2db8dbc972f00ac0f08b96977f35fc5df42d585aa34aa5dac1f31769342e1e58e728d77012435d4597882e165a658c0b7196133a606b8ce89a0f0d7c6f34bf188022fc2091c061024534161128e3a9a030b6c6f1454b821e34ea053c411014d13de27b854a8c63023c3184bef89c62fba67dc6590b49338624f817b15011bc635287030de132e602e865d083e16ac2d2823f0a3632e22e8c41f0ba12efe5df8b5097430edc5d04ccf80660edc6124c29879230a2661c6bd02e532c605a8430993f10b46838cce9933146c0ee83c50a85325e2ac84fe99231c4c2538db0991b103c2184ba58a9235522ecc5d909c62e9261cc04b187113c627885f499170edc6a94b37842e2cda63ac37504c131861ba8e2498bf0d646934c39877e30e235cc17101a61ae461f4c3988be317a615c1551a99032e21880ca9843325c65e4bff82f613525f8c2310c9217125f0c4e117dd2e560a68c16966b05746e34a7980920aac0de4a7594ea052453c44f18aa613c255ec14d01252a0620f8c2a822b112c08a80de94ef011468b4a6b9a32385a521c0b9003928fe20f8c38947b02e421846ef80aa1bba405c3fd1a151ad626d8e148b0f02840664495805a12522a7c3fd0a1215e225ec42501a111a6116850b18c1116e2798c4088a30edc00e41a1806a0682221c253084615442e385a8885300bc5ff400380063562207c3bd03f5063e30a85f4813302d405c8a4f031e02640708a7d160e103c221842908a228fc5854451877600a435a8af088873574106854f161607f471d8c8d0a2a06dc22d8cc4831f2c1c51e818f14fa2c141dd8b0b0bae2af4228418f947a02642c2844314fa08342a7804903fa063c5854443960e11a404c440f805202141dd8057081e110a234c3bb00ae03842078a7d010a00a4221c80b012a391434c869d0d361c0c34a87131c2e3904036842b0b0e042416c86e1023e110c25e86b1148211a251ecb07077602e453e8a4316091db628585530e4f06e40c68b948d6f0edc0fd46b5843a39c2305c04b08be0f141d5444787fa327a214c1fd0a22387a0c7c50b0372063c0c685251d210a7e279851b03ba3a4204cc0b5160e0a7c05c8a3d053e29cc04c83b7081e32ac37c86fd0e061c547208465088e2a242d98e5f085229dc26c8a69093e05ec6804447853e02642ef802d088d0a7e14f80988bcf0f147474099813229f222ec1fd0a39026604c845c8a3b177c30540998132147456581fd02a634142f3460b8a220f142a245e782a6351c3b686990b661c0c5908e170a22146c535451d8132089422b8b0481330264583449580ae0edc38987110e2a1bec38186950742385c03784f30a36077429e4099813229f2223c05714e60edc1cd840f19561be438086fd0e061a5c38a8e171c8201b4037842b0a36119408e81dd09b229a4243853d0842141c231844709a205b40bd86b681330a7c04c445d8172293a14fcacb076e32ca04ccaf1160a0264583829f14fa08741068b0b08af32645d5429f87760a7c2c283c508ae2a242d985df14e61254540845d053a27b224ac2ff04ca0e3c50c8a0b05ae2f8430e429f877600ac02b840f010a02544058e450d321a7434d86a303ba078c2d887030d2a1c4c70b8e4100da10ac28d851d0b0e04243878443097a11a439387250d6a1dc408f861d094e125425285e7053e182c2798a6b878a14fa533c76b0b051cce32d85f488bb0ae430a873281332c14533809908af0ff41e285090bae2eac22b845d166a) (ReplayFast.packedGroup 6 0x134c0c984010afd013600f8175007e19ec62e84d3049a0dac2ad804d03270b8c6fa8147075a022c3d68193008a32c404f83db07f6033c03e80751b3e0f643d4419381160b8c6e082b301ee17ac04f819307b60fec6588d7d00ea033a026c01f009a08d61718ced007e19ec0d48dc2809b156c11a403f828e09341b58113007e168c0268c5c8dbb2d440a78aee8c5718ac25684af143d18ae50e84b1145d0eb61d68ced0add013601f812b0c56051c6fa804d022609341b5803f0b4603dc538801f05c61b7420083ff0f6d1f0621880ce8dbb051c04f80cf19da0eb43d684310ba619f2315c04d14e2177433e404d828e0b8c6ed8c3b003e044c126836b007e168c07780f71bea18ac03e81a9009a027c1fd87b68c5705d4126836b007e044c0a385a3003e19dc1718ddb0c2230ec326862b187a022c07780f71bea1b74026809f07b20f6c1fd87a9197601d43dbc0cf08621eb65a5814f15d51ea62a28c4d00fe02c406746dd803e19dc171824d19da151403f83cb0a7a033c3b18524807f09341b58a7102260b8c15a8dc1026200fc36e85ed1bea01fc03a848516ea051c6e08d3d0512134c0a8809f0346009c1f183eb09a91c8e5a68155029e2b122f4c9a3096226aa144c3d907ba1352126c2e3003e0e4a0bac01f05c605a61b4839281570b8c6e082b31afa17ac0c9406985c635f40138dc1007e04c200fc01f07b60f8417187cf09a601a46cf8169052a0a5c03f81311afa14f40e98bae80ef0dac0c24069803e0f740b4847b049a0f6408988830f9e134c055881f09a201dc6fa826502ea0a542f4819505c604c403481c10f822c24465866d051217f45ec88e711ca130446040ab9bea09940ba888302d20a542f4819505220a1c391801f189a11ec12683dd07b20ed405a8067015629c426888cb128a1eda391ca5f120117a614a82e31c4e2ebc0ec8e9083ab0da40ea844089a70b8c0778722803f177c00f42af862223e2102c7b303861eaa00fc2af1b3605a4241867d08f60b8c1598baf071617a471387ad11061f5c0ba82651bea081474885230cce007c0f783ed0f961f543e687ab0af2066411d87ae855f0654441817504ca37d43e982af03fa1f32157c2af0f5a044c0778883103e02344a38d7d031a2eba157c9470f5a05a423d84830fa60abc0ca80ef11061f5c0ba82651bea0b8c0fe87cd16060a1c3d48d7d1b3e068c0c68a5f14e2232c2698a9f043e2d6c2eb8d14928f07f44a382911899251e14382e319da05a423d84830fa6065444187d702ea09946fa8a5f128e0dac1b687b71196134c1da894589e625124a3c8830f5a04ac0b487d70796032403384408f9b1eac3e189470bfa075c5ec81c50f99297e46c88f717ae23ca4a3c7b30f562f5c3e147d38fa61eb24a2ca9f0a22142c66689368fa7220c0ba81690906254423d89470f8229c44b684bf022624946fa893f0fa60dac4698df70e4a1e3c6e847d388821f060ba8113110605a449287d50fa637d449f847b128e120c4a880ef031a35f4033881f11a637dc26087250f1e37444b6866d0f6312ac4b54289927e238c14489408f531f043e987a917ae1ec2441c7cf02cb03cc0b2480585c620123ebca770522370407b809e8f9f023c08982e30f5a03bc07985a302860dac40f83eb175e081403381ef1b3e3a423d6c16905c60c3a0bac5df02e918c60c681b882eb0b8c14a81750c2a0ad40778e2703660a446fc814702d2044c03f8631058a220c04f80b507b601a465d463182d20a5417181750c2a0ad403f811301de051c5b38df9088230c405a86311606053c57341758a7a0a446fc814702d2044c17181d700fe04c41e580f702ea027c05a83d907b60f7c0f78a7100d216ac6be84ef89de14920bac0ef028e0b8c62e80c90b46050c0ba83eb03dd05460a8815314bd05460a88a74861f0f3c098424d890605a61268df9052e0a1c1488295049a05a413281131bea0b8c3e087a90f620c3c6ed819517ae1f4a187c7cf0f5a0fcc1f0830f0afe25143eb4e0383862f625ebc1c317ad37f604c8a8a9bc714942a0424d8bbe0932693c8f7123a0c444a0414b82962d325c2c4c71709093612686150a8a0e2c1024d1385b61c7608584c70e392d3e6898311124a241c5a788dc9a2723644798901169f070c1444937843e2d52498c5ab18c524be4978937095624c2126c2e3056607f41c582e3056a03bc60582b304ca044c5d7818d169e344c12680671afa0f8c1f58c350fa21efc3d987ab0162050c0c284df0cb61f543e487db0b1e349a689c2e3056a04ac5d78c0b05c60ad4159854303de0f8c1ed876114ee03225a7c2e305662ebc0c6838b056a03bc07b8c0b02260a445b381b9169e30c453b83db186f07bc2a14b4f817202fc5a74c3181923174033814307d6367a026c56f009a31725b3c0c3017a220c5a7c63118b9292e2bf8e491a25207e1b58a4a8f6f134c4658b4e861f1edc40f8857061e1f5a026c04d0285113622686330be929c61b6844083af0da40eb8440949718c40c0488386d6168c62e480581e604c23f7cc0f026105460a88155029e29c20a8c15114bd1c8e15a85ed01bd18c6525813c85ef2574490831111f507be0e981ee82270b8c1b3811316ce0aca17ac4b1095e220a0f7c1d91af9044e1b3872305c60e4c31882f5186e1df416581ef0032044c26f85df0cf9)) (q (ReplayFast.packedGroup 6 0x121404e8d1b08de17c4326409d851233c2007c58f1a710026007803f1bb20024126836b14e2044c6fa82e3013a33b40b281751242233c4af893b12b6252c26181e9015505d66fa8009001e00fc6ec817503d717ec303893e82eb37d4089801f14e209341a8836b0012003c01f8dd9013a05940ba82e319da07ac125867d046a06a42e9823c846b37d411a82af05660bc446942b39bea0c3c48e82b312810c3e3d882f18c3202ac3b3892717ea3752157c943095625ba11acdf5046a0abc26184ab12850abe6fa82ae849724e44a8891f12a6255430386190ece2fd45bf8d31129e16544a6852f04950ace49f82b311c5092e466895111ce0acc4aa41eb921a2314483891b1226244430384c30156245a0b2c2e3013a33b4007803f1bb20024126836b06a205d4538801f022637d433d816503d62434462891b122e244c303824b11b637c43b38bf51baa131c23c890e83d70b8c6fa835119da05940f5895f127625644ad8b7f03d2319a0f5c2e306a233b40b2860103d6259449188d112d20acc12588ea8567188c0e182db1be21d9c3728bf50d1e37540b782f083d70b8c1a88ced02ca18041a881eb12da235c12588f103860b6c6f887670d1e042c23c8948849706a403e8d4c83d715842c78b7f0f161e343b587590b7616f4212826f0b0623b403e80d082cb249c4b7891912ba259c4b586270b1e134c329409d801e00fc6ec8009049a0dac0ba8a71003e044c0b284f3056607ac125809d0cf615ec187890312ce158c5a3430f861e159c5df8aa2861f241447f858f16fe15846aa85bc813b37d46938607013a12ac493896f046a02ac4b5424b822605d4004800f007e376400f8a7102ca0acc0f58df51a4e092c1358267061e19ec04e84ab11de01f42ee80d0861f259c1888922849705946fa81130012003c01f8dd9003e29c40ba82b31a4e181c0f5824d06d60d4448188c3120a092c18788f90cf623fc5bf84d394ce1e2a187c905027b130c09e42b389e637d4187890311ee241447a8d3b0ef212ac6fd82b2861f0c3c1d6c5d30af50c3e5a08c5b16a10596007803f1bb200240ba8a71003e044c0b28b411bea0b8c18789211226257c47d826b04ce16b44ac88e90b2a14bc4ab430f9c4e06b417b8c5b0a162d4217bc90311ee241447a890111b2180c69d87671be10596007803f1bb2002408982f705c6389c0d681951bea044c004800f007e3764693824d06d60d440ba8a7103d20592125c92512d60c44480416583d60594125896b11de016c481424b969e092c461890511b2130c13782b3989623e2125c31104ce23720f5c90712320c444794165827a05944838311123107a62fe860312d5059609e8165124a0c444b541658c32016c3b388dd11e22fd46e8413d920624144808c671ba9016e1338e02809b0b6c6c0403f801209341b5835102ea29c400f81131bea0b8c01f8611179a376c0ca8c3b0c9a19e433b861f02ca07a4026813d119224344a1893f127a238c02d81c305b609bc6e6878a83d32554488893912a2253c47385fd0b1e33fc6f8413d807e18445e682e31bb630ec326861f0be219dc33c824d032a00241b5835102ea29c400f8113009a059409e81eb11a625b448b896511da016c2c781c304de1e2c6b3824b0d8a109405081e900d6033a0f5c5fd03d504f625d813c83d718643b3876f17ea1b1c6e8891b11e234640e18b6e82cb18445e682e31bb630ec32685f1008a37d41d68d7f00fa027c1fd8289019e32c423788cb163d01364638929124a130c32a878b0ed6160c6f58921035a237201fc03f025600fc07b82e31bea003c0b283ad003e01341058c3b0352027c1fd80cf19622c12026c24d007e03dc007816500120dac0ba8a71003e044c02681eb0cfa174c17181651bea0eb473a80cf08622c12157c4ab119108d64a988d5098625ba0f5c67b1b8501361718df5075a389c6768c3b013e0f641ef83fb019e32c4026867b090624c2026c3fb05122c7c5a5804d013b247c1578952807f0b8c0078165001205d400f8113026201fc6e084d3007e0b8c098806b056a18542fb8c3b032a37d41d6809c834734746f1409d813a366403488dd11c623a447088ef11b20c441ce8b4a80d301a449a893f12b625ac48b8901073a159c1338b6080d3186416d876f0ed21b1c3a981eb0386244c48389191bde23ca01fc2e3026201ac15a85f71b8201140ca808b1b32027c0d1807500d21ecc3ea87ab0386186416d8e5a801f09341b58113001e0fbc0a08145181603cc30a8dc11b322dcc629400f849a0dac0898df5001e302c07988050bda18546e0803f1b320f3c2428b7318a6051424f846e8327136c588403f801e03cc60586150cf6120c72c400f801e19ec01f413d88de232a026c4db163900fe01f8113049a0dac09e80dd1a7a11bc02640ab8c321e146e8404d9bea121201fc113049a0dac17185a3061d003e0ba8113049a0dac0a083e505c6168c15a86150bd61acc53885ab0cfa120c0074009849a0dac0ba8a7102260b8c0a3803f0cf600242d18141056a0f941f785eb0c2a120c2d5800f8a4a14ea004c14709a63174045804d07da0f7c055809f0012003c03440ab807e007c02683ed05c63174045824d19da08d4055867b090601d46a68544809b0b8c00f8175007e19ec33c8c5d049a0dac026819319da1b7420085788327) (q (ReplayFast.packedGroup 6 0x1b945fa81d480ef05bc339867b08fe0024193833905fe08d40f487670dca2fd403b84b1147207544fe4077944e27d43138d331ba2059409984bb00ee25e211aca370962288a0f4c00908fe0ce433d86190bfa17e4512416f80120bfc19b838f071219ec19c8327066a11fc339829b03d225944b489670c4605bc3b382ae82df0d7c3728bf5046a34cc6e88653122a04cc25d858500ee096c46881c1039605bc47582db0d1d07a600482ff06720c9c19b833508fe19ec339829b03d2240448189050bf2188c1af824b0ece2fd43298b7f0b1623cc0eb88fc8497186448041e98496002417f8339064e0cdc19a847f0cf619cc14d82ed12d625044b781e918da189c1af86e517ea08d432989190b16075c4b142ed8c46159431e81e90bf224fa125c00905fe0ce41938337066a11fc33d867305361dfc3bc87810ed61b943ac824b05da0e743118d01046a245c0eb830e873b002423f8337067225ac0268940861f09d4680856512c225b42c585bc85db2404680890284971de45fa82e300120bfc19c8327066e0cd423f83890cf619cc14d824b11de25bc5c1835f0c4e194c2c5896284971de4372800905fe0ce41938337066a11fc33d86730536092c3bc8bf505c6002417f8339064e0cdc19a847f071219ec339829b17060bb44b0896d06be162c69842ed8efe1dac157c5f90c310a6e47a8923124e24a448e89250aca18840f48c650c79092e68388f0846b0d6c17641eb84ea0b6c02687670ede1b2c363875903d6273c0eb89fb038a162c0f685bf0776120c4f941eb84ea163c0e1836304910756004833905fe0d7c31381651a6637443298133097601dc4b9897f03ae162c4be41d1945a28a40e887671bd5074631386e517ea05946998dd112f604cc25d8076834717f430c41918906150a08ecd2d0ade146207cc36903aa0742076c39507320f6c525851880f3033c22480c680d30bdc541403f957e07aa005c009066a00fc07c8d991a520b8c09880790c6231340058c531cd601fc0d1403f80120ce419b833505c601a407b80ef055603b404f829b046a064401f811d07e2092c095844c8537002419a833700d203dc076809f07b6022c157423580fa05d4105407b80f624ba0c8c009066e00fc19c82e3046a04761c4819081db00fc03480f700120aac077833706720b8c14d80ed061e08d2076c2e300d203bc07b800905560a6c01f83ab01da0cd419b8339023a2a3c1f8830f9b1a04ac2a2829701a1047612580ed001201a4155803f01ee0b8c077829b09a604746c6839c823b0cd419b8339061e0e3c08e44d38496002403482ab01da00fc07b82e301de0a6c19a833706722a4c2698d8d07e30c3c0cc83f089a70b8c03480ef01ee0024155829b007e092c1cec2b3052e1512157c069007e00241c38295052e11040f7853e83d72f1c539411d952e0844546407b80f612c42568a1680f7284c2578a1080d3002419b833500d20ce401f811d061d01a603482e3026201ac3f78d9901da00fc1258009151202fc08e8337064e0ce42a081d716aa07ac157807b125d07ae1f884d304ce2c5208ecd990cf61512034c2e3026201ac3f78d99007e092c0048335066e0c9c19c85410a8a075c14b867b023a01a431583f10ace06640f585fb00b616020f5ca31095a28a2034c2af03d6159c477819900d10abe474895b12ba244c2fc81c304ce2f6a08ec335066e0ce418740ed807e092c0048335066e0c9c19c82ff05c603b408e8d990fde151414b82ae85ef054c56842af8a8a19c417b8091061e054c21e82b315a10476048803f0496002417180f701de0aac1d5829b023a151414b80910a8a2d542ee82b2853701f414a8bf70416034420e81750ec1047601f800905c60abc01f80f707560024076824b066a0cdc193833905fe0b8c08e830f029a024414d8d8d0567034451e80cc85372bac0c8836b0b45047648088fb120623d446c85fb0ac20b6c47f861b0ce21d9c69d890481db00fc125800905c603b41558091055e0aca03dc39d00f503b601f824b05c6047414d87ef0b062b8c01780ed08aa2d522c1c2e30012047414d8217055e2b7c5a18455005e03b2157c387052e0aba156cc811615064633d82ae80f7250448e893f1bde374c2c1403f80120e3c0048335066e0c9c19c82e300fe01ec09882ad007e0642226c56f013e0fec0678cb1166506460048389088100fe241807f08f600fc3388191079603420c8c0ef1772027c1ed817503de14f201fc0ef177201fc33e803f0876027c06783db07ba0f7c033844d032235f2269c4d30b03277c25689dc89a712c425789d880f70b8c07b807b026111261fd809e87e7102c64f42358c5608d2187cdb107e60c3c4e443f3896212bc4e043f187e60fc425784ab11c50fce4d389ab095a23ba1f8c5e911cd0c3e25689c485e3002415680ef01ee0c9c19c844103a60bc41878633186a0fa40f7430f87e636fa178c3f107d6009a157c2af0a890ace59b8a96855f2e0c29d40df822a037c2248484849b0f841f985808497002419c8335075903b60a98d470d5a03b211ec44908c508d64ae893b0956252a0bac3e107b607320b2c35d17f5007e26183651ba90026171801f0012044e162839281571ef43df8026807f01fc21d80d08013007c00486790d6600fc126836b14e219dc3088df502560344063841d0796) (ReplayFast.packedGroup 6 0xb7c19a8392882b099c6f04409825e0f3c6ad417982f202c2203c2cf1bbd039607480e50f3104d609a8ae6820f041c6d941878bfe038c0c343a787fa0e9a1f9c5cd0cba06fc26f85d10b4e0e2c1c883ef0a463a2c16543f18aa2170c2d243e98ba618fc2bc424d89b61244203825308460934264816d0162013c1d88d031c190936398824c878b00cc6d343af9b4e2f946ab43ad8c920eb21d2c2c3057e06221cec0e905450a7615f82c30272061210dca4701fd03ae2818cbc806b086c14e80351d021abc075433387da0f6c11883330afd0e2611f875e86d70b4454c433987da0e641cb83e30a1e14a467d85f4866f18fc3228c348667190c3258c34864f3534634430f838e16545b642f982120b740e186e30ee633aa079c0f31b810bc61b5818885db070c13681e685c70d5469142af87ee0e9214dc491034d09fe26d84911a11097e24f813e849b1c5c70641ef883e1be469b81ee8003085c54287490ea21a943518b9d0002369a0eac21103c20752125c4d90e950146028840b005a0ef4700423d815e031a11ac419086e0fd2109c0af17b9083e28883c509ad07be1db86f90dfa0ebc38a84d90a99024e10b8b0b0126083c2858af08127084c107820d15e22c0c324857b012617545834093849a38bc7148093160a308428a409381261a7434a86fd1916113c22a8acb055631ac0958a4f077a38fa049c033012635046a3814715ce2b2c6168cdf19d20aac53c8e3919b907b624c8aa883d700b463d8d5e8317062c5c341e9894e2e920ecc1ab0a7507562da86ce800716e400140738b92197403981be830311b40c041d18c9231220e6c2ab08d106ce7068b08834f021c20a411f81c6047c5ef8cea83271274267417586822dca0b2c4c706ca2e146ea87250f1d053609c80af0305046608c8d70827b0ccc17c411d81fe0404155816681f30ee400e40f78a92105c38740ed88321caa06fc49109b6324a054c47d0d0d01d63bd8c2680d3129c6bb40598052016404a4067984e2e24542405998b239b2001c4090e921c343a886d70d4a090c2cb8b9d015209fc6e483590006131402c86251b5d01366f4837e807f347c1f98dbd0e22070c16c86a503ce0294361800b86c2041c347400985c6002419c8337066a002c30a803f02620aac02680f700f202341c481150882019c6be84ed023a034461c841d0a320fe43b0404d871e002201fc04d0016002419b832706720e3c076814d00ea00fc1f48068807f0aac30a802307d605bc0a1803f02ca1f0c25587d880d301d41718009029a0aac00581b3034e03b41c4838f009a0cd419b8327067201a401340dd83262c4a034c1a7035a185428585110a020f3c09e80f90cfa150c538852300d2037c06e80bb147a2d540e68b6311fd037606e85f50946196c0c4814080d319f430a817500d202ec0c0818901ba1cca034c2b300d103e629380f8827b075c2a186710bba033415980af16aa0734034813c839b2d0c10b8a9a827b23e4480890311ea230c48285f906ba04f208ac39507320fb428c85d300ed03b6005861500120cd419b82e3011600ec04f807507b604545e480ed023904560048335066e00ec04f83db00ea15bc045800b0c2a0aac65d823d00120aac19a83370076027c1ef832700ea002c04583db19760f7403f80b30712013430a8339090a04542258141031213343198e76838300cc5f983a282eb00fc06e81410946185467a80f882df0e5c1ca846282cb1f243e38cba829b002c171812b179103e62208c7f03b503be3198c3481db13b46be4077872a0f6c2bf8518809b05940b7804d096201dc339800907120e3c23f8335064e0bfc22081c101da01ac077856502ea053407c899713ee064668082db17c503e60c885f9145603e46998a210dce075c3c48b7f13b50646311863d18c21dfc1af876b145634044d4414d829a052453f8b151a5a2b320bac27504d626a44cb898f03ae16b42c589a481df26244e389c3136e340416d86210bf20d7c3b3876f0ed22fd436387530ca607b42da863c81db00241c4844106720cd433d838f02ca0fa423f800b0c2a0b8c098848308f203bc15580ed186d05960b7804d096219ec004838f08fe002c30a833506720b8c0d682b7090603dc0778165041611e4271817501da292c1d381cd1026097c4374165801604ac15b40f986be162c69986eb1a610136004838908fe002c19c804d1116223407c89a7056e03dc07781cd088103e600482ff067211fc0b7804d064e27e433981d0809b01dc3398009066a0c9c19c804d137227fc50080f903d6266207cc00906720c9c026885910ae0e3c00582e3035a0adc07b80ef039a0592026c0770ce619ec0048389071e0ce40268a3b0bfa03e422041658256082a07cc009067228ec19a89cb00160b8c0e080f9056e04c44d7806b04ea2f6a07cc009067222e445d833513960b8c07b80ef03de073407c8a35135e169c4f2858d04ea2d22026c07702de19cc33d800907120e3c0058335066e0bfc1af862702ca1d9c02686530f121b9c699814d03aa11040c882b7039603dc07785a702ea027c54541918cf606420eac16f029219cc33d800907120e3c171844103b20bc40988ad90906393a026c0090672163c2c581d5009a278c0eb8a3283ab002c004833905c607544f089ad035a072c03e820a83ab075c5c1899082cb))))) (q (q (q (ReplayFast.packedGroup 6 0xb5407187e30156132c14e8185109a04cc311835305dd06b6132828f050a2044413831d089104560d4811500fa21f4082887b0ce6217416b866b10fe17e41cc83970c361dcc37a81ad04ba142c283820b1786072c426882704e2190a12ec10510f606a443e866b10fe19cc42e85f905ae186c3b486db035a1dcc37a825d10220c7413b82ba84bb06ac36e8d9d1072038418c82a2835b21f42fc82d70c361dbc3ac81ad10f5045643e810510f606a4339885d05ae19ac43f85f90f3e0454438861b0ede1d640d6887d020a19ac43f85f90ce6217416b861b0ee61bd43b487530ece1b9426c8399072e184c5e1884d0c460c1c321835305de18f416a85010966156c40886dd0d1d04563cf885d10fe21f443d844f1bda1dbc3b487590db634bc41c8115035b21dc2b0887b073214ec5bc8515104e161413885bc822b00440118615035a0adc713821b022906a643e81050a8a041443d87f70352217433c867310fe22042fc8d010c421d9c3b48bf50ea62dfc41384e304b909fe1b284c71ba909761b4828710fe041413f863d0ab610c42a182590a46097213fc87f020a0fb41ed80250022006401182ff18660e4c04182df019e034441c8431064615fc04d80aa83531fdc16d810510f609e40d4887f0cd622041ac861d0ee61bd41be833705fe183413f88390dba129c4088303109909fe17f860d06020c5442688110aee129a0d4c37b05b621ec1cc802500220e5c00c80230c6a340433f87690ee61b6c37a8371109a18bc5e1818f0c2620e443883191a1e2f441768357102202ac3f1832f18a9041621e81050fee21f416d867b0cea19bc42e887f11020d642fc861b0ece1dbc3b98bf50d8e1bd46ee8d31035221dc2b9877a835321f43fb82db09e606a42a084130b621e4c1ca8599104e174c167826d0b2609fc35641a985160a4c4138bb71021041643e81dd0a5e0e5c33d86750cde137c42e887f11020b5c2fc862106b2186c3b387690ee62fd436d86f51bba194c2ca8585104e18c43f184c710e611e4238846f0f3e21c408282d51a5e0bfc18e868b1072204407081a88ae716c433a887f0bf219ec337885d110209cc3108359102215cc36e88391be20c646628e5d0ece31f45fa85490ca51dee1be831d0632204441c85730db91de61db8a568ebf18442fa458b8c4e0d7c1cc800f0ca6162c4124751862a2032399c849097e20f2398c85b0606208a397c35906a6216a396c81d104620543ee881705ae1c7207dc0fb02dd1cae45188a713d61fa4442871d1121162e2c2858b16ee2192392c21516151c361cc83970c8e1c342fa47178022008c3e180ff02a11c3e008802316d51c361f580230c5a050c62e46eb81ea183c0b746cb9132226c41f85fb0d951b9e2678b128dbb06bc2f846d79136380c41545ef8b8232942ad85850bde199a367c1c516dd13362ff86ca86130c24266464b900615843ff45f187320e542f8418f87320e5c0c7429d89960a72184c64b0611060e0c1811a8a2b0e6428a46cb85a234d2362c397022e11ba361c8b7097e226a357c2dd0c3516562ca8d388d5b2d7c27c8b648b7f0b5c1c186f30ed6186c2fc85fb1149159e2b388210b7e206a2b3c5670aca158c452468f90fa213441c830d06d5130626088968c970c64183883486e30b4c1a9830706e1190e1a9830706f9065e0ca81968c07021430140ef86da03ba1f4c02d1b210e762aa83e885db18241ce42cf85a60bb211ec2870479089e1138dce84270a2c10940e7859e039a319c3c71ad5169e16e8de489df10942d3431186222ef20e9c1d309dd010e0218e4a8c630a1463a462b84aa2ed20ffc3b903fd08261048da88c4b104465c44f78a9213da301c40518f1169e2ad8c8c84cf099c418419d8b4e1ff43f8819d0fd90d9e0b88ae6864b0c943d7831310190c9619283110f71099e40e8845004a004440081b504ce2ff2077c3ed07d60d9c077452f90f214bc3fb45f7865e1df2231c395072e185c23140e581ca20ec07187a0833309b4701419787320e540cb8199108e22942f8c6150a31143e01280110c1a143a2f5c1fd1c5917a61e580ec8b7f158440c45bb87b60044148809e8b5b2a6c49b8b4a8acf22842b388b08b330e642cc8b768b4f2c640cb8199108106ee01280110a1606ea2d1c6291869165e25587c8814f00a41dd8c270d36029a2c1c395160916062ae840c827f0fac09f453f8b6e3912293c6a50e063a6228ac1cf0a49143e30881ba8a070f3c068450184ee09cc43d85370ffd0c2641b830d1095041e083880f061220da083c30306022022079c311100e1fb440487dd038603cc40e81070f2d13b61908809108e0c4441a432189da2034190885889db0c241868820820f0b6c68081070ee5135e2db8e36801730fc0e1800b0d86079a269c3b70822021455d8d3e899b21ac423830110b1048608482dd0242186a0a2c6fd0e2a153209fc023027e0cbc0a244c98cb218ca1dec02d077a30121d4c72f096d03ae07583fd075113166b68657089e13cc39684b684c30afc16080af074a098425d85850ca112c61b482871865061e16e8186894f18b432644a3860a0c5c4f341299c9a00840944421893e10845ff449d85b23872234c0e105490dc613c837c827b15dc637413982720dc409e444d868635fa0d4c1a91b750a36172828d072511261aa837c8883) (ReplayFast.packedGroup 6 0x32e5548d83092a293a055c115019618a4082801f0156020419b87c1052a1df45818107820e212c3a88834815704540658629020a0cdc716827f033a19a41cc853d16f21df40558b510cda0a640838267167206a442540ab81960e6433483370c520414716827f0a7a2de40ce866d053202ac597427f87320e5471e40cb866e18a408a827f0136084c065828f186a143c11d427f822a19b431481050efa2c0c130883710960c2c3dd426184ba1ed4182883484bb0c5c18087b88493128c4334213879e007a105c399072e0cdc323823a83971eac3dd82790fa106b630683370a3106a60d48b9106021d420d4c84304ee20220c8c86910be218443687e113261c7207ac0f5116903a640a881d10121ebc074836a82df00cc663401f803e17741f1801f07b638ca0b4c0cf066e10c20b2c165113e13043f5416582ca1f9c25f87e482cb130c263888e803f007c1db8b068293034406785d3196104f61dc8778822b0e641cb8646820b0e641cb875e80fb01f46e240f5915e159440e40ab9af63142041c5f905ae144c30d404d8c2605ba00fc105003e2174041804d10fa0b5c07a866910fe37a401280110032008c32182bb16f6213417f831f0fc618bc62a80aa81eb2174340888106b221f416b8399072e0e0c379876b1b0221c407a86470bbe2d0207ac14902790136082801f0106013442e887d05ae19a443f8169022a18743b986f501ea1f8c69582ff063237d441c40f5820a21d400f885d01060134334887f02d2045401280110032008c07a84af015503d607a810f1b321fdc1368164822b21fc08a887482d3123442e866910fe0e641cb816906320c1c41c884d0c2e2f0a0b4c87d10ba19a443f8d2505c61f8c0b2c213104d013642e888106b221f434082d7009a220443e82d707d60e5c1f1813d029221c46c08767148205945e688390602213409c84d50fc62dd45c2887282cb0bfc01280110032008c055831706360c1441c8811109a18442ba84a682930bfc01280110032008c3758df501560c5c41c413d8732009400883970032008c246860f0bea18b44268301060a20e407d80aa8107007c08286850106007c08286868107007c42e810510fa0f8c1ed843f07320e5c2d183370c8e184441c814919d61dcc37a83010dee2d445a683d31721007e00f866d003e19dc00f888110f621f41f683e302ca020c41385ab0b1e09bc13587f71022145422688791072071c67587670e7a2fd428f85e3001d020e00f813d07c604141ed843f0322020c172816883230f6c008833f067a192404f82b28107007c08283e307b610fc09e839900220e5c00c808282cb007c08283e307b610fc09e839900220e5c00c81650322020e19b8647086212c404180ce83230b941cc83970c8e05a20b2c01f1102041443d83e307b610fc09e83ed07320e541cb88270b56163c19b864708622ae40b281dd0a2a14ec279860d03d614641018a6c82cb318c089c2c1022504f600f8265052e0a1c14a887b104e1fdc0e1832d109a0d6c33688810b1e01e63138d390d9a092200fc87f003e21f403c8287052a05943fb86e90ed6340203cc079003e19c41b6813d07260b942a18399072e0b0c160846f0cba149209ec87f003e21f4338887b07b60db41f681910f3e04f42bf88110aca2c2a0c8c07910fe041443a8475022b12ac438407990fe007c43e867110f60f8c08283db087e0db41cc807910f22de4413848b022a1fdc680826f03861d9c0c886e500d6059406880cf18660ccc2184165904e0a441c78811062205263be884c80f3007c082867107c60f6c21f836d00f20454245413d85fe009400880190046110419d8839030e02aa08ac29507da0f6c03e8c33019e034421882310afd01e628d801f0ce2150a00fc87f020a21d41f5801100320f8c4408621022a1fdc00f84cf10e612fc09e887910fa19f42fc82970c321d9c5fa859504fe37546e888270fc60d44426854b04c20534057839301060ca403c413d803e220443a8873097e21fc310887d0cfa0b6c2cc861d104e1d9c1b18e7a803f21fc440862110ea04f443c887d0cfa0b6c2cc861d104e1d9c1b18bf50caa007c25d86c50fc504f643f88810c4221d401280110032008c43e867d0bf20a5c30c876717ea165400f88270fc639443628261072612ec6e884af109a0cac055411590fe2204310810510ea0774172811510f614bc43e85f9027a05243b38bf50b2a007c41383810fc5052667586af10721e7c0888008827b21f42fc8873097e319c310859504fe194441387e30b0a18c208ac1050b6219f2082c105035221f408a8881027a0b5c16e82d110ba1e7c41c867908fe002443f88710222043c43981650fc504f643e887b110200940088019004604f442e82950cf20b9443f85f90c42186c3b387690dca2fd43a98b7f104e0da41c982ff0c7a1594408844106520cec426868f01560d7c0a482ee827b21f443d888107320e5c1bd867f0c3a1d9c3b9873d0dca1bd40d681cb109a18b409e875f107104f60e5884d0c5a0bfc44083ed07c60c544088331027a16ac41388770a2a0c3c43c41cb86020c0c41c844d102106b61ac837d04e209dc41388110662379c4264115835221f401280110032008c335867310fe21742fc82d70c361d9c3b487730dca1b6c37a81ad022a0b0c15f82e105d220e43cf8319080e)) (q (ReplayFast.packedGroup 6 0x7c03f8009001e0db461980e707b60e5c1f1876100b6034411884fc81570cec5b9405b87b60f8c3b080fa8013003c03c8295050e0a4405580090ce60e3c581877d00f2041413284ed01e617c40ca863900b612ac36b87fa80b7222440a87f900b620a2079c079020a1df419280f3090e390c3624105820a22d2079c011004a06e419080f310a612ac42740098522009414a800f00f20044173838f0efa2c0c2768009024a0ac460481b881cf19c400740cb819622343ec84ad1139032e17a85970f8502ae1f683db052e0a442bf400f8156007c21c80cb001e03ea04fc0110046040404f8c42801f032c0558079003e120c33d8295050e0a44073856701ea14a4082800f105e1594403400f8226159441188150f2e1884083800e822722cc44387a3115218842ca81078f0a37b2082c803111a20cc41081970bfa016a073c01f07da0f8c2d58b2d01ce0f3c21c80ef81320322073c01f08720fb41f185ab076a136405f84df01cb1bb40c140cb803e0f3c0558079003e10e424183ed07b619ec2bf82910af2141c077844107c614a42d2853709e6034426f8477013608c4089825b01961f543d587950fb61ed43d987c506c60be2065c023002204040728ad314920ef456a40ab803e01e4055867d052e0f3c0a440b185860b1a055c079087619f204fc0110046307a03cc0790796007a03cc09f015601e434285d3019501e6058867700f102c600f8081052a05a203cc01f020a0cdc1c8838b07da0a4414383e3015616ac03c809f003e0ed41cc839501ce02c465880bf022a1bb408384f30c1a14647168bcd17aa121c2328a4f005a0e8437c87031a89041e1f683e3050e16ac1488399004a00441cb81b91d221494164846f05e2059459d8b3d14c6041c59f411587da00941f185ab076a0fac008801909aa133c71281db0a5206e457c8a4d15fa2bfc083c4951c1102c61c8838b07c602ac143829100f20cfc04f801f07d600940088019004602c426a84cf1c4a045c23d81db08e614a40dc84091b360324080842102c102c614880e7050e007c00c83e301621b1413340e7832a09fc6cd819c816302c41f68291050e0f8c05585ab003e06a403c809f0172041c2438bcd0bd62a4459d8b3d09de298a058c3ed07c602ac14385ab07220a4403c809f0032039c05c80b10d8a041c2438115021e2f3409885eb01c209fc0ce86cb099a1cca08ac6c31125041e00f8079028e0ed422787771bf9039e0d4801e80f3027c05583eb0046039c342810704ca16ec14a8287071e33441968c5d0fb61f443d982050f72163c1b18078820f007c082c33701f70f3c3e040e7866e032e10985df0f81027e01180e70196007c04f83430c2211f4241801101fe0ae419b83db003203ec6588a770f0e033a07dc3eb0046039c065801f013e0d0c308847d0906004407f81050c5a050c226867505720cdc0ca86790e1a0acc38b87d50f56072c14185fd040a2f62073c0cb013e05d404d80e70552082a073c01f0196027c04d8343028e19d4226820d0c22136405583b50c6a0fb41f5839907c633b419b84a7056638ac14185ab0a7a149416482c509be1bb40c480e7180637f2073c2b31bfa00cc64981fb09222da204fc01f0156032c07380fb0cea008c241801108fa03fc35983db013e18441f58115056a0b84082862d02861c5c0a887db0f5e072c3ea87b90606317a07dc0cb01ce007c00883db013e008c241801108fa03fc35986110e1a1eea073c0cb0c22007c24180ab01f619d433c80e710da217c434879d10ce37b43b38bf50b16212c316810481cf032c1a286110cea0cdc326861f094e19e407d801f090602ac23b84df04261f0458181070532039c2f8833902720dd40578cef04c504e6398872d0606215442787df10a2344c3f9410783fa0e12073c7310e5e0e6401280111d220a640dc8b7704a6376c2c283a50ca61cb43c583030ed621544278ded0f35032e00f84830022008c065847d0202039c1a38b7281cf007c10984df0cf219d40118483002211f408084770196051c26c80ab076a18d41f683db073200941cb83e301ce14c429b85a5037a15f437686471606041c09c872b030613e40c2871308562be20c2c7290df612d4655849115b9060e5938a5b01d3125421540e7872a0e6408a8e2d035a38b41f683db033a15f43e08b31053232d408340cb803e120c33c80e9019618b423e87c30f6a1eec3ca860904ba039c36d876919d61f52065c0e90516136400f83b50022008c07e847d01ca060c33a86410c7e06140a88cb1032202fc06541919582053c5a041838046004407e80e90516060c0c2c6410e45060e00f8023002203f423e80e501d218b41458679015619d40c185b90c8218fc563814f16a1060e07288b31086219c12488870c121b7a074c28b0cf202ac00f83ed07c619d407485ab0b4a0cdc29883cf0032008c241847709be1f04175824f04a6060a074c293051619e4055801f07320e5c07482c9058a30d419b86470c1e084c23b84df0f8206140fa819104c22c0a074c3990a4a19d41498679003e0fb41ed802500220a7423e82a30a6e0adc04f81070afa06f4074834903f10ade147816885470a8c29e429d8732149400f8081053a0a8e3068c34853b19d429e429385160e641cb864705f50a2e1f5802307320e5c3238cd084cf02c40d4c3cf0191) (ReplayFast.packedGroup 6 0x16c4202802b032a10041dd806b084a2c5c5cc86930d221a5437d87030e2a0e84655839f1c2e35142a68e0d09e62b64227851b08ca136403f839d1a5a14f424380d902fa3534193812d05961a1c0e4864509e103ce0158dbd03c22c02074c1e11a2d03960358425019e0394073c02d160903962ad80e7045e2bdc07280e881cf2c14200855b00ae10141dd842501ce03a42d8857d0af6154c31a80e5008a30ec0a3872703ba08040f9806f0d261a4434a87290df61c0c38a83a11a8a0f44706846509b201fc0bf8c1081d310141dd8e351b7a386c6a18a6b0e221c54303845509ce1c0c34a84fb1a8a0fa439d810905b22eea073c4f30a16386c072caff0b6e2bca070c1b903a614f2069c16d02f6034c57340cb89361974065852107e10346049853e8197312431f8cae8157107c0df865d18920fcc1c78391036e093c326846d032502a62128098813f02e404c8a5c8137108c2e1855104a608940fe8e22810716841bb4081812635d203fcb131656135c5924079867a08e203bc3bb172d016e04281e91ab101361fb83bf17dd007e6038ae68033197c2d540119c2e3a54613400f8206120407e40038a92000c2b540098b0600440048081003d002600f801900f2002434380110a620ed41ed83ed001e01e400c857907c6136421c84df00b60a3c14285670b520392011c4db1aa5004600c800f00f200241cc867f0a7a2de4008886311461ff4416835504da16fa008c399003201e4004867f001e14f45bc80230c02004432584f90ac2219c4178199115d004600c800f003e01e41ed83ed0af200441e78a5a806f10142a68d030761004600c807900121a1c00f801109b20ed41ed83ed001e15e45938025880a03a2011c399003201e4004867f001e14f45bc801f0d0e11dc241886b100622d43d3889510660b4c70e810906aa070c6794019803e174c2ef805a801f003c299801e801f003c03c80090152007a007c3db07c61d84007401180f2002400f84390d0d003e03c800907320e5c00f85370a521a1c33f848308ee003c30a818f1786187c32d8659003200940088869100222bc3d2889310aa22ac169810906e20d4c0e28bb080231b742ad801f0a6e002400887f50fe60c1c04140118bf21b742ad81af041a185400f8483076a13cc1f58011004637c43b487530c7a339417f8e27057203fc04d8e2b074a37f4026402580f20024435888d0f4e200c45a8895115a216416b85fd0d5e04240e28d86803301e4004801f0cfe003c0c7865b0cb21bb41cc83970c2a2f0c34384d90a5214dc1da83ed07b615fc03b8195079e016c0c1826501ea00640d1876f0ee61b1c37a8025006e200c36788ac806f1594407880d06e21fb2012c7ff0d9e22a200cc88d110e159440a400f80f2007c00486870cfe120c294853707320e5c175800f1786141c01280190ef9009603c800908a500661b9862f00f2007c23b800907da0f8c33385a9003205340578189069e0b241418258803301e400f848300120064011811b004a093c1a782fd02ba0aca012c13f06dd003e0118079003e00243438483002204041da84f3004a003c01b8b4d06960d340a3809b199a2a7201bc02500f2002400f868709b214a41da84f307da0f8c01b834b069a08340a3809b199a0acc11082830b522a843a58a95028a2e8a01bc07900121a1c26c8537076a13cc5a8854d0e261bec1d0807f006e38b410683390e962b9203fc3a1174600dc56d400f804a008c03c801f00121a1c24180110202136433f8537076a13cc1cb81bb001e2d345a9865b0cb21bb421587130df60e8401b803915b5009600480790611003e03c83ed07b615fc00f8231044e0132004c009052e007c2e9805a801301fc004807907da0f6c00f867d001e2f540128579013e159c055805a804b002400f800f17aa01e40128291013601361ed83e30ec2140a012c61307da0e64012801100ee14dc0da400f801201fc00f848100f2003c33e839900220e5c01180cb0c2601345e180fd0e1e03446768325160503461f68399066a0aac03b40cb80fe01e41ed8009003e003c33e83ed0af2032c068838f00b503461b68b5101a203845c083250f720a4418684410f6903861f580230efa050a068cb5107d60e641cb8023064603440a18bc30c2e12bc41f40d196a20c4c5c084af10a5032e03c85670522007c1ed83ed0af2016a055c295050e3a345a8877d09d9027e148833b1b1d003e03c88b500f2002400f800f0a72120440187a70a66229424e87670ede1da43b8873d0e721b1c36d8bc50a5a22b40e284e7182a027c231847301c2169c44a409f80f2200c45285fb05b6007c1da884703360a945c88b6f1c2613ea007c01f001201e424087a705ba187403c8009003e12043d38473112a1dbc3b88bc5001e211c23180e10b4d003e3ac86c700f2007c0048473112a12043d3810905ba01fc33e836d11620ed444e844f072a17fc04f87d90eee032c40180d10156026c0708461099a04840078c35032a0784452865b14d217ba068c07910060fb41ed857f1042065c20a805b050e20ca065c07900fe002400f84810f4e11cc44a8109013e1f6433e836d07da0f6c14a82e507260cec068409f85ba047a03fc00908fa007a007c19b09990026007867300f2032c007836d001201fc04f807901ce0f6c00f83ed015603462bf805a80ff))) (q (q (ReplayFast.packedGroup 6 0x135a01bc4db01962962015c00b149d00960058a4f195a2c2a008c00b0166293a005c0510016009401b802b007e173402b83bb008a08740088c99196d011601b8a7c807f29f42078b04806f0144015800b006e173455485850776012c7068b09083e015c20283bb08561364312865d07de1354267816d08ca02943548d44806f02d4028402b804a002c02283bb161a38240368aa8804b2c2c012800b00a2015c1dd85d70056142404c858510161544106803f0136029c0548a69184e32dc34c81dd006e32fc2cf853c8137015c1dd8a6f196e07742f3409980d6109402280c8805701442eb802500160eec04c85850aa200ac106803f0136029c05484db14d2007458f40a98776012c6c140a78776189201fc4050776110c28d8e170e0a1c1c34d8715184e10ac2ed8a68805700ac03584250192175c02b83bb04a6108c2218cf90a36385c38287090e0e1a6c37d86970e2a01bc0ee82990cda15ec27983a1150638345ca803f163d026601280510776026453e801d1609026e537801d155d0266012800b00a2099402b83bb084a02a46fe8b2303fe358405385bd09e61c2c3ab8e4716361d0460b82190d3232dc3818c151c2d01b6043802b080a0eec38987110d4a1c0c2938b8f187e385c6a28dbd048a1644123810b03c60f5c673809a8097021c0158057080a0eec38987110e2a1a943818695171e30fc70b8d4500de071c1b0810b03c60af437186bd0e8e147c27483d71aa2125c0b9402580da014400580251616161402585b1011600ac13283bb045210042e28c9d0aa213cc0538099015638343128b1e8157002402b83bb0e221c5465f80370d2a0f942ce806f03ba3882053c02b00ae10141dd83a11af21be438086fd0e061a5c38a8e171a8a077c0374099816a2aba012c0510016012c2d8802b00ae10141dd8425014e2c8459680991566021c29380250d221be403783a1073e077427984a50a7a146c70b87050e120f5c3558589171d029e2008051045216c402883bb084a2c145868099155235a424a8e0d1612036456580ff1955012e036804a81370af424b8cc280db32a4585404b8eca2c2c58285d7092900fe6708ae68017002c01f845d00a1011602880a9161900fe022800b00a2099453d804b154e029c106803f15fe202c5e9403f808a29ec028826500962a9c053820d0052002c02b84050776115c57e85b3007e3822025c04514f6002c02880a915fe094c20283bb07e62bec0258ac909b610a2025c42304a6012c305850d1846336428d864f04990116036800a806f015c35287031ae61d1470b400b960a002c01b805116161adc53e4037806e002c028806b084a026c07780448137032403fc09b1a090116112850b0bae0eec5458cb315b201240704037801603940288057077629ec207801d15fa02a457f84430a36385c01b87050d361bec60b84ad073d002e582802d00a201fc07985b101ce011411183bb084a002c2c280990b662acc08180e08017014403f80e701e616c411183bb001602d405584951c1a041c58440ab83fa0eec24a80251c1a13640558ab0820f07f462481bf0c4a06dc1c785590c99002e01685b1008a088c1328057077602d455a80e109e635e41d081eb05b21be4352800b1ae503860fe80e081e7099458283bb080a1d9438887031a8a1c5434a87130df629ac01683e91b7a0b6408481c503ce11ac36440e787762bf457b80e70b6216cc57f8495004a383426c8afb037e0fcc1c88253049e2a9c2368d930c49039e202802d077629ac6de829f1c3501fe0288af1008a100411485d7191e07f46d6876c80ef16e4585405181e601fc02880e7160200ac0458405077601dc0f086951b7a1c542dc81050856136c07dc0471651039e03f805100db382c5784051880a0eec2128051005601b45878b1508622b0c70884f915562c5c6c58e1b162616c40f7406d805610141dd842500ee078434986910d2a36f437d87150b7216dc2158b2108620e841cf86f11565014658080fb01ce161402b83bb084a01b42d885b916422bf42188ab300a20e84655839f004a13cc56b844f09b61bc459486910c4a03646248be70c223112036c58500ae10141dd8dbd0eca29ac0f287130e221c5437d87030d2a35140368109160a15b470d40fb81ce03ec082c5b916b903ee1dd84050eca1c443818d4500ae1c5434a806d02121a9438986fb1b7a07945358425160a10c470d8dff0d621cf40f68c1480ff01fc079c06b097903a60498c2481cb00a40168a8281a32c8c0688a8280ff32a403f80e900561614200808b00ae10141dd80f3161e039438987110e2a1bec38186950742385c6a283e900de305408481e309e9039600485511c1a039458940f381d200ac0ca8405077601ac03b86930d221a5437d87030e2a385c6a28e0d0856146c23280f309e60e8407d8b1e81e7100464d823101e503ee20f865d07e103ce0798b1f1cd20c9c0df40f389b216141d0839f089e1bc40798ab1083e032c09b40f38b86154421183f10b5209542cd8dc5090d03a600485510802022c1dd8dad0b862bdc01284db15f6039620f80cb07e901fe65480e500fe00ac59180e9161d01fe07280f300fe03d407d410389e60e8407fc5270df103ee015840507762c5c55a8b9903c20144348869503d60e7c378875c80ff0394079807f01eb16dc580407f81e6) (ReplayFast.packedGroup 6 0x4ac22f860b0eb62f041ef81f70a6a14ac3a184890596260402d4037807e02340118011001600dc5288b1500820f1c07583a719b62c4c22786b5159900de008800b004600fc01b805f0082108c2028cad00762bf410782030aae18ac3c38e6f089e325409d847508fe2b5c35a866303262ca201dc041195a14341e3805f0126108c046803119961a8434f869b0d822e9c38980510b621d8c7278127027607740978073084e00ec56b8077089e0eac24484f30316016a03bc1530d6a12e46178b2880770104286808d0c1613cc01d40738856383426c8e611651014634d87130d421b546da8073165100de2118a5b07fa01442478bab088e113c5248037175100fe01f806d884a000c0664009801208d2034c0090951016e004811880a300245cf404b80122e6a023c00907e9009e0048026807f00fc58040438a9216cc0428031043a179460e86990d3632446bb403f801600440118025007e024c02f80470a22083c3c38e6f1882113c23f847507b20f740258043005e2b2a025cad91a8e1ad434c8b2b1716034c268404781262c3402380310085011e0498043005e2b24305863309e6092a021c5490b72021420283af0086369a01fca5114ba15242dc8093010a101401f8a4d0a22182c524802f1a96351c021cc1d00d21a6201fc03119960ebc35086990e9e016a012c02500230044011803f0022008c5828043008b085c58040438ab610942188ccf174216e4555403f8d6e2c1201ac3cf0a85004600584250046004401a803f164100d65828023076e004452183b70016010c00e83b70b8e154422182530846146c2d5864f049a176c52c40119616008c0018011097a026c01a403b801200f402f87631caa077409780d5033d00d62028035161e00ec04985c30c92011457b80311802136c6248b1e808b08b46d1403b880a0344018802f15ee07345684035806a32cc01d8acd007a04ac022854d0e261a6c37d8d3f1916051c576801e808b10940e880dc80770f3c20280930eea358c60184f3089e13643248c19075a0cec03d4035880a32cc01a80f5079e2c5c56c80930256358c601844f0e3d00d6019840501d2350c301844f028e007c0a98c131599004658280110006002c2128023006a00ec01fca5b147a114201dc03b007d010e1db800b084a027c00e403f8016294c212815709a6291403f809e806b293c01a8acf076e180c5678ccd09e616c401f4035884a00d4066403f8406386201cc0171c9900d602f8e6e80232c14008800314fa00ac56783b71a7e33343bb86030d361c4c2a684d90b62113c27983cf1759004658280110016008c01a800b007600e452d403b876e290a01cc3b7080a002c2128a530432055c60184d309b6291452c85db013d00d65268af50172055c2698aa68047000c53e4011800608cc015840514fa2c045828b0b0066024c1db853f0eea39146018ba1161a13cc2d884d915521544688805f0ec6136c584812b1caa08245404003800602fc015400380062c02003c3dd1501000e0038011084a033c01a80030046014401d83ff00722b9c62084a10a1a13fc1798641099100e61ff8c83008e1ae4565402380a2008c01f85b10b722c841db806d008632ac01c8ad71d422bf201fc15d16162c141db8e3507a61c4c3888af10df61a946e38cab187e0f745c98aca804701dc57380511616125c02e840b010e2c141db80231c6a347c1e98b090e261c4411f8af1083e1bec1eb86a50e0608ac6558547187e353c6c28acb02da146c232815f0556048c2d781291b6e315a001c035007e01441ff804515ce05742b7820d08b6000a022c051092e021c04c8b0c806b32b45f8803e800f2c040258011084a033c0228007006a01dc0288b0b01120ed432b84f316061c9431d85710e9e1c646da80478116011c584408988160ffc216871317f22c0c392863b08b615c201ac05100ee00d2036c3b703de362c594404399560e7c0218ad6806b2c0c04d8725081610b4389871117f21bec3528703187e2e3c6a78d8502da09045828b0b195618ec6278acb0ae2056406b84f704be119c5844007807e001c1ff8c4109e600d4001c105161a000c585403589262c2a003c3ff020a00445568ab51566399c10a874d0e9e1afc38c8e09076a30a46208d6d154e13cc2278c83154a05540d08007006901160258011084a033c0228cad00121004669806d0112026e1db8b04811300242008cd30aa2170c0d987130e221bec3528cbf187e0f94582816d19563434565406d80222abc55883b71c1a1c4c37d8cab154a056461d8aa700720e7c021c44f0256010a028c0111551012e0088425019e01440368b01195a0044573804b1606053c24b83ff0792026c04486b919062b5a04dc5b9042a18ec2624089811603ea025c497155a2acc0a785b9009501b65808051002201b45548b050b0a2b9c1db849716062c2c249814f0b7218ec71a87130e221ca45fc84b7096a1bc42b8406d80a200445548ae7160a0edc0118b090aa2170c312402382e2008a028cae70112004421280cf008a00fc1ff8051162e2d0458a85b3092e18ec2a48d590e92116c2b44051880a00445738089092e0144036809989321a9c6908b0a80db2ab43908ab280a3125c0828b1b165a053c025c2150c760f1c2624045802210940678cad007f00442028aa9161a2c1458084990e36)) (q (ReplayFast.packedGroup 6 0xc04e8011160a024405080c7083604ac27187611aca342c1ee845908de045c74f800b1d4e0062005c0350066369c00f4005800602740488011000a0314005801b0d3216b46138a548017000c20d80110142002c00780128017000c002809d018a028403f8c3f0d4e1a6c52a8029006d0016001809d0022031400580050e7e006601a8d3e800b028400e80250032035c0024025814200741dc80251aea00d634c801b8e061a9420d876107be138c208805d171e08fc2d485ab0a36148c32f83b319ae11946384019879607f468e84f30032113c6ae81c080330f2c0fe85430a46106c3b083df1a1614140928cd7049e0062002c3b915d234fc00286988017027400880030016004e1e5841b09c60e3c3b086850d0e0f7c32f8e7d03ea335c685845900be0a146b7400597d20012005c0330836024405081fd001e387c279800b089e0e8c38086a3006d002e11082ab009206d40c6807b0a0a02540928cd7049e0e1c74340038006027404885868007010c001809d01220044050801d076a004c06480d9007a04ac103800b0036100c01a804b02cd00d66648e788037081c72a8061025602d400d8d97049d006e72a806100c604ac005803d013204042308e7880270274050801d027a0274050801d076a000c00882071caa005c0958013007a3a3c01a806d09d6146402d84610911000e0218003013a0044050801d076a04f40fe80d9083e155c0958e6f0016018435d85f5188a19842d58251050600e2001c09d0022010c050801d027a02840fe801d076a006c06580330822155c0958e6f0016013c03180610d76000c0ab8b8d02da39fc3be84a71b95000e048803b00062e3200dc1fd0122088460680171cde0322007c0d70092056c1558cdf1c62006c007847f01a9014672b8181150100e6095804903e22f0401c8d5a804300f424f80d7011e107c0ad8e9f1a9201a4010404b809611840288100813b29f4055803e8057028407c40118022005601f83cb007e106c2ec4011960a00fc0088015005601ac050809b07f6031a008c011002b0054570803f005612442e5841b079600b41dc80a30d221be46af83a103ba36e200ac02b013a0052054c091018d02761dc8cb2802b00ac01f8015013a030c5434015805600fc24885cb08360ee40518014813b01ac1e580a9013902ae1e580a8813b0284063409b8b9617a2015ca4f00562c1204bc0970d321a9404e402b959600fc0558b0b01360f346a3802b0d31026e062809b078a1a64381821702de08fc1e6805d0822106c2e584e317de0f7c72785ab0b52197c28d83b308ca049c6b2409b9626054c22a8beb1a8e124404d402b8b96137420d80ed07ba0f7c01540ab807e030453e402b80ba10443528703187e2e3c0b6823f005502a61fd8bee8147104404386e10a8e32fa036c5ed1909002633283df07ba0f8420d8009086a01b4144409d97c20f7c2e784e10cba1cd4051809c808f106402340758486024c03a4025804a02aa03bc42300ed006e0ad80a8801b006c00640d587ba10fa055c0ab14c9034e20d803e81a327544c6827913a1033e1e08509055d000e001814a8197000c5a640bf8006170205cc003164d02d61c68e9c808f127c02340b3883e197439b401f803e34fa055c21f14c102a674f8ce919aa337a052c48d014a122a053cc2b0dfe32aa042c08518ed0296222805a813f021424c409b8d321a7c0d38ba70abe381a041c68701061a12044c9b504da26f2010c5a900da2f2a006c0210019021635580888047154c2aa8022803f024400f400d801a021204cc41f054d0256024811c8113021c07b40858896016e02d846e80ff2c7c1b38aae80f70034729407380e624b4475826d122901ce039827104de237a039c8db04f22422036c37906ea16aa02fc60f0219014630a85448087000c58e403b86ce00ea020c003168900fe0018b068077000c5ac4037957a2b9a018c00315f100be0168cf7074100ae3c885a8804b087431b4023992a2eaa00ac6f9195500460df828707e5002e0068cfc800f09bc4d8400189e60002001c007005e1734008802b0792081c00185110a89000e003802f002200ac0118003004a01042868cad01720ab400a800b012a1a6434d87130d4a02145548acb171e054c11f85d11612037c206855d1b69005665682ad0b9a0f2410380b90082320c22f812b17820f6400a806100c6306c0808147012e1a643528aa9171e08fc2d58a710532086c11d402f800e00ac10380110a3a00940118af100862c32003c00700d9002e018802f1591001e005805114a2017c0088041007e108c0118007041e080c288862b0f0e39bc2278c41027611d423f8acd0d6a0f7412b83790dcd001e028803f0022002c52880410a1a017c1e38037004602142028af3007600c42f28acd0d321a6c0a98b8b0e26001c21785b10ec6393c093813b025e398c589858101bd001e2868423011a109406e80d3000e325a028c011001600fc52783c700a2080c2888d1c80a300440058023007e00dc52780410126101401d80510062332c1d786a10e9e1b5426d85b900e613cc2b8863518922c22039c3c70846303c2e4807280ef16ac057828880e7347429d81dd0a4209f41c48c9480a316e40498423011a2b2428685171a961a6426c84db17162bec32e8c9701a60a2201dc3c700be0104211808d1906) (q (ReplayFast.packedGroup 6 0x18d46d0400b803600ac027802d001500361dc800a8013306400483cb0cbe19643268bb30c1a012a003c073068e0034010808904f2001a010c98b130609c44c2401d804e00fa00cc0191cd90046020823f04f600360118011008a02e401b8211001a00c2008c0250045002e21a8433086e0f74012800b006a00740198039005e008401e899b12ea09d44dd8011066224ac4f78141026900f613c8277130e25c4008833111c2050409a8994805f267413c8a0480430fe42198039004e00d40298437086a002c00e803d00660f74012804d03ca09e40f089bb141e1a0c01084af125500864ba85f713de38ac1ae82ff068227a430282a10db21a3437287831bae37ec2558133140e280c0178163034a06c4010404d88660fe4012801b1342016c544804d164100e62198437001600d400e8033086a0f740128a0b133e09cc34389bf12ee00441988933028204d44f8401186620d1c715400b8036009401383f903ba00d40058a83164201545f6400b8036009401383f9086e10cc0ee800b086a00cc01c80351616016400880930d11016601a85b50d0a13cc2b1853b0b422a2c02c8b2280b7009c2b08011184e015634e869518e50046013802500360044541405384ee2c2c2b28a0e807308fc0ee8a15141625dc1ab80391436008c072803504fa1b4434d86fb184e36ac541403981ca00d411f81dd004626fc13e8331089a1b4c4f889ed0d2a0c04166806f0dde0dfa005c435086610dc1fc83df004e009400d803914162754343800b04d200d2005c9bf005e06544df844d13da0b3431a89d506aa07740728a190016014c613869d0d2a01bc02a876719d5014e5448a83151628fc5438b91014e1332005c0e500a62a24541800b08aa1332029c035184e1a8434e874f0d2a1bf45d2806f00e22c840298cab0d16358a01cc435086e00e4343404d8956358a01cc43300b6006c1fc8a0d13a20174504852b140e00e44dd826b0ac602fc53387568073016c219801b004a0fe450689d100ba28240e7844d13d200e417f834717220dac495819501c6013445f405d8b1a071c01a826b137611344f48ceb0ece1cf46f9851f140e13940d58e3c80b710cc21b83f9004a016c02e803504ee26cc0ec802f1365017602d843313ae0b5c0e78435086e0fe40128687006a09dc4d9844d139a17fc29589d31c3a1da436d805d12160d1c5b8816b032a11a202ec3171722061c0ca804d1179016e1388034803b034402d801d1415016e13782711335015e0358130804f009c527400989c60022028c0d30b51012e246854505d214ec24281111705005e041867d00960cfc00b8d88800713cc001404f802a1d82015c0150bb100860788020804700ac0114017805601e2000c01700010136015807c809700ac058404982f20002023cce300010116000802b0861010e3b1800080831d54000403d815a000201dc065000100e60158238806f00ac020403580562c02013c0bb000100860108026806702bc000401b80020fdc00d402f846e00ae015803e805b0ee4590402b817a0002012c0b70001008e585804514f900860468000803f085c033401d84da267a00bc5cf09c22f841ef8016803710743b0401998b2020200bc65d00ed005620e80008027000405b803e80230ee402b802e801f17cc6d2400d9c16010a000c001155100161e58004801739945be839e8013177434240058bba150a000c00516160034004803f00020fec005800f15f5002e008800d007e004c005800107f6075452c800f88321d82006c00516161244009809f002100160088265007e0004004800b000a00342ea8ab70796138c2ec8e7519463534118828d194d00360098001007e381400584f309321a9c37d8a4f160a00b40014009807e00040068009000200fc0618b0115ce125c009809f1615003601f80010026002c1fd8b35001a12440078011082e021c00a80851615005652d872114a5004601f800101862c02007c03f0002002611784e30011003601f800107f6022c00683e70ec100360238b0880170004060803e80130f2c0054001800229f2001c3b907410006006803f018a0004580839b0006003c24c8b0c8003024405080cd000200540048ad1195a2b5a000c00d00220014004801515a22b6400083c2802b30e4582401180122b3461c8b0e801b00fc0068c3900122b2a006c00d149e00ac582400f8d4e1a6c040400d814202a2004c005161a004401f85e1001a02840078ab701f22c1458480cf00461244227854f0c6a0022007c00d0022028407c8b0b0a920054582803f002217840078b08802b351c14d869880232c0420b8075001b293c0068d470d321a940088013800a2c32008c4991601003e1fb83bf01d90036062803e80170fe468d85d50a163282004c15307510016001804d007d000e2e480150006001404d800907be0f7426e83cb013a024400880a1037e2a0439a80b300a205dc143823d03ae035c0108c33007a36541c980fd08c20b943ad81471cf200e4027820d012d0016002809d01220284063809d0122000c005801302ce02840028011025600f41e584e3001e342c5e780a5001a005c07e8e6f0eb63302009c005013a024405080c70022027400180050016106c04880a10256138c3b0800f1a160f7422c846108de02c408b80db094e1a1a007c4e3018e04ac638400b800a) (ReplayFast.packedGroup 4 0x1d0002000c0098028800300140108001006a00640018026800b00d40018019004e00b41ef8021004600d40088bed0d421b54048801b0ab6010c003802f00661114237803b0586045c006800b03ba001468e85210b4200e400b8014800f008c01683df0086000c00d80350022156c00f8037001e366402b800505ce30640048083000d003e0108003004600b41ef8043003e00dc01a801117da1a7c5d386a10daa1d3c10b801b0ab600ec161810f02220034005848503ba113c00780051a3a2de42798c470c6a0f5200fc125025a335c023852300a1000e009800314f900660088bed0d421b5410b85b5003e009427981dd0061004600c802b00590026004803e8017002c0084015802a321a007c015001d0006000803e800b001401f4039802a3222006c00d009100de00a82f68067342c01f40319cea00fa017cc71007d00b6027803e80570fe401f4029802a2a6a013c01516ad009600582808047177401f4021879600fa00dc4e3007d006600d8021000700fc01a8029003202040ee869d1cea1bf40014021802a2d5200dc03f004a2a8200ac01b007d003600a803e801700fc005801314f9002e005801b1609002e1e58027006a0dec0058b0d001a2fba005c0931aea1a843a7800b174a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20266 : (runProg 6 (evenMask 217) (s20266,get4 s20266 0) p20266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h46 h52 h72 h80 h85 h99 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6297 u16 16) u21 21) u80 80) u85 85)
  have u89 := (R (R (R (R Z6298 u16 16) u21 21) u80 80) u85 85)
  have u59 := (R (R (R (R Z6299 u16 16) u21 21) u80 80) u85 85)
  have u123 := (R (R (R (R Z6300 u16 16) u21 21) u80 80) u85 85)
  have u35 := (R (R (R (R (R Z7414 u16 16) u21 21) u80 80) u85 85) u99 99)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s20266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4304 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 Z1030 116),Z5707,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u101 Z1941 101),(R u57 Z2951 57)⟩,⟨⟨(R u72 Z186 72),Z4588,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1227 u8 8),(R (R Z6935 u16 16) u80 80),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u108 Z2264 108),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z509,(R Z5099 u124 124),Z509,Z509⟩,⟨Z1501,(R (R (R (R Z7411 u16 16) u21 21) u80 80) u85 85),Z1501,Z1501⟩,(R u116 Z2571 116),Z3641⟩,⟨⟨(R Z771 u80 80),Z5312,(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1630 u16 16) u64 64),Z2804,Z3877⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4364,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1132,(R Z5808 u124 124),Z1132,Z1132⟩,(R u101 Z1999 101),(R u57 Z3106 57)⟩,⟨⟨Z300,Z4680,Z300,Z300⟩,⟨(R Z1329 u25 25),(R (R Z6968 u21 21) u85 85),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u101 Z2320 101),Z3378⟩,⟨⟨(R Z589 u44 44),Z5132,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1518,(R (R Z7450 u16 16) u80 80),Z1518,Z1518⟩,(R u116 Z2621 116),Z3719⟩,⟨⟨Z908,Z5380,Z908,Z908⟩,(R (R Z1735 u33 33) u38 38),Z2850,Z4088⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4448,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1154,Z6721,Z1154,Z1154⟩,(R u57 Z2067 57),(R u128 Z3188 128)⟩,⟨⟨(R u72 Z392 72),Z5057,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1380 91),Z7176,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2389,Z3495⟩,⟨⟨Z668,Z5163,Z668,Z668⟩,⟨Z1543,(R (R Z7567 u21 21) u85 85),Z1543,Z1543⟩,(R (R u116 Z2697 116) u124 124),Z3787⟩,⟨⟨Z936,Z5474,Z936,Z936⟩,(R u116 Z1856 116),(R (R Z2885 u52 52) u64 64),Z4154⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4524,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1199,Z6795,Z1199,Z1199⟩,(R u108 Z2159 108),Z3251⟩,⟨⟨Z459,Z5078,Z459,Z459⟩,⟨(R u91 Z1422 91),(R (R Z7222 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u128 Z2469 128),Z3575⟩,⟨⟨(R Z718 u80 80),(R Z5184 u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1570 27),Z7649,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2764,Z3840⟩,⟨⟨Z1001,Z5579,Z1001,Z1001⟩,(R u101 Z1893 101),(R u116 Z2904 116),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4320,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1035 116),Z5712,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u37 Z1961 37),(R u57 Z2956 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4612 u124 124),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1236,(R (R Z6943 u16 16) u80 80),Z1236,Z1236⟩,(R (R u108 Z2273 108) u124 124),Z3322⟩,⟨⟨(R u27 Z522 27),Z5104,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1505,(R (R (R (R Z7418 u16 16) u21 21) u80 80) u85 85),Z1505,Z1505⟩,(R u116 Z2579 116),Z3651⟩,⟨⟨(R Z775 u80 80),Z5318,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u128 Z1636 128),Z2810,Z3882⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4388,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1137,(R Z5814 u124 124),Z1137,Z1137⟩,(R Z2032 u38 38),(R u121 Z3132 121)⟩,⟨⟨(R Z324 u8 8),Z4696,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1347,(R (R (R (R Z7069 u16 16) u21 21) u80 80) u85 85),Z1347,Z1347⟩,(R u46 Z2336 46),Z3385⟩,⟨⟨Z605,Z5137,Z605,Z605⟩,⟨Z1528,(R (R Z7480 u16 16) u80 80),Z1528,Z1528⟩,(R u116 Z2676 116),Z3743⟩,⟨⟨Z920,Z5389,Z920,Z920⟩,Z1761,Z2855,Z4126⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4468,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1170 u21 21),(R (R Z6749 u16 16) u80 80),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u121 Z2100 121),(R u128 Z3199 128)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5064,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u91 Z1390 91),(R (R Z7188 u16 16) u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2406,Z3514⟩,⟨⟨(R u46 Z678 46),Z5171,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1547,(R (R Z7576 u21 21) u85 85),Z1547,Z1547⟩,(R u37 Z2703 37),Z3810⟩,⟨⟨(R u91 Z964 91),Z5492,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u116 Z1860 116),(R u128 (R u116 Z2890 116) 128),Z4164⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4544 u124 124),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1203,(R (R Z6813 u21 21) u85 85),Z1203,Z1203⟩,(R (R Z2193 u44 44) u59 59),(R u128 Z3292 128)⟩,⟨⟨Z478,Z5082,Z478,Z478⟩,⟨(R u91 Z1428 91),(R (R Z7296 u16 16) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u57 Z2499 57),Z3593⟩,⟨⟨(R Z722 u110 110),Z5189,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1584 91),Z7809,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2774 u38 38),Z3859⟩,⟨⟨(R Z1012 u52 52),Z5598,(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u101 Z1897 101),(R u121 Z2931 121),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4332,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,Z5754,Z1108,Z1108⟩,(R u37 (R u35 Z1971 35) 37),(R u121 Z2979 121)⟩,⟨⟨Z247,Z4628,Z247,Z247⟩,⟨(R u72 Z1241 72),Z6954,(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u46 (R u37 Z2278 37) 46),Z3351⟩,⟨⟨(R u91 Z548 91),Z5108,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1509,(R (R Z7426 u16 16) u80 80),Z1509,Z1509⟩,(R u116 Z2583 116),Z3689⟩,⟨⟨(R u65 Z872 65),Z5338,(R u65 Z872 65),(R u65 Z872 65)⟩,(R u128 Z1650 128),Z2819,Z3886⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4412 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,(R Z5850 u124 124),Z1141,Z1141⟩,(R (R Z2037 u8 8) u38 38),(R u121 Z3149 121)⟩,⟨⟨Z352,Z4716,Z352,Z352⟩,⟨(R Z1354 u89 89),(R (R Z7077 u16 16) u80 80),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u46 Z2348 46),Z3432⟩,⟨⟨(R Z612 u80 80),Z5150,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1535,(R (R Z7490 u21 21) u85 85),Z1535,Z1535⟩,(R u116 Z2683 116),Z3754⟩,⟨⟨Z928,Z5420,Z928,Z928⟩,(R u35 (R Z1788 u33 33) 35),Z2859,Z4134⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4484,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1183,(R (R Z6781 u16 16) u80 80),Z1183,Z1183⟩,(R u46 Z2122 46),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z5069,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u27 Z1398 27),(R (R Z7192 u16 16) u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2430,Z3546⟩,⟨⟨Z688,(R Z5175 u124 124),Z688,Z688⟩,⟨Z1553,(R (R Z7585 u21 21) u85 85),Z1553,Z1553⟩,(R u101 Z2729 101),Z3817⟩,⟨⟨(R u91 Z973 91),Z5532,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1879 37),(R u128 Z2894 128),Z4176⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4556,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1210,Z6901,Z1210,Z1210⟩,(R u108 Z2250 108),(R u128 Z3299 128)⟩,⟨⟨Z492,Z5087,Z492,Z492⟩,⟨(R (R Z1473 u21 21) u25 25),(R (R (R (R Z7398 u16 16) u21 21) u80 80) u85 85),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,Z2537,Z3615⟩,⟨⟨Z739,Z5198,Z739,Z739⟩,(R u91 Z1591 91),(R Z2779 u38 38),Z3863⟩,⟨⟨Z1018,Z5668,Z1018,Z1018⟩,(R u101 Z1902 101),(R u121 Z2940 121),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4348,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1112,(R Z5783 u124 124),Z1112,Z1112⟩,(R u101 Z1986 101),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R Z272 u38 38),Z4652,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1249,(R (R Z6960 u21 21) u85 85),Z1249,Z1249⟩,(R u37 Z2291 37),Z3372⟩,⟨⟨(R u91 Z558 91),Z5113,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1513,(R (R Z7441 u16 16) u80 80),Z1513,Z1513⟩,Z2592,Z3694⟩,⟨⟨Z896,Z5361,Z896,Z896⟩,(R u101 (R u65 Z1704 65) 101),Z2839,Z4072⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4432,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u85 85),Z5871,(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u72 Z2055 72),(R u46 Z3177 46)⟩,⟨⟨(R u72 Z385 72),Z4730,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1358 u89 89),Z7116,(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u46 (R Z2355 u38 38) 46),Z3443⟩,⟨⟨Z647,Z5158,Z647,Z647⟩,⟨Z1539,Z7509,Z1539,Z1539⟩,(R u116 Z2692 116),Z3780⟩,⟨⟨Z932,Z5452,Z932,Z932⟩,(R u35 Z1822 35),Z2875,Z4144⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4508,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1195 u85 85),(R (R Z6788 u16 16) u80 80),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u108 Z2147 108),(R u128 Z3239 128)⟩,⟨⟨(R u65 Z441 65),Z5073,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1402 27),(R (R Z7200 u16 16) u80 80),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2435,Z3563⟩,⟨⟨Z702,Z5179,Z702,Z702⟩,⟨(R u27 Z1560 27),(R (R Z7607 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 Z2740 101),Z3829⟩,⟨⟨(R u91 Z982 91),Z5552,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1889 101),(R u128 Z2899 128),Z4184⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4572,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1219,Z6921,Z1219,Z1219⟩,(R u108 Z2256 108),(R u128 Z3306 128)⟩,⟨⟨Z501,Z5095,Z501,Z501⟩,⟨(R Z1496 u89 89),(R (R Z7403 u16 16) u80 80),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2560,Z3632⟩,⟨⟨Z764,Z5281,Z764,Z764⟩,(R u91 Z1598 91),Z2800,Z3873⟩,⟨⟨Z1026,Z5678,Z1026,Z1026⟩,(R u101 Z1934 101),(R u57 Z2947 57),Z4280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4308,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u116 Z1031 116),Z5708,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R Z1957 u110 110),(R u57 Z2952 57)⟩,⟨⟨Z191,Z4596,Z191,Z191⟩,⟨(R u72 Z1230 72),(R (R Z6936 u16 16) u80 80),(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u108 Z2267 108),(R u128 Z3314 128)⟩,⟨⟨Z510,Z5100,Z510,Z510⟩,⟨Z1502,(R (R (R (R Z7412 u16 16) u21 21) u80 80) u85 85),Z1502,Z1502⟩,Z2573,Z3642⟩,⟨⟨(R Z772 u80 80),Z5313,(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R Z1631 u16 16) u64 64),Z2805,Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4368,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1133,(R Z5811 u124 124),Z1133,Z1133⟩,(R u101 Z2000 101),(R u57 Z3112 57)⟩,⟨⟨(R Z321 u8 8),(R Z4684 u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1330 u25 25),Z6979,(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u101 Z2322 101),Z3380⟩,⟨⟨Z593,Z5134,Z593,Z593⟩,⟨Z1519,(R (R Z7451 u16 16) u80 80),Z1519,Z1519⟩,(R u116 Z2627 116),Z3721⟩,⟨⟨Z914,Z5383,Z914,Z914⟩,(R (R Z1737 u33 33) u38 38),Z2852,Z4108⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4456,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,Z6723,Z1158,Z1158⟩,(R u57 Z2076 57),Z3193⟩,⟨⟨(R u72 Z395 72),Z5058,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u91 Z1381 91),Z7177,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2392,Z3508⟩,⟨⟨Z669,Z5164,Z669,Z669⟩,⟨Z1544,(R (R Z7568 u21 21) u85 85),Z1544,Z1544⟩,(R (R u116 Z2698 116) u124 124),Z3789⟩,⟨⟨(R u27 Z941 27),(R Z5478 u124 124),(R u27 Z941 27),(R u27 Z941 27)⟩,Z1857,(R u116 Z2886 116),Z4156⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4532,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1200 u85 85),Z6801,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R Z2168 u110 110),Z3252⟩,⟨⟨Z471,Z5079,Z471,Z471⟩,⟨(R u91 Z1423 91),(R (R Z7224 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u128 (R u108 Z2478 108) 128),Z3579⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z5185,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u27 Z1571 27),Z7650,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2766,Z3845⟩,⟨⟨Z1003,(R Z5584 u124 124),Z1003,Z1003⟩,(R u101 Z1894 101),(R u57 Z2923 57),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4322,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1036,Z5713,Z1036,Z1036⟩,(R u37 Z1962 37),Z2972⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4614,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u72 Z1237 72),(R (R Z6944 u16 16) u80 80),(R u72 Z1237 72),(R u72 Z1237 72)⟩,(R (R u108 Z2274 108) u124 124),Z3337⟩,⟨⟨(R u27 Z531 27),Z5105,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1506,(R (R (R (R Z7420 u16 16) u21 21) u80 80) u85 85),Z1506,Z1506⟩,(R u116 Z2580 116),Z3661⟩,⟨⟨Z830,Z5323,Z830,Z830⟩,(R u128 Z1641 128),Z2811,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4396,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1138,(R Z5815 u124 124),Z1138,Z1138⟩,(R (R Z2033 u8 8) u38 38),(R u121 Z3136 121)⟩,⟨⟨(R u72 Z331 72),(R Z4700 u124 124),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1350,(R (R Z7070 u16 16) u80 80),Z1350,Z1350⟩,(R u46 Z2341 46),Z3390⟩,⟨⟨(R u108 Z606 108),Z5138,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1529,(R (R Z7481 u16 16) u80 80),Z1529,Z1529⟩,(R u116 Z2677 116),Z3746⟩,⟨⟨Z922,Z5401,Z922,Z922⟩,Z1762,Z2856,Z4128⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4472,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1173,(R (R Z6764 u16 16) u80 80),Z1173,Z1173⟩,(R u121 Z2106 121),Z3202⟩,⟨⟨(R u72 Z402 72),Z5065,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R (R (R Z7189 u16 16) u21 21) u80 80) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2418,Z3536⟩,⟨⟨Z679,Z5172,Z679,Z679⟩,⟨Z1548,(R (R Z7578 u21 21) u85 85),Z1548,Z1548⟩,(R u37 Z2708 37),Z3811⟩,⟨⟨(R u91 Z967 91),Z5508,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u116 (R u108 Z1861 108) 116),(R u116 Z2891 116),Z4168⟩⟩,⟨⟨⟨Z141,Z4548,Z141,Z141⟩,⟨Z1205,(R (R Z6815 u21 21) u85 85),Z1205,Z1205⟩,(R u108 Z2197 108),(R u128 Z3293 128)⟩,⟨⟨Z484,Z5084,Z484,Z484⟩,⟨(R Z1446 u124 124),(R (R Z7297 u16 16) u80 80),(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u121 Z2516 121),Z3596⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z5190 u124 124),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u91 Z1585 91),Z7810,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2776 u38 38),Z3860⟩,⟨⟨(R Z1013 u52 52),Z5602,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u101 Z1898 101),(R u121 Z2932 121),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4334,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1109,Z5759,Z1109,Z1109⟩,(R u37 Z1972 37),(R u121 Z2980 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4640 u124 124),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u72 Z1243 72),Z6956,(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R u46 (R u37 Z2281 37) 46),Z3352⟩,⟨⟨(R u91 Z550 91),Z5109,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1510,(R (R Z7429 u16 16) u80 80),Z1510,Z1510⟩,Z2584,Z3690⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5341,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R Z1653 u80 80),Z2821,Z3934⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4416,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u85 85),(R Z5866 u124 124),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u72 Z2050 72),Z3155⟩,⟨⟨(R u72 Z380 72),Z4720,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1355 u89 89),(R (R Z7079 u16 16) u80 80),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u46 (R Z2351 u38 38) 46),Z3437⟩,⟨⟨Z618,Z5153,Z618,Z618⟩,⟨Z1536,(R (R Z7491 u21 21) u85 85),Z1536,Z1536⟩,(R u116 Z2685 116),Z3756⟩,⟨⟨Z929,Z5421,Z929,Z929⟩,(R u35 (R Z1791 u33 33) 35),Z2862,Z4136⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4488,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1184,(R (R Z6782 u16 16) u80 80),Z1184,Z1184⟩,(R u46 Z2134 46),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z5070 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1399 27),(R (R Z7194 u16 16) u80 80),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2431,Z3547⟩,⟨⟨(R u46 Z689 46),Z5176,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u27 Z1554 27),(R (R Z7589 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2732 101),Z3818⟩,⟨⟨(R u91 Z977 91),Z5545,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1880 37),(R u128 (R u116 Z2896 116) 128),(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4560,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1212,(R (R Z6902 u16 16) u80 80),Z1212,Z1212⟩,(R u108 Z2251 108),(R u128 Z3300 128)⟩,⟨⟨Z497,Z5088,Z497,Z497⟩,⟨Z1483,(R (R Z7399 u16 16) u80 80),Z1483,Z1483⟩,Z2541,Z3616⟩,⟨⟨(R Z747 u16 16),Z5233,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u91 Z1592 91),Z2792,Z3864⟩,⟨⟨(R u116 Z1019 116),Z5670,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u101 Z1903 101),(R u121 Z2942 121),Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4356,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,Z5784,Z1113,Z1113⟩,(R u101 Z1987 101),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R u72 Z287 72),(R Z4664 u124 124),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1307,(R (R Z6961 u21 21) u85 85),Z1307,Z1307⟩,(R u101 Z2313 101),Z3373⟩,⟨⟨Z560,Z5114,Z560,Z560⟩,⟨Z1514,(R (R Z7442 u16 16) u80 80),Z1514,Z1514⟩,Z2594,Z3696⟩,⟨⟨Z898,Z5363,Z898,Z898⟩,Z1712,Z2841,Z4076⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4436,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1146 u85 85),(R Z5872 u124 124),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u72 Z2056 72),(R u46 Z3178 46)⟩,⟨⟨(R u72 Z386 72),Z4732,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u27 Z1363 27),Z7149,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2382,Z3449⟩,⟨⟨Z656,Z5159,Z656,Z656⟩,⟨Z1540,Z7541,Z1540,Z1540⟩,(R (R u116 Z2694 116) u124 124),Z3783⟩,⟨⟨Z933,Z5454,Z933,Z933⟩,(R u35 Z1825 35),(R (R Z2880 u52 52) u64 64),Z4148⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4512,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1196 u85 85),(R (R Z6790 u16 16) u80 80),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2152,(R u128 Z3240 128)⟩,⟨⟨(R u65 Z443 65),Z5074,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1403 27),Z7204,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u46 Z2437 46),Z3564⟩,⟨⟨Z703,(R Z5180 u124 124),Z703,Z703⟩,⟨(R u27 Z1564 27),(R (R Z7624 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2753,Z3830⟩,⟨⟨Z985,(R Z5556 u124 124),Z985,Z985⟩,(R u101 Z1890 101),(R u128 Z2900 128),Z4188⟩⟩,⟨⟨⟨Z182,Z4576,Z182,Z182⟩,⟨(R Z1222 u8 8),(R (R Z6932 u16 16) u80 80),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u108 Z2258 108),(R u128 Z3310 128)⟩,⟨⟨Z504,Z5096,Z504,Z504⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7406 u16 16) u80 80),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R Z2563 u52 52),Z3633⟩,⟨⟨Z765,Z5283,Z765,Z765⟩,Z1606,Z2801,Z3874⟩,⟨⟨Z1027,Z5700,Z1027,Z1027⟩,(R u101 Z1935 101),(R u57 Z2948 57),Z4288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4312,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1033 116),Z5710,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u37 (R u35 Z1959 35) 37),(R u57 Z2953 57)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4600,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u72 Z1233 72),(R (R Z6938 u16 16) u80 80),(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R (R u108 Z2270 108) u124 124),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z512,Z5101,Z512,Z512⟩,⟨Z1503,(R (R (R (R Z7413 u16 16) u21 21) u80 80) u85 85),Z1503,Z1503⟩,Z2577,Z3644⟩,⟨⟨(R Z773 u80 80),Z5316,(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1632 u16 16) u64 64),Z2806,Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1134,Z5812,Z1134,Z1134⟩,Z2011,(R u57 Z3117 57)⟩,⟨⟨(R Z322 u8 8),Z4688,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1331 u25 25),(R (R Z7038 u16 16) u80 80),(R Z1331 u25 25),(R Z1331 u25 25)⟩,(R u46 Z2330 46),Z3382⟩,⟨⟨(R u108 Z595 108),(R Z5135 u124 124),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1520,(R (R Z7463 u16 16) u80 80),Z1520,Z1520⟩,(R (R Z2646 u99 99) u123 123),Z3722⟩,⟨⟨Z916,Z5385,Z916,Z916⟩,Z1759,Z2853,(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4460 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R (R Z6733 u16 16) u80 80),Z1167,Z1167⟩,(R u121 Z2093 121),(R u128 Z3195 128)⟩,⟨⟨(R u72 Z398 72),Z5059,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u91 Z1387 91),Z7180,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2398,Z3510⟩,⟨⟨Z670,Z5165,Z670,Z670⟩,⟨Z1545,(R (R Z7570 u21 21) u85 85),Z1545,Z1545⟩,(R (R u116 Z2699 116) u124 124),Z3791⟩,⟨⟨(R u27 Z945 27),Z5479,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u116 (R u108 Z1858 108) 116),(R u128 Z2887 128),Z4160⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4536,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,Z6803,Z1201,Z1201⟩,Z2170,Z3257⟩,⟨⟨Z472,Z5080,Z472,Z472⟩,⟨(R u91 Z1425 91),Z7246,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2488,Z3589⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z5187 u124 124),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u27 Z1572 27),Z7664,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2768,Z3854⟩,⟨⟨Z1006,Z5586,Z1006,Z1006⟩,(R u101 Z1895 101),(R u57 Z2926 57),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4324,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R Z5714 u124 124),Z1095,Z1095⟩,(R u37 (R u35 Z1969 35) 37),(R u121 Z2977 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4616,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1238,(R (R Z6946 u21 21) u85 85),Z1238,Z1238⟩,(R (R u108 Z2275 108) u124 124),Z3339⟩,⟨⟨(R u91 Z541 91),Z5106,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1507,(R (R (R (R Z7421 u16 16) u21 21) u80 80) u85 85),Z1507,Z1507⟩,(R u116 Z2581 116),Z3663⟩,⟨⟨(R u65 Z859 65),Z5330,(R u65 Z859 65),(R u65 Z859 65)⟩,Z1643,Z2813,Z3884⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4400,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,Z5816,Z1139,Z1139⟩,(R (R Z2034 u8 8) u38 38),(R u121 Z3138 121)⟩,⟨⟨(R u72 Z332 72),Z4704,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1352,(R (R Z7071 u16 16) u80 80),Z1352,Z1352⟩,(R u46 Z2342 46),Z3417⟩,⟨⟨(R u108 Z607 108),Z5144,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1530,(R (R Z7486 u16 16) u80 80),Z1530,Z1530⟩,(R u116 Z2679 116),Z3747⟩,⟨⟨Z924,Z5410,Z924,Z924⟩,Z1763,Z2857,Z4130⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4476,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1180,(R (R Z6779 u16 16) u80 80),Z1180,Z1180⟩,Z2112,(R Z3209 u110 110)⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z5066,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u27 Z1395 27),(R (R Z7190 u16 16) u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2427,Z3540⟩,⟨⟨(R u46 Z680 46),Z5173,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1549,(R (R Z7580 u21 21) u85 85),Z1549,Z1549⟩,(R u37 Z2712 37),Z3813⟩,⟨⟨(R u91 Z970 91),Z5511,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u108 Z1862 108),(R u116 Z2892 116),Z4172⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4552,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1206,Z6827,Z1206,Z1206⟩,(R u108 Z2203 108),(R u128 Z3294 128)⟩,⟨⟨Z485,(R Z5085 u124 124),Z485,Z485⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7299 u16 16) u80 80),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u121 Z2523 121),Z3613⟩,⟨⟨Z724,(R Z5191 u124 124),Z724,Z724⟩,(R u91 Z1586 91),(R Z2777 u38 38),Z3861⟩,⟨⟨(R Z1014 u52 52),Z5613,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u101 Z1899 101),(R u121 Z2933 121),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4336,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,Z5770,Z1110,Z1110⟩,(R u37 Z1973 37),(R u121 Z2981 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4644,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u72 Z1244 72),Z6957,(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u46 (R u37 Z2284 37) 46),Z3353⟩,⟨⟨(R u91 Z554 91),Z5111,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1511,(R (R Z7431 u16 16) u80 80),Z1511,Z1511⟩,Z2586,Z3691⟩,⟨⟨Z883,Z5353,Z883,Z883⟩,(R u101 (R u65 Z1692 65) 101),Z2824,Z4052⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4424,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1143 u85 85),Z5868,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u72 Z2052 72),Z3158⟩,⟨⟨(R u72 Z382 72),(R Z4724 u124 124),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1356 u89 89),(R (R Z7080 u16 16) u80 80),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u46 (R Z2353 u38 38) 46),Z3439⟩,⟨⟨Z621,(R Z5154 u124 124),Z621,Z621⟩,⟨Z1537,(R (R Z7493 u21 21) u85 85),Z1537,Z1537⟩,(R u116 Z2686 116),Z3763⟩,⟨⟨Z930,Z5427,Z930,Z930⟩,Z1818,Z2863,Z4140⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4504 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R (R Z6783 u16 16) u80 80),Z1193,Z1193⟩,(R u46 Z2135 46),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z5071,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1400 27),(R (R Z7197 u16 16) u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2432,Z3550⟩,⟨⟨(R u46 Z690 46),Z5177,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u27 Z1558 27),(R (R Z7594 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2734 101),Z3823⟩,⟨⟨(R u91 Z979 91),Z5547,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1885 37),(R u116 Z2897 116),(R Z4180 u124 124)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4564,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1214,Z6906,Z1214,Z1214⟩,(R u108 Z2253 108),(R u128 Z3304 128)⟩,⟨⟨Z498,Z5090,Z498,Z498⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7400 u16 16) u80 80),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2547,Z3619⟩,⟨⟨Z761,Z5258,Z761,Z761⟩,(R u91 Z1596 91),Z2794,Z3866⟩,⟨⟨(R u116 Z1022 116),Z5676,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u101 Z1904 101),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4360 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5796,Z1114,Z1114⟩,(R u101 Z1988 101),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u72 Z289 72),Z4668,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1324,(R (R Z6963 u21 21) u85 85),Z1324,Z1324⟩,(R u101 Z2316 101),Z3375⟩,⟨⟨Z565,Z5129,Z565,Z565⟩,⟨Z1515,(R (R Z7445 u16 16) u80 80),Z1515,Z1515⟩,(R u35 Z2606 35),Z3716⟩,⟨⟨Z901,Z5375,Z901,Z901⟩,Z1726,Z2847,Z4080⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4440,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1147,(R (R Z6716 u16 16) u80 80),Z1147,Z1147⟩,(R u72 Z2057 72),(R Z3180 u64 64)⟩,⟨⟨(R u72 Z389 72),Z4969,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7170,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2383,Z3463⟩,⟨⟨Z665,Z5161,Z665,Z665⟩,⟨Z1541,Z7558,Z1541,Z1541⟩,(R (R u116 Z2695 116) u124 124),Z3784⟩,⟨⟨Z934,Z5460,Z934,Z934⟩,Z1831,(R (R Z2881 u52 52) u64 64),Z4150⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4516,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R Z1197 u85 85),(R (R Z6791 u16 16) u80 80),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u108 Z2157 108),(R u128 Z3245 128)⟩,⟨⟨(R u65 Z450 65),Z5076,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1404 27),Z7210,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u108 Z2466 108),Z3570⟩,⟨⟨Z705,Z5181,Z705,Z705⟩,⟨(R u27 Z1565 27),(R (R Z7630 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2755,Z3835⟩,⟨⟨Z989,Z5557,Z989,Z989⟩,(R u101 Z1891 101),(R u128 (R u116 Z2902 116) 128),Z4196⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4580 u124 124),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1224 u8 8),(R (R (R (R Z6933 u16 16) u21 21) u80 80) u85 85),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u108 Z2260 108),(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z506,Z5097,Z506,Z506⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7408 u16 16) u80 80),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u116 Z2568 116),Z3635⟩,⟨⟨Z768,Z5305,Z768,Z768⟩,(R Z1628 u64 64),Z2802,Z3875⟩,⟨⟨(R u116 Z1028 116),Z5703,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u101 Z1937 101),(R u57 Z2949 57),Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4316,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1034 116),Z5711,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u37 Z1960 37),(R u57 Z2954 57)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4608,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u72 Z1235 72),(R (R Z6941 u16 16) u80 80),(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R (R u108 Z2272 108) u124 124),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u27 Z518 27),Z5103,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1504,(R (R (R (R Z7415 u16 16) u21 21) u80 80) u85 85),Z1504,Z1504⟩,(R u116 Z2578 116),Z3645⟩,⟨⟨(R Z774 u80 80),Z5317,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1634,Z2807,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4384,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1136,Z5813,Z1136,Z1136⟩,Z2028,(R u57 Z3118 57)⟩,⟨⟨(R Z323 u8 8),Z4692,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1345,(R (R Z7068 u16 16) u80 80),Z1345,Z1345⟩,(R u46 Z2332 46),Z3384⟩,⟨⟨(R u108 Z600 108),Z5136,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1527,(R (R Z7465 u16 16) u80 80),Z1527,Z1527⟩,(R u116 Z2674 116),Z3724⟩,⟨⟨Z918,Z5388,Z918,Z918⟩,Z1760,Z2854,Z4116⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4464,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1168,(R (R Z6735 u21 21) u85 85),Z1168,Z1168⟩,(R u121 Z2096 121),(R u128 Z3197 128)⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z5061,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u91 Z1388 91),Z7185,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2401,Z3512⟩,⟨⟨Z671,(R Z5169 u124 124),Z671,Z671⟩,⟨Z1546,(R (R Z7575 u21 21) u85 85),Z1546,Z1546⟩,Z2700,Z3792⟩,⟨⟨(R u27 Z954 27),Z5480,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z1859 108),Z2889,Z4162⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4540,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1202,(R (R Z6810 u21 21) u85 85),Z1202,Z1202⟩,(R u35 Z2181 35),(R Z3263 u123 123)⟩,⟨⟨Z475,Z5081,Z475,Z475⟩,⟨(R u91 Z1426 91),(R (R (R (R Z7294 u16 16) u21 21) u80 80) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u57 Z2490 57),Z3591⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5188,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u91 Z1580 91),Z7746,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2771,Z3858⟩,⟨⟨(R Z1011 u52 52),Z5594,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u101 Z1896 101),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1107,Z5715,Z1107,Z1107⟩,(R u37 (R u35 Z1970 35) 37),(R u121 Z2978 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4624,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u72 Z1239 72),Z6949,(R u72 Z1239 72),(R u72 Z1239 72)⟩,Z2276,Z3341⟩,⟨⟨(R u91 Z544 91),Z5107,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1508,(R (R Z7424 u16 16) u80 80),Z1508,Z1508⟩,(R u116 Z2582 116),Z3670⟩,⟨⟨(R u65 Z866 65),Z5331,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u128 Z1647 128),Z2815,Z3885⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4408,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,Z5841,Z1140,Z1140⟩,(R (R Z2035 u8 8) u38 38),(R u121 Z3144 121)⟩,⟨⟨(R u72 Z334 72),(R Z4712 u124 124),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1353,(R (R Z7072 u16 16) u80 80),Z1353,Z1353⟩,(R u46 Z2345 46),Z3420⟩,⟨⟨(R u108 Z611 108),Z5148,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1534,(R (R Z7489 u21 21) u85 85),Z1534,Z1534⟩,(R u116 Z2680 116),Z3749⟩,⟨⟨Z927,Z5417,Z927,Z927⟩,(R u35 (R Z1787 u33 33) 35),Z2858,Z4132⟩⟩,⟨⟨⟨Z88,Z4480,Z88,Z88⟩,⟨Z1181,(R (R (R (R Z6780 u16 16) u21 21) u80 80) u85 85),Z1181,Z1181⟩,Z2117,Z3211⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z5067,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u27 Z1397 27),(R (R Z7191 u16 16) u80 80),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2429,Z3545⟩,⟨⟨(R u46 Z681 46),Z5174,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1552,(R (R Z7583 u21 21) u85 85),Z1552,Z1552⟩,(R u37 Z2714 37),Z3816⟩,⟨⟨(R u91 Z971 91),Z5530,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u116 (R u108 Z1864 108) 116),(R u128 Z2893 128),Z4174⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4554,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1208,(R (R Z6886 u16 16) u80 80),Z1208,Z1208⟩,(R (R Z2222 u99 99) u123 123),(R u128 Z3298 128)⟩,⟨⟨Z488,Z5086,Z488,Z488⟩,⟨(R Z1470 u25 25),(R (R Z7304 u16 16) u80 80),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u121 Z2529 121),Z3614⟩,⟨⟨Z737,Z5192,Z737,Z737⟩,(R u91 Z1590 91),(R Z2778 u38 38),Z3862⟩,⟨⟨Z1016,Z5653,Z1016,Z1016⟩,(R u101 Z1901 101),(R u121 Z2939 121),Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4340,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,Z5772,Z1111,Z1111⟩,(R u37 Z1974 37),(R u121 Z2982 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4648,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u72 Z1247 72),(R (R Z6959 u21 21) u85 85),(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R u46 (R u37 Z2285 37) 46),Z3359⟩,⟨⟨(R u91 Z557 91),(R Z5112 u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1512,(R (R Z7432 u16 16) u80 80),Z1512,Z1512⟩,Z2587,Z3692⟩,⟨⟨Z894,Z5354,Z894,Z894⟩,(R u101 (R u65 Z1703 65) 101),Z2830,Z4064⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4428,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1144 u85 85),(R Z5869 u124 124),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u72 Z2053 72),Z3167⟩,⟨⟨(R u72 Z383 72),(R Z4728 u124 124),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1357 u89 89),(R (R Z7099 u21 21) u85 85),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u46 (R Z2354 u38 38) 46),Z3441⟩,⟨⟨Z640,Z5155,Z640,Z640⟩,⟨Z1538,(R (R Z7498 u21 21) u85 85),Z1538,Z1538⟩,(R u116 Z2689 116),Z3776⟩,⟨⟨Z931,Z5445,Z931,Z931⟩,(R u35 Z1819 35),Z2869,Z4142⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z4506,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1194,(R (R Z6785 u16 16) u80 80),Z1194,Z1194⟩,(R u108 Z2145 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z5072,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1401 27),(R (R Z7199 u16 16) u80 80),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2433,Z3551⟩,⟨⟨(R u46 Z691 46),Z5178,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1559 27),(R (R Z7595 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 Z2738 101),Z3828⟩,⟨⟨(R u91 Z980 91),(R Z5548 u124 124),(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R u116 Z2898 116),Z4182⟩⟩,⟨⟨⟨Z176,Z4568,Z176,Z176⟩,⟨Z1216,(R (R Z6917 u16 16) u80 80),Z1216,Z1216⟩,(R u108 Z2254 108),(R u128 Z3305 128)⟩,⟨⟨Z499,Z5093,Z499,Z499⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7401 u16 16) u80 80),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2558,Z3620⟩,⟨⟨Z763,Z5273,Z763,Z763⟩,(R u91 Z1597 91),Z2797,Z3868⟩,⟨⟨(R u116 Z1025 116),(R Z5677 u124 124),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u101 Z1932 101),Z2946,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4362,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1115,Z5805,Z1115,Z1115⟩,(R u101 Z1998 101),Z3105⟩,⟨⟨Z298,Z4672,Z298,Z298⟩,⟨Z1327,(R (R Z6966 u21 21) u85 85),Z1327,Z1327⟩,(R u101 Z2317 101),Z3376⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5131,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1516,(R (R Z7448 u16 16) u80 80),Z1516,Z1516⟩,(R (R Z2616 u52 52) u59 59),Z3718⟩,⟨⟨Z906,Z5378,Z906,Z906⟩,(R (R Z1734 u33 33) u38 38),Z2849,Z4084⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4444,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,(R (R Z6718 u21 21) u85 85),Z1148,Z1148⟩,Z2058,(R u128 Z3186 128)⟩,⟨⟨(R u72 Z391 72),Z5002,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u91 Z1379 91),(R (R Z7173 u16 16) u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2388,Z3491⟩,⟨⟨Z666,(R Z5162 u124 124),Z666,Z666⟩,⟨Z1542,Z7559,Z1542,Z1542⟩,(R u116 Z2696 116),Z3786⟩,⟨⟨Z935,Z5469,Z935,Z935⟩,(R u108 Z1855 108),(R (R Z2884 u52 52) u64 64),Z4152⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4520,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1198 u85 85),(R (R Z6793 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u108 Z2158 108),(R u128 Z3246 128)⟩,⟨⟨(R Z455 u89 89),Z5077,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1421 91),(R (R Z7215 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u128 (R u108 Z2467 108) 128),Z3572⟩,⟨⟨Z714,Z5182,Z714,Z714⟩,⟨(R u27 Z1566 27),Z7644,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2758,Z3839⟩,⟨⟨Z992,Z5570,Z992,Z992⟩,(R u101 Z1892 101),(R u128 (R u116 Z2903 116) 128),Z4208⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4584,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1225 u8 8),(R (R Z6934 u16 16) u80 80),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u108 Z2262 108),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z507,Z5098,Z507,Z507⟩,⟨Z1500,(R (R Z7409 u16 16) u80 80),Z1500,Z1500⟩,(R u116 Z2570 116),Z3637⟩,⟨⟨Z770,Z5308,Z770,Z770⟩,(R (R Z1629 u16 16) u64 64),Z2803,Z3876⟩,⟨⟨Z1029,(R Z5705 u124 124),Z1029,Z1029⟩,(R u101 Z1938 101),(R u57 Z2950 57),Z4300⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20266 ok20266)
