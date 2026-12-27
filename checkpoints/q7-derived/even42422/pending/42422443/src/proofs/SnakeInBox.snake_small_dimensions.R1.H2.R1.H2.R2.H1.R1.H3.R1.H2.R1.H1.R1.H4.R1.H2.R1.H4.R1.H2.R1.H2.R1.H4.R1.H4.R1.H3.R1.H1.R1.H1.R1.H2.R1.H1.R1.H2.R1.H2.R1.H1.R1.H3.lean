import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s23989 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 6641602578041397330052) (lf 9150593972437638709312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744801) (lf 8191246178216592326704) (lf 141300197744801) (lf 141300197744801)) (lf 2007157)) (node (node (lf 110512261243017) (lf 105565599039546) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350181) (lf 8707583855704349605900) (lf 33538393350181) (lf 33538393350181)) (node (lf 184724396580936) (lf 122059750096976) (lf 184724396580936) (lf 184724396580936)) (lf 70927023841401)) (node (node (lf 13745439023113) (lf 7822194192156302082076) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607919) (lf 7674737325460087685134) (lf 132504104607919) (lf 132504104607919)) (lf 12913288357932669026334) (lf 3375385)) (node (node (lf 52231030431759) (lf 9298194927933650157598) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723839311931) (lf 96767761055776) (lf 68723839311931) (lf 68723839311931)) (lf 1941613) (lf 3211601))) (node (node (node (lf 89070240841860) (lf 109961632350236) (lf 89070240841860) (lf 89070240841860)) (node (lf 15503515811) (lf 9372081028500401651824) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 140749300564016) (lf 581699) (lf 581699)) (lf 16443547829)) (node (node (lf 94568470126724) (lf 125357748158536) (lf 94568470126724) (lf 94568470126724)) (node (lf 103915460010125) (lf 7305793435686459179020) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531270608053633044) (lf 2097280) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 70926084087873)) (node (node (lf 101715094446217) (lf 7822257242551085383708) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363716797751741415444) (lf 140747018862606) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 17248821409) (lf 3309861)) (node (node (lf 35736342732825) (lf 9371900844932887904296) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399599773) (lf 130852622024736) (lf 103916399599773) (lf 103916399599773)) (lf 1957999) (lf 3490145))) (node (node (node (lf 10000375941) (lf 136350046027806) (lf 10000375941) (lf 10000375941)) (node (lf 10920724719606218145800) (lf 103363220307976) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1035945575462789254) (lf 8191246189211708604484) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8255135803)) (node (node (lf 15944596496403) (lf 131956697071716) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449600047) (lf 129751768203276) (lf 7449600047) (lf 7449600047)) (lf 15101255881) (lf 9482770504547611443392)) (node (node (lf 1270064576834273298) (lf 9150548916650155622428) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 1564823) (lf 8781442893991406600212) (lf 1564823) (lf 1564823)) (lf 64328208785445) (lf 3211569)) (node (node (lf 1008911880453079196) (lf 9150539918246993887276) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523358271) (lf 107763145932836) (lf 8523358271) (lf 8523358271)) (lf 70926084202545) (lf 3260781))) (node (node (node (lf 11208302727) (lf 125355869110316) (lf 11208302727) (lf 11208302727)) (node (lf 7181017123) (lf 140746616209416) (lf 7181017123) (lf 7181017123)) (node (lf 876635) (lf 130855037943876) (lf 876635) (lf 876635)) (lf 1153060609606975676)) (node (node (lf 7822230218758660702340) (lf 9150296715071022415900) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688749) (lf 8191093037137563779086) (lf 62125695688749) (lf 62125695688749)) (lf 6376087635) (lf 3326217)) (node (node (lf 103914386137229) (lf 9298239962830412316700) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526425) (lf 1212436) (lf 12953526425) (lf 12953526425)) (lf 61029808365639) (lf 3547567)) (node (node (lf 55528357437477) (lf 8855337977568157040698) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581121) (lf 140748495257636) (lf 1581121) (lf 1581121)) (lf 141303419117745) (lf 3424633)))) (node (node (node (node (lf 155655) (lf 85772107743256) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 9298276022413756923988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728417) (lf 114361021104176) (lf 141300197728417) (lf 141300197728417)) (lf 8121131061)) (node (node (lf 7379454317793297612932) (lf 126456320278586) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477755949) (lf 90169349013516) (lf 59927477755949) (lf 59927477755949)) (node (lf 132506252353737) (lf 140751448047696) (lf 132506252353737) (lf 132506252353737)) (lf 70927023808625)) (node (node (lf 31338296188937) (lf 9150359765465805717532) (lf 31338296188937) (lf 31338296188937)) (node (lf 132504104607913) (lf 114358739402766) (lf 132504104607913) (lf 132504104607913)) (lf 70925010329681) (lf 3195163)) (node (node (lf 122606352326799) (lf 7379472340983537303592) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064438813) (lf 103364830920736) (lf 33539064438813) (lf 33539064438813)) (lf 68726792429613) (lf 3375445))) (node (node (node (lf 2483101701) (lf 125354795368476) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 76974940848136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953868501719538221060) (lf 108864268189756) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1693423836756607032)) (node (node (lf 148437156880390) (lf 138551887888456) (lf 148437156880390) (lf 148437156880390)) (node (lf 846773498580074636) (lf 107761535320076) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916741) (lf 129757271130206) (lf 14295916741) (lf 14295916741)) (lf 141304358904001)) (node (node (lf 12416458905) (lf 9150422815860589019164) (lf 12416458905) (lf 12416458905)) (node (lf 134702322458773) (lf 8707583860102396117012) (lf 134702322458773) (lf 134702322458773)) (lf 6913040483) (lf 3424553)) (node (node (lf 10625756950164884652056) (lf 9297969755648862617644) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557073053) (lf 130852622024736) (lf 106115557073053) (lf 106115557073053)) (lf 69826572574767) (lf 3391845))) (node (node (node (lf 13221666949) (lf 102265856147496) (lf 13221666949) (lf 13221666949)) (node (lf 101716705222821) (lf 107761266884616) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120453641) (lf 114362363281476) (lf 44535120453641) (lf 44535120453641)) (lf 139654890217658)) (node (node (lf 29139004497941) (lf 138554572243056) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524477583) (lf 8707863078881247084556) (lf 97318524477583) (lf 97318524477583)) (lf 15101239497) (lf 3227907)) (node (node (lf 2214830093) (lf 8855446047466539712540) (lf 2214830093) (lf 2214830093)) (node (lf 3825639465) (lf 107762072190996) (lf 3825639465) (lf 3825639465)) (lf 130307497681061) (lf 3522869)) (node (node (lf 2617548835) (lf 9371954890327439704108) (lf 2617548835) (lf 2617548835)) (node (lf 4228243487) (lf 108862657576996) (lf 4228243487) (lf 4228243487)) (lf 62129722499121) (lf 3285391))) (node (node (node (lf 13355835527) (lf 139649520484396) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966965354530) (lf 7305550241306580729868) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1958097) (lf 8707800060372300988486) (lf 1958097) (lf 1958097)) (lf 2089087)) (node (node (lf 2080579607) (lf 6420223628153316507676) (lf 2080579607) (lf 2080579607)) (node (lf 62125695672361) (lf 96766553096206) (lf 62125695672361) (lf 62125695672361)) (lf 1007707) (lf 3260685)) (node (node (lf 103364831715468) (lf 9372080982320913285148) (lf 103364831715468) (lf 103364831715468)) (node (lf 16711622809) (lf 122055723565076) (lf 16711622809) (lf 16711622809)) (lf 1612349146650951718) (lf 3293509)) (node (node (lf 88255274414894044026257412) (lf 9298113878533520130106) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221944865) (lf 140748495257636) (lf 35738221944865) (lf 35738221944865)) (lf 1153054011731607728) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 131951596797976) (lf 548899) (lf 548899)) (node (lf 3154452519) (lf 9298240000213807661152) (lf 3154452519) (lf 3154452519)) (node (lf 141300197630113) (lf 122057602613296) (lf 141300197630113) (lf 141300197630113)) (lf 7852564565)) (node (node (lf 147336437276676) (lf 139650460008506) (lf 147336437276676) (lf 147336437276676)) (node (lf 59927477723149) (lf 7674638245168773726220) (lf 59927477723149) (lf 59927477723149)) (node (lf 5704933395) (lf 130855843250256) (lf 5704933395) (lf 5704933395)) (lf 70927023743041)) (node (node (lf 88520954929301) (lf 7379481341585722294300) (lf 88520954929301) (lf 88520954929301)) (node (lf 1080969475564880044) (lf 122055320911886) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1585337444088922144) (lf 3326235)) (node (node (lf 999903581619609750) (lf 7822257249148155150376) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 68723839311925) (lf 8781532972581023940640) (lf 68723839311925) (lf 68723839311925)) (lf 139104396091621) (lf 3359063))) (node (node (node (lf 4630618117) (lf 138548935098396) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061861) (lf 87970057289736) (lf 31339370061861) (lf 31339370061861)) (node (lf 125357748953220) (lf 129754989428796) (lf 125357748953220) (lf 125357748953220)) (lf 17249018041)) (node (node (lf 95668115988614) (lf 136353669906516) (lf 95668115988614) (lf 95668115988614)) (node (lf 3288719399) (lf 108861046964236) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 130857722298476) (lf 1761367) (lf 1761367)) (lf 141304224555201)) (node (node (lf 3959676957) (lf 9298059818845317169180) (lf 3959676957) (lf 3959676957)) (node (lf 1098979476296204436) (lf 7231862348601457147924) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15504007331) (lf 3195179)) (node (node (lf 106113677910173) (lf 9297996777246626889772) (lf 106113677910173) (lf 106113677910173)) (node (lf 7084401006900703232156) (lf 96768029491236) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 13503584177088541540398) (lf 3408231))) (node (node (node (lf 1543577607) (lf 95669054717996) (lf 1543577607) (lf 1543577607)) (node (lf 6789194545579406164104) (lf 8781541966586139164680) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399367) (lf 122058944790596) (lf 14027399367) (lf 14027399367)) (lf 114852675792889672658419772)) (node (node (lf 83418980840616371454885892) (lf 8412490000317058220056) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131403519221903) (lf 81373390077966) (lf 131403519221903) (lf 131403519221903)) (lf 16711852185) (lf 3326211)) (node (node (lf 4093878285) (lf 8855464061865049227292) (lf 4093878285) (lf 4093878285)) (node (lf 3825541145) (lf 108861583835156) (lf 3825541145) (lf 3825541145)) (lf 130307497435301) (lf 3473719)) (node (node (lf 811043) (lf 8855274920576303972398) (lf 811043) (lf 811043)) (node (lf 12953575583) (lf 8191291207615796346916) (lf 12953575583) (lf 12953575583)) (lf 141303419363565) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 123156980039726) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288702989) (lf 7231790286609372577804) (lf 3288702989) (lf 3288702989)) (node (lf 1630351) (lf 129755660517446) (lf 1630351) (lf 1630351)) (lf 141304358985951)) (node (node (lf 10671562903) (lf 8486258964412544385052) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126824) (lf 103363622961166) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 53332690034719) (lf 3211535)) (node (node (lf 2214846487) (lf 7822194193255813709854) (lf 2214846487) (lf 2214846487)) (node (lf 12752224443) (lf 130851816718356) (lf 12752224443) (lf 12752224443)) (lf 130857387475110) (lf 3227975)) (node (node (lf 125906229436579) (lf 9150666026733141884986) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862469153) (lf 7305793455477668479024) (lf 70922862469153) (lf 70922862469153)) (lf 811091) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 95667980976156) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 9372026978707803340900) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595480224) (lf 122057602613296) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16712114357)) (node (node (lf 94568470126724) (lf 136352327729216) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304007577765) (lf 8707655913298387664908) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 130856782774366) (lf 1744981) (lf 1744981)) (lf 70926889525345)) (node (node (lf 10268893321) (lf 9150368772665060474908) (lf 10268893321) (lf 10268893321)) (node (lf 33538661720085) (lf 140747018862606) (lf 33538661720085) (lf 33538661720085)) (lf 15101321377) (lf 3326241)) (node (node (lf 18144022470681) (lf 8486457129393218813992) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714816837451367415836) (lf 114359947362336) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1135039063399366828) (lf 3539287))) (node (node (node (lf 9463472261) (lf 102265185058846) (lf 9463472261) (lf 9463472261)) (node (lf 89462576903014139050622984) (lf 90169080578056) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12027736550504451858498) (lf 130854501072956) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 8389615707)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (node (lf 61026184060943) (lf 8707800028486463782924) (lf 61026184060943) (lf 61026184060943)) (lf 14967038103) (lf 9482770506747171700960)) (node (node (lf 6107389971) (lf 9150539909450900865052) (lf 6107389971) (lf 6107389971)) (node (lf 1564857) (lf 96766955749396) (lf 1564857) (lf 1564857)) (lf 59930162520101) (lf 3326251)) (node (node (lf 123708011454621) (lf 8486403088396713525292) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808193998979228) (lf 103365099356196) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 70926084202605) (lf 3539303))) (node (node (node (lf 4764852231) (lf 109962706092076) (lf 4764852231) (lf 4764852231)) (node (lf 828759099802173576) (lf 122054918258696) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912455598217) (lf 122058944790596) (lf 114912455598217) (lf 114912455598217)) (lf 14020102025498824900668)) (node (node (lf 117110136316053) (lf 7895918118056491204636) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715618958) (lf 6936714440123032567822) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1117015867253227720) (lf 3383707)) (node (node (lf 33537050976269) (lf 8855473069064303984668) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416622761) (lf 114359142055956) (lf 12416622761) (lf 12416622761)) (lf 1099004218327990436) (lf 3277117)) (node (node (lf 1351717) (lf 9372026949020989390894) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 122056797306916) (lf 17114325179) (lf 17114325179)) (lf 132507191877809) (lf 3506547))) (node (node (node (lf 9740205152083657170950) (lf 109963242962996) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7315234853) (lf 81373255860236) (lf 7315234853) (lf 7315234853)) (node (lf 1071978771065127054) (lf 8781650087062056714310) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1153061709118423230)) (node (node (lf 14429708439) (lf 9371702679952213475356) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783085) (lf 8191237152325639897102) (lf 106114751783085) (lf 106114751783085)) (lf 69825364451415) (lf 3326223)) (node (node (lf 34636831121423) (lf 9297942726354516951070) (lf 34636831121423) (lf 34636831121423)) (node (lf 16778772667) (lf 90170691190816) (lf 16778772667) (lf 16778772667)) (lf 8255299691) (lf 3260747)) (node (node (lf 125906229469349) (lf 9372062984415078187066) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691421873) (lf 107763951239216) (lf 106115691421873) (lf 106115691421873)) (lf 2007251) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 8412526040113757855906) (lf 9298167925027583557696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557171377) (lf 108863462883376) (lf 106115557171377) (lf 106115557171377)) (lf 8389599349)) (node (node (lf 756688309476966532) (lf 116560715481146) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941055082509) (lf 6493992581253686394892) (lf 26941055082509) (lf 26941055082509)) (node (lf 184725470322760) (lf 1704016) (lf 184725470322760) (lf 184725470322760)) (lf 70927023841393)) (node (node (lf 18143619768329) (lf 8264916049926136627228) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751766697) (lf 108861181181966) (lf 106114751766697) (lf 106114751766697)) (lf 140202833862815) (lf 3408153)) (node (node (lf 88521357582479) (lf 9150666011339979096094) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 8707655924293503942688) (lf 33539064504365) (lf 33539064504365)) (lf 68727060930661) (lf 3244369))) (node (node (node (lf 1089541) (lf 116558702215196) (lf 1089541) (lf 1089541)) (node (lf 11745419399) (lf 9372081032898448162936) (lf 11745419399) (lf 11745419399)) (node (lf 811075) (lf 9445795912016963928112) (lf 811075) (lf 811075)) (lf 16443416757)) (node (node (lf 1171471) (lf 126457259802696) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 7674728317161321299980) (lf 130304812884133) (lf 130304812884133)) (node (lf 1531287650685304852) (lf 130857722298476) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 116061638510497148122693696)) (node (node (lf 10268876937) (lf 8264979100320919928860) (lf 10268876937) (lf 10268876937)) (node (lf 103916265447589) (lf 7674566191972782178324) (lf 103916265447589) (lf 103916265447589)) (lf 141302345375905) (lf 3326245)) (node (node (lf 53328528777241) (lf 7379481350381815316524) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557138605) (lf 140748226822176) (lf 106115557138605) (lf 106115557138605)) (lf 62129856929895) (lf 3514795))) (node (node (node (lf 11074117765) (lf 138549069316126) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 103363220307976) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 108864805060676) (lf 1646665) (lf 1646665)) (lf 17114833147)) (node (node (lf 46730922074131) (lf 138553766936676) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468943) (lf 130851279847436) (lf 7449468943) (lf 7449468943)) (lf 15101255833) (lf 9482761497348356702400)) (node (node (lf 1270064576834289682) (lf 9298122869240100470812) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 1368215) (lf 103364025614356) (lf 1368215) (lf 1368215)) (lf 13134604257418382426148) (lf 3244337)) (node (node (lf 1008911880453079192) (lf 9371900847131911159852) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341807) (lf 8191237164420267802660) (lf 4228341807) (lf 4228341807)) (lf 62129856716849) (lf 3309933))) (node (node (node (lf 13355786375) (lf 131952938975276) (lf 13355786375) (lf 13355786375)) (node (lf 1342104577880981538) (lf 129751499767816) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 181426532859970) (lf 140750642741316) (lf 181426532859970) (lf 181426532859970)) (lf 1153060609606910140)) (node (node (lf 7822230220957683957892) (lf 9297870667660967264284) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 90169483231246) (lf 35737416622121) (lf 35737416622121)) (lf 8255168603) (lf 3178765)) (node (node (lf 846764701413179532) (lf 9372026939125384740892) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 16711688377) (lf 129752305074196) (lf 16711688377) (lf 16711688377)) (lf 61029808136231) (lf 3178821)) (node (node (lf 55528894308389) (lf 9298059835337991585850) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356260897) (lf 122056797306916) (lf 35738356260897) (lf 35738356260897)) (lf 1153054011731837136) (lf 3449251)))) (node (node (node (node (lf 286727) (lf 109961363914776) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 9372062998708729348180) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115288670369) (lf 8191291214212866113584) (lf 106115288670369) (lf 106115288670369)) (lf 8389566565)) (node (node (lf 900812294652502150) (lf 131953878499386) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926672416781) (lf 8191093036038052151308) (lf 59926672416781) (lf 59926672416781)) (node (lf 131956429430984) (lf 122059750096976) (lf 131956429430984) (lf 131956429430984)) (lf 70927023808609)) (node (node (lf 10330320810210796666888) (lf 9297933718055750565916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 864788446912544936) (lf 8191291195521168441358) (lf 864788446912544936) (lf 864788446912544936)) (lf 53332689952801) (lf 3244315)) (node (node (lf 122608365609119) (lf 7822194198753371848744) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860077) (lf 7674728328156437577760) (lf 68723570860077) (lf 68723570860077)) (lf 13429734148749317144620) (lf 3391829))) (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 78074452492296) (lf 1384489) (lf 1384489)) (node (lf 11953940559313576148996) (lf 108864268189756) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 206716307144760)) (node (node (lf 148437157003279) (lf 139651399532616) (lf 148437157003279) (lf 148437157003279)) (node (lf 1062952877965025444) (lf 8707745985290935238668) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14295916693) (lf 130856782774366) (lf 14295916693) (lf 14295916693)) (lf 141304358772929)) (node (node (lf 12416393353) (lf 9297996768450533867548) (lf 12416393353) (lf 12416393353)) (node (lf 846777897163456660) (lf 8781370836397368541204) (lf 846777897163456660) (lf 846777897163456660)) (lf 7181492323) (lf 3457321)) (node (node (lf 10625756967207516225564) (lf 7084387488397454164012) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472861) (lf 140748226822176) (lf 139101174472861) (lf 139101174472861)) (lf 69826438291503) (lf 3457381))) (node (node (node (lf 13221798021) (lf 105564391079976) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 108860778528776) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 8191291225207982391364) (lf 44535120437257) (lf 44535120437257)) (lf 2072701)) (node (node (lf 46731190542357) (lf 139654083887216) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403519221927) (lf 129751768203276) (lf 131403519221927) (lf 131403519221927)) (lf 16711950549) (lf 3252619)) (node (node (lf 4093911069) (lf 9150593952646429409308) (lf 4093911069) (lf 4093911069)) (node (lf 3825639449) (lf 107762072190996) (lf 3825639449) (lf 3825639449)) (lf 125909316706469) (lf 3359031)) (node (node (lf 303139) (lf 8486529189186280128556) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 108862657576996) (lf 8523341871) (lf 8523341871)) (lf 70926083956785) (lf 3309935))) (node (node (node (lf 13356032135) (lf 102266258800686) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 78074720927756) (lf 1417261) (lf 1417261)) (node (lf 1712271) (lf 8781587036667273412678) (lf 1712271) (lf 1712271)) (lf 70927023726687)) (node (node (lf 5838675991) (lf 6862945485923151052828) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446953) (lf 8191147080333092323342) (lf 62126769446953) (lf 62126769446953)) (lf 1826911) (lf 3293453)) (node (node (lf 103364630315148) (lf 7822176178857304195102) (lf 103364630315148) (lf 103364630315148)) (node (lf 1531963) (lf 8707863083279293595668) (lf 1531963) (lf 1531963)) (lf 130857387704518) (lf 3342661)) (node (node (lf 88255274414894044227608580) (lf 9371900854828492554298) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 70922862567473) (lf 9445804912619148918820) (lf 70922862567473) (lf 70922862567473)) (lf 1007733) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 86871887822876) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912548903) (lf 9372026976508780085344) (lf 6912548903) (lf 6912548903)) (node (lf 7121298999747529801888) (lf 1441840) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7852433461)) (node (node (lf 147337511018500) (lf 109964048269376) (lf 147337511018500) (lf 147337511018500)) (node (lf 90673421238059478307602444) (lf 96766418878476) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107619411) (lf 140751448047696) (lf 6107619411) (lf 6107619411)) (lf 70926889590897)) (node (node (lf 84122774184073) (lf 7822203199355556839452) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080969475564880040) (lf 1163278) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1585337444088807456) (lf 3178785)) (node (node (lf 999903581619609742) (lf 8855274917277769089064) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 68723570745373) (lf 108862389141536) (lf 68723570745373) (lf 68723570745373)) (lf 132507057823917) (lf 3408215))) (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 87970057289736) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276696404100) (lf 130854501072956) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 140754200461496)) (node (node (lf 1204243) (lf 138552693194836) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 114358605185036) (lf 4228259887) (lf 4228259887)) (node (lf 1540282755446358038) (lf 140753327095916) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 141303956250817)) (node (node (lf 6107160605) (lf 8265096193911231774748) (lf 6107160605) (lf 6107160605)) (node (lf 1098981675319459988) (lf 90169885884436) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 126459139874978) (lf 3244331)) (node (node (lf 106113677910169) (lf 7379562415175108132908) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697964) (lf 8191147092427720228900) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 17114718383) (lf 3424615))) (node (node (node (lf 4764803079) (lf 98967589650476) (lf 4764803079) (lf 4764803079)) (node (lf 828759099802173604) (lf 114358336749576) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912455614601) (lf 1605700) (lf 114912455614601) (lf 114912455614601)) (lf 14020102025499227619388)) (node (node (lf 99516071190675) (lf 6346391615862070296604) (lf 99516071190675) (lf 99516071190675)) (node (lf 1071961176731410598) (lf 81373390077966) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 16711950537) (lf 3416479)) (node (node (lf 18143888187405) (lf 9150611967044938924060) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639529) (lf 8781541973183208931348) (lf 8120639529) (lf 8120639529)) (lf 134705543946405) (lf 3506487)) (node (node (lf 11208532131) (lf 9297996778346138517550) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 114360215797796) (lf 17114341567) (lf 17114341567)) (lf 132507192107185) (lf 3359091))) (node (node (node (lf 9740061028098481635332) (lf 131953073193006) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315267629) (lf 7674512144379207122956) (lf 7315267629) (lf 7315267629)) (node (lf 1958111) (lf 130855172161606) (lf 1958111) (lf 1958111)) (lf 141304358887647)) (node (node (lf 10671546515) (lf 8855193845887406506012) (lf 10671546515) (lf 10671546515)) (node (lf 11216124835161333678124) (lf 7305793436785970806798) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 69825498701911) (lf 3244303)) (node (node (lf 2214846479) (lf 7895981169550786134046) (lf 2214846479) (lf 2214846479)) (node (lf 137451705696443) (lf 140747421515796) (lf 137451705696443) (lf 137451705696443)) (lf 7449976939) (lf 3342663)) (node (node (lf 99517413531813) (lf 9298239979323086733370) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288241712) (lf 7674728336952530599984) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1666398940121808978) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (node (lf 11342766215) (lf 9372081023002843512934) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933327044768) (lf 8707863098672456384560) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16980549861)) (node (node (lf 10470137988) (lf 138551351017536) (lf 10470137988) (lf 10470137988)) (node (lf 103915728511117) (lf 7305757406889440149516) (lf 103915728511117) (lf 103915728511117)) (node (lf 46734814781461) (lf 140752387571806) (lf 46734814781461) (lf 46734814781461)) (lf 70926889525313)) (node (node (lf 88520954912905) (lf 9297942725255005323292) (lf 88520954912905) (lf 88520954912905)) (node (lf 64324987297813) (lf 122055320911886) (lf 64324987297813) (lf 64324987297813)) (lf 141302345490593) (lf 3178789)) (node (node (lf 53328528793629) (lf 8855392010868080934952) (lf 53328528793629) (lf 53328528793629)) (node (lf 95509714830349899516968988) (lf 122056528871456) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 131957302001836) (lf 3277151))) (node (node (node (lf 10000343173) (lf 123155906297886) (lf 10000343173) (lf 10000343173)) (node (lf 10920724719606218145828) (lf 96766150443016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12027664485213765386246) (lf 140750105870396) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 8389615675)) (node (node (lf 14161191059) (lf 136354475212896) (lf 14161191059) (lf 14161191059)) (node (lf 3154436111) (lf 8781587004781436207116) (lf 3154436111) (lf 3154436111)) (lf 999917328870719638) (lf 9482770506747171700928)) (node (node (lf 1270046982769180690) (lf 9298113862040845713436) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 1515687) (lf 8191147083631627206676) (lf 1515687) (lf 1515687)) (lf 55531981545509) (lf 3457325)) (node (node (lf 123708011454617) (lf 8855337969871575646252) (lf 123708011454617) (lf 123708011454617)) (node (lf 1564735) (lf 8707709969688055742500) (lf 1564735) (lf 1564735)) (lf 62129856946257) (lf 3178861))) (node (node (node (lf 4764917767) (lf 116559775957036) (lf 4764917767) (lf 4764917767)) (node (lf 828759099802157192) (lf 1114120) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13490495625) (lf 8707863109667572662340) (lf 13490495625) (lf 13490495625)) (lf 141304224768237)) (node (node (lf 6641530511650192507012) (lf 8264852999531353325596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1071961176664227982) (lf 7231862345302922264590) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1008923978503880856) (lf 3178761)) (node (node (lf 88521223348365) (lf 9150620974244193681436) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416622745) (lf 8707800032884510294036) (lf 12416622745) (lf 12416622745)) (lf 9003074083391570215076) (lf 3309885)) (node (node (lf 24741763391523) (lf 9298276001523035996206) (lf 24741763391523) (lf 24741763391523)) (node (lf 12819226783) (lf 1343524) (lf 12819226783) (lf 12819226783)) (lf 141303419347153) (lf 3252619))) (node (node (node (lf 9740205152083657170948) (lf 123157382692916) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4094009357) (lf 8707529812508821061644) (lf 4094009357) (lf 4094009357)) (node (lf 1712209) (lf 129755660517446) (lf 1712209) (lf 1712209)) (lf 1153061708313116862)) (node (node (lf 14429642887) (lf 6420241642551826022428) (lf 14429642887) (lf 14429642887)) (node (lf 132503030849709) (lf 107761669537806) (lf 132503030849709) (lf 132503030849709)) (lf 52232909938719) (lf 3178773)) (node (node (lf 52229017165839) (lf 8855337962174994251806) (lf 52229017165839) (lf 52229017165839)) (node (lf 1548349) (lf 8707601881097975398432) (lf 1548349) (lf 1548349)) (lf 909419) (lf 3293515)) (node (node (lf 99517413499013) (lf 9372080998813587701818) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744829) (lf 8781532981377116962864) (lf 141300197744829) (lf 141300197744829)) (lf 2056419) (lf 3359103))))) (node (node (node (node (node (lf 286725) (lf 3277185) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 9372026958916594040896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557105825) (lf 8707755012281399296048) (lf 106115557105825) (lf 106115557105825)) (lf 8121131109)) (node (node (lf 900803497552822404) (lf 123157785346106) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416805) (lf 7231862344203410636812) (lf 59926672416805) (lf 59926672416805)) (node (lf 184725470445649) (lf 129756331606096) (lf 184725470445649) (lf 184725470445649)) (lf 70927023841377)) (node (node (lf 18143619751945) (lf 8412490002516081475612) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 108861181181966) (lf 132503030833321) (lf 132503030833321)) (lf 1144037465621446814) (lf 3522841)) (node (node (lf 122606352326807) (lf 9298239963929923944478) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064504349) (lf 8781442900588476366880) (lf 33539064504349) (lf 33539064504349)) (lf 62129722662957) (lf 3293521))) (node (node (node (lf 872488965) (lf 117658213859356) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 5460866824533992112136) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 107764756545596) (lf 1613893) (lf 1613893)) (lf 2039929)) (node (node (lf 1215997190170861574) (lf 131954818023496) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 130303739076749) (lf 107761535320076) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308434414017740820) (lf 140753327095916) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 141304359002305)) (node (node (lf 101715631349897) (lf 8412553052910864777244) (lf 101715631349897) (lf 101715631349897)) (node (lf 101716973625493) (lf 87970862596116) (lf 101716973625493) (lf 101716973625493)) (lf 1153045214564843680) (lf 3375401)) (node (node (lf 53330676293657) (lf 6862999537914772619308) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557138589) (lf 122056528871456) (lf 106115557138589) (lf 106115557138589)) (lf 69826572574823) (lf 3309923))) (node (node (node (lf 13221601413) (lf 94569274638376) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 107761266884616) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 8707755023276515573828) (lf 44535120453701) (lf 44535120453701)) (lf 16980598971)) (node (node (lf 46731190509587) (lf 131956831289446) (lf 46731190509587) (lf 46731190509587)) (node (lf 61026049777679) (lf 140746884644876) (lf 61026049777679) (lf 61026049777679)) (lf 14430052505) (lf 3162371)) (node (node (lf 1286173) (lf 9371909845535072895004) (lf 1286173) (lf 1286173)) (node (lf 104465954029718) (lf 103364025614356) (lf 104465954029718) (lf 104465954029718)) (lf 13134604253569890156580) (lf 3309873)) (node (node (lf 1008911880453062808) (lf 8265105209906579554348) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341791) (lf 107763145932836) (lf 4228341791) (lf 4228341791)) (lf 70926084186193) (lf 3342701))) (node (node (node (lf 10134610055) (lf 136350985551916) (lf 10134610055) (lf 10134610055)) (node (lf 1342130966160048162) (lf 130851011411976) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1712327) (lf 114362497499206) (lf 1712327) (lf 1712327)) (lf 1139548161054703804)) (node (node (lf 7822230220957885309060) (lf 9371657643955939688476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695688745) (lf 7231916388498450808846) (lf 62125695688745) (lf 62125695688745)) (lf 778331) (lf 3195149)) (node (node (lf 87971467526284) (lf 9298275991627431346204) (lf 87971467526284) (lf 87971467526284)) (node (lf 12416524441) (lf 130851816718356) (lf 12416524441) (lf 12416524441)) (lf 1612349146651181094) (lf 3195205)) (node (node (lf 88253503491431971867082756) (lf 8855392020763685584954) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862583869) (lf 129753378816036) (lf 70922862583869) (lf 70922862583869)) (lf 1153054011731837104) (lf 3473785)))) (node (node (node (node (lf 548871) (lf 123155503644696) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 9372081013107238862932) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 114361021104176) (lf 141300197695665) (lf 141300197695665)) (lf 8389566549)) (node (node (lf 900812294652502148) (lf 136351925076026) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59927477723173) (lf 90169349013516) (lf 59927477723173) (lf 59927477723173)) (node (lf 5839167571) (lf 8781650092559614853200) (lf 5839167571) (lf 5839167571)) (lf 70927023808577)) (node (node (lf 10330428900450345598996) (lf 9371720694350722990108) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8855301943827497320616) (lf 114358739402766) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 70925010329633) (lf 3277083)) (node (node (lf 855771900802154638) (lf 8412490009113151242280) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570860061) (lf 107762877497376) (lf 68723570860061) (lf 68723570860061)) (lf 13429788193594314407980) (lf 3490133))) (node (node (node (lf 1409392645) (lf 131951865233436) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 78074452492296) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940565910645915652) (lf 114361826410556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 206716776947768)) (node (node (lf 1215997190170861574) (lf 123159530176596) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1062946280693858444) (lf 8781532961585907662860) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16443416773) (lf 140752387571806) (lf 16443416773) (lf 16443416773)) (lf 141304224751857)) (node (node (lf 6789122479188201341064) (lf 9371783744745506291740) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1098981675520925860) (lf 6493992585651732906004) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 106993846205060452603936802) (lf 3522857)) (node (node (lf 10625756967207516209176) (lf 7379535393577343860780) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 103915996946589) (lf 7305703376888051138596) (lf 103915996946589) (lf 103915996946589)) (lf 13503521126143666995246) (lf 3506533))) (node (node (node (lf 1105927) (lf 131952670539816) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 8191246156226359771144) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512069) (lf 114362363281476) (lf 13490512069) (lf 13490512069)) (lf 70926889492541)) (node (node (lf 46732801155093) (lf 138555109113976) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015240155279) (lf 130851279847436) (lf 105015240155279) (lf 105015240155279)) (lf 15101239449) (lf 3293443)) (node (node (lf 1946329101) (lf 9298167905236374257692) (lf 1946329101) (lf 1946329101)) (node (lf 4362543145) (lf 8781532965983954173972) (lf 4362543145) (lf 4362543145)) (lf 134706081079493) (lf 3408183)) (node (node (lf 6644080675) (lf 8855464070661142249516) (lf 6644080675) (lf 6644080675)) (node (lf 12953575611) (lf 8707755005684329529380) (lf 12953575611) (lf 12953575611)) (lf 13577380161132323242032) (lf 3342703))) (node (node (node (lf 7305658333200028598407) (lf 105564793733166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288703013) (lf 78074720927756) (lf 3288703013) (lf 3288703013)) (node (lf 1827015) (lf 122059079008326) (lf 1827015) (lf 1827015)) (lf 14093889002893577404478)) (node (node (lf 5838659603) (lf 7822176177757792567324) (lf 5838659603) (lf 5838659603)) (node (lf 11215908654132681343016) (lf 96766553096206) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 53332690034775) (lf 3326221)) (node (node (lf 846764701413179532) (lf 9150341752166807830558) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4228358203) (lf 8781650059574266019860) (lf 4228358203) (lf 4228358203)) (lf 130857387704486) (lf 3162439)) (node (node (lf 99517145063587) (lf 9150620990736868098106) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567457) (lf 103365904662576) (lf 70922862567457) (lf 70922862567457)) (lf 958547) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 9298276029010826690656) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545776) (lf 129754184122416) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16980582645)) (node (node (lf 147337511141389) (lf 123158187999296) (lf 147337511141389) (lf 147337511141389)) (node (lf 103915728511141) (lf 8191147079233580695564) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430150867) (lf 1818718) (lf 14430150867) (lf 14430150867)) (lf 70926889590881)) (node (node (lf 88520954929289) (lf 7895990175650529263644) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080969475564863656) (lf 129751902421006) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 15101321425) (lf 3211553)) (node (node (lf 999903581552427150) (lf 9150422822457658785832) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 95507501207548606221221916) (lf 8781541979780278698016) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 139104127590573) (lf 3473751))) (node (node (node (lf 4630683653) (lf 92369580261406) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 7305649318299359805448) (lf 31338833158153) (lf 31338833158153)) (node (lf 125358554259588) (lf 122058407919676) (lf 125358554259588) (lf 125358554259588)) (lf 2056315)) (node (node (lf 172051) (lf 131955757547606) (lf 172051) (lf 172051)) (node (lf 3288719375) (lf 8191291194421656813580) (lf 3288719375) (lf 3288719375)) (node (lf 1540278906820018198) (lf 140753461313646) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 141303956119745)) (node (node (lf 6107389981) (lf 8412670146501176623132) (lf 6107389981) (lf 6107389981)) (node (lf 466967) (lf 90169885884436) (lf 466967) (lf 466967)) (lf 1876069) (lf 3260715)) (node (node (lf 123708011454623) (lf 8412580083304722071596) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401697948) (lf 8707655926492527198244) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1144046262788341934) (lf 3457383))) (node (node (node (lf 1543626759) (lf 102266124582956) (lf 1543626759) (lf 1543626759)) (node (lf 792726454291169416) (lf 8191291192222633558024) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490512009) (lf 129755526299716) (lf 13490512009) (lf 13490512009)) (lf 14020102025499227553852)) (node (node (lf 99516339658901) (lf 6420178592157042720796) (lf 99516339658901) (lf 99516339658901)) (node (lf 1071953480082833550) (lf 87970459942926) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 15101141145) (lf 3514795)) (node (node (lf 33537319477269) (lf 9298185919634883772444) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120639513) (lf 114359142055956) (lf 8120639513) (lf 8120639513)) (lf 1099008066820260036) (lf 3522871)) (node (node (lf 15235063971) (lf 8855301942174068244526) (lf 15235063971) (lf 15235063971)) (node (lf 12819325103) (lf 8707800041680603316260) (lf 12819325103) (lf 12819325103)) (lf 141303419363537) (lf 3391859))) (node (node (node (lf 9740205143286557491204) (lf 102266661453876) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094009381) (lf 81373255860236) (lf 4094009381) (lf 4094009381)) (node (lf 1826959) (lf 122059079008326) (lf 1826959) (lf 1826959)) (lf 1153061709118554334)) (node (node (lf 14429642899) (lf 9150341751067296202780) (lf 14429642899) (lf 14429642899)) (node (lf 11216124835161333661736) (lf 7674728318260832927758) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 53332690001951) (lf 3260687)) (node (node (lf 6375612447) (lf 8264916051025648255006) (lf 6375612447) (lf 6375612447)) (node (lf 137451705696443) (lf 9445804903823055896596) (lf 137451705696443) (lf 137451705696443)) (lf 893035) (lf 3162443)) (node (node (lf 125905692598437) (lf 9372026955618059157562) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288176160) (lf 107763951239216) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 2056437) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 102265050841116) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 9298276037806919712880) (lf 15503532199) (lf 15503532199)) (node (lf 9445602263833815416992) (lf 129754184122416) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16980549813)) (node (node (lf 11543879812) (lf 139650862661696) (lf 11543879812) (lf 11543879812)) (node (lf 130304812916909) (lf 103363488743436) (lf 130304812916909) (lf 130304812916909)) (node (lf 64327135043605) (lf 1933420) (lf 64327135043605) (lf 64327135043605)) (lf 70926621089889)) (node (node (lf 101715631349909) (lf 9371729701549977747484) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363716799950966136868) (lf 129751902421006) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 17248821457) (lf 3195173)) (node (node (lf 35736342749209) (lf 9150539916047970631720) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187765) (lf 1310752) (lf 106115557187765) (lf 106115557187765)) (lf 138554573168812) (lf 3318163))) (node (node (node (lf 11074084997) (lf 125354929586206) (lf 11074084997) (lf 11074084997)) (node (lf 10920688686960707141640) (lf 8191147077034557440008) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12027736542807803314182) (lf 7674737355146901635140) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 8523833435)) (node (node (lf 115458788458643) (lf 138553498501216) (lf 115458788458643) (lf 115458788458643)) (node (lf 7449468967) (lf 122055186694156) (lf 7449468967) (lf 7449468967)) (lf 16711868629) (lf 9482770506747171569856)) (node (node (lf 1270064574955225106) (lf 8265105201110486532124) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 1515671) (lf 96766955749396) (lf 1515671) (lf 1515671)) (lf 64328745918533) (lf 3440943)) (node (node (lf 864779649745649816) (lf 9150485875051465343020) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592315) (lf 7305793448880598712356) (lf 4362592315) (lf 4362592315)) (lf 62129856946225) (lf 3195245))) (node (node (node (lf 9597689991) (lf 117659287601196) (lf 9597689991) (lf 9597689991)) (node (lf 3154485283) (lf 129751499767816) (lf 3154485283) (lf 3154485283)) (node (lf 14027399305) (lf 8781650085962545086532) (lf 14027399305) (lf 14027399305)) (lf 139105067180221)) (node (node (lf 7822122132367603810436) (lf 8412426952121298173980) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 7674584203072756809742) (lf 1450033) (lf 1450033)) (lf 1117015867253129368) (lf 3211529)) (node (node (lf 103914654638229) (lf 9298194926834138529820) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622837) (lf 8781587009179482718228) (lf 16711622837) (lf 16711622837)) (lf 1099008066820014244) (lf 3350935)) (node (node (lf 55528088969251) (lf 9372080992216517935150) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325167) (lf 129753378816036) (lf 17114325167) (lf 17114325167)) (lf 141303419347121) (lf 3375481))) (node (node (node (lf 110511187370117) (lf 131953475846196) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315365933) (lf 87970325725196) (lf 7315365933) (lf 7315365933)) (node (lf 62128917192777) (lf 130855172161606) (lf 62128917192777) (lf 62128917192777)) (lf 1148555359906676926)) (node (node (lf 7895918115861830975622) (lf 6862963500321660567580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 8707745986390446866446) (lf 106114751783081) (lf 106114751783081)) (lf 69825364418591) (lf 3227925)) (node (node (lf 4228112399) (lf 9150539910550412492830) (lf 4228112399) (lf 4228112399)) (node (lf 35738222026805) (lf 7674638256163890004000) (lf 35738222026805) (lf 35738222026805)) (lf 876643) (lf 3342667)) (node (node (lf 125906229502117) (lf 8412724209487914467392) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691323553) (lf 7674737344151785357360) (lf 106115691323553) (lf 106115691323553)) (lf 1859795) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 11677491246) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 9150666041026793046100) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728433) (lf 8781541988576371720240) (lf 141300197728433) (lf 141300197728433)) (lf 8121131093)) (node (node (lf 900812293645844612) (lf 125356808634426) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538393350157) (lf 7674584201973245181964) (lf 33538393350157) (lf 33538393350157)) (node (lf 1513271053890756680) (lf 130855843250256) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 70927023841345)) (node (node (lf 31337759285257) (lf 8855211860285916020764) (lf 31337759285257) (lf 31337759285257)) (node (lf 132504104607917) (lf 8781541969884674048014) (lf 132504104607917) (lf 132504104607917)) (lf 1843297) (lf 3162395)) (node (node (lf 105014166282383) (lf 9372080983420424912926) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860085) (lf 103364830920736) (lf 68723570860085) (lf 68723570860085)) (lf 68727060930605) (lf 3342673))) (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (node (lf 15503515783) (lf 76974940848136) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 107764756545596) (lf 55531042054213) (lf 55531042054213)) (lf 206716776947828)) (node (node (lf 148436083138566) (lf 136352864600136) (lf 148436083138566) (lf 148436083138566)) (node (lf 130304812884109) (lf 8191237151226128269324) (lf 130304812884109) (lf 130304812884109)) (node (lf 1531287650685190164) (lf 140753461313646) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 141304358969585)) (node (node (lf 10805780617) (lf 8855274910680699322396) (lf 10805780617) (lf 10805780617)) (node (lf 103915996881045) (lf 87970862596116) (lf 103915996881045) (lf 103915996881045)) (lf 1859683) (lf 3408169)) (node (node (lf 10625612834976808796184) (lf 7084360466799689891884) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472885) (lf 129753110380576) (lf 139101174472885) (lf 139101174472885)) (lf 62129856897071) (lf 3375461))) (node (node (node (lf 11074183301) (lf 95668786282536) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824393) (lf 8191237149027105013768) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 8781541999571487998020) (lf 40136939708425) (lf 40136939708425)) (lf 17114816699)) (node (node (lf 46732801122323) (lf 136355548954736) (lf 46732801122323) (lf 46732801122323)) (node (lf 91277957943850287122137102) (lf 122055186694156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16711868569) (lf 3195139)) (node (node (lf 2214830101) (lf 8412724189696705167388) (lf 2214830101) (lf 2214830101)) (node (lf 4362543157) (lf 7674728321559367811092) (lf 4362543157) (lf 4362543157)) (lf 130307497681093) (lf 3391797)) (node (node (lf 1335331) (lf 9371909854331165917228) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 8707745998485074772004) (lf 8523341883) (lf 8523341883)) (lf 70926084186161) (lf 3211631))) (node (node (node (lf 11208351879) (lf 138550008840236) (lf 11208351879) (lf 11208351879)) (node (lf 1342130966965370924) (lf 140746616209416) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1827025) (lf 114362497499206) (lf 1827025) (lf 1827025)) (lf 1153060609204256956)) (node (node (lf 1677910035) (lf 6346436651858344083484) (lf 1677910035) (lf 1677910035)) (node (lf 62126769446959) (lf 7674638246268285353998) (lf 62126769446959) (lf 62126769446959)) (lf 745555) (lf 3244301)) (node (node (lf 103364831715476) (lf 9372062967922403770396) (lf 103364831715476) (lf 103364831715476)) (node (lf 16711622825) (lf 140747421515796) (lf 16711622825) (lf 16711622825)) (lf 1612345298024710182) (lf 3227973)) (node (node (lf 88255274378863047984037892) (lf 9150539925943575281722) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356162593) (lf 130852890460196) (lf 35738356162593) (lf 35738356162593)) (lf 1085498367919390896) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 125354526933016) (lf 286739) (lf 286739)) (node (lf 2751782947) (lf 9150666047623862812768) (lf 2751782947) (lf 2751782947)) (node (lf 141300197695649) (lf 8781587024572645507120) (lf 141300197695649) (lf 141300197695649)) (lf 8389566517)) (node (node (lf 1155085) (lf 138550948364346) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 7231916387398939181068) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107603027) (lf 129756331606096) (lf 6107603027) (lf 6107603027)) (lf 70927023743073)) (node (node (lf 10330428900450345582600) (lf 6862972507520915324956) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1080961229026328744) (lf 8781587005880947834894) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 70925010214945) (lf 3293467)) (node (node (lf 999887088878010510) (lf 7822203205952626606120) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 35738221977645) (lf 107762877497376) (lf 35738221977645) (lf 35738221977645)) (lf 13429788191944845590572) (lf 3539285))) (node (node (node (lf 2483134469) (lf 136349911810076) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 81372987424776) (lf 26940786663433) (lf 26940786663433)) (node (lf 116561655931012) (lf 1540156) (lf 116561655931012) (lf 116561655931012)) (lf 17249018101)) (node (node (lf 11745353871) (lf 131955623329876) (lf 11745353871) (lf 11745353871)) (node (lf 1433647) (lf 108861046964236) (lf 1433647) (lf 1433647)) (node (lf 14295802005) (lf 9445804944504986124382) (lf 14295802005) (lf 14295802005)) (lf 141304224751809)) (node (node (lf 2080612371) (lf 8855337961075482624028) (lf 2080612371) (lf 2080612371)) (node (lf 1098981675520925844) (lf 6936714443421567451156) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 15504023779) (lf 3162411)) (node (node (lf 88521357631641) (lf 7822257251347178405932) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905906333) (lf 7674638258362913259556) (lf 139100905906333) (lf 139100905906333)) (lf 13503584177088541573166) (lf 3359079))) (node (node (node (lf 1006706695) (lf 138549740404776) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222793) (lf 108860778528776) (lf 101716705222793) (lf 101716705222793)) (node (lf 110514274869385) (lf 8781587035567761784900) (lf 110514274869385) (lf 110514274869385)) (lf 14020102025499227619436)) (node (node (lf 83418980732527781374738436) (lf 139654620758136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131404458762415) (lf 140746884644876) (lf 131404458762415) (lf 131404458762415)) (lf 16711852233) (lf 3318163)) (node (node (lf 4093878293) (lf 9371954881531346681884) (lf 4093878293) (lf 4093878293)) (node (lf 8120705081) (lf 108861583835156) (lf 8120705081) (lf 8120705081)) (lf 134706081079461) (lf 3424567)) (node (node (lf 319523) (lf 9371972904725949218860) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 114360215797796) (lf 12953575599) (lf 12953575599)) (lf 13577380161132323012656) (lf 3457393))) (node (node (node (lf 1122313) (lf 109962840309806) (lf 1122313) (lf 1122313)) (node (lf 4094042157) (lf 5903624713299868942348) (lf 4094042157) (lf 4094042157)) (node (lf 1958087) (lf 1622086) (lf 1958087) (lf 1958087)) (lf 14093889002893577273406)) (node (node (lf 5838725143) (lf 8264898035527627112476) (lf 5838725143) (lf 5838725143)) (node (lf 91882494649641645491191848) (lf 103363622961166) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 69825498701915) (lf 3162383)) (node (node (lf 1302559) (lf 9297915704756752678942) (lf 1302559) (lf 1302559)) (node (lf 499771) (lf 129752305074196) (lf 499771) (lf 499771)) (lf 127008761233574) (lf 3211591)) (node (node (lf 99517413499043) (lf 9298194943326812946490) (lf 99517413499043) (lf 99517413499043)) (node (lf 35737953509409) (lf 8707709976285125509168) (lf 35737953509409) (lf 35737953509409)) (lf 1007715) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 9298240002412830916708) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545760) (lf 130853695766576) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16712114389)) (node (node (lf 1206988891270258692) (lf 131954281152576) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 97318390243469) (lf 96766418878476) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 129757271130206) (lf 14295916691) (lf 14295916691)) (lf 70926889590849)) (node (node (lf 10805780631) (lf 8412499009715336232988) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 130851414065166) (lf 1482805) (lf 1482805)) (lf 17248821471) (lf 3277089)) (node (node (lf 1318945) (lf 9297996775047603634216) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899919622172) (lf 114359947362336) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 138554573168868) (lf 3490135))) (node (node (node (lf 4630814725) (lf 94568603549726) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061833) (lf 90169080578056) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 129754989428796) (lf 1630279) (lf 1630279)) (lf 8523849851)) (node (node (lf 188435) (lf 125359358771296) (lf 188435) (lf 188435)) (node (lf 7449485359) (lf 114358605185036) (lf 7449485359) (lf 7449485359)) (lf 14967038151) (lf 141303419248833)) (node (node (lf 6107389983) (lf 8855392004271011168284) (lf 6107389983) (lf 6107389983)) (node (lf 1396149973103722518) (lf 7674638249566820237332) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 59930162520133) (lf 3309867)) (node (node (lf 106113677893785) (lf 9298023798844391161900) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401632412) (lf 103365099356196) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1974385) (lf 3506535))) (node (node (node (lf 2617368583) (lf 105564659515436) (lf 2617368583) (lf 2617368583)) (node (lf 828755251310133384) (lf 114358336749576) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027399365) (lf 130855037943876) (lf 14027399365) (lf 14027399365)) (lf 14020088513050675347516)) (node (node (lf 99516071190661) (lf 6862900449926877265948) (lf 99516071190661) (lf 99516071190661)) (node (lf 1071961176731410574) (lf 87970459942926) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 16711753881) (lf 3547567)) (node (node (lf 33537319477261) (lf 9371972895929856196636) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526453) (lf 8191291198819703324692) (lf 12953526453) (lf 12953526453)) (lf 1062975421309026468) (lf 3195197)) (node (node (lf 124255955353763) (lf 8412616113201252728878) (lf 124255955353763) (lf 124255955353763)) (node (lf 12819325087) (lf 8781587017975575740452) (lf 12819325087) (lf 12819325087)) (lf 141303419363505) (lf 3473779))) (node (node (node (lf 9740205152082650513412) (lf 105565196386356) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3020201997) (lf 8191020978444014092300) (lf 3020201997) (lf 3020201997)) (node (lf 1958031) (lf 8707863110767084290118) (lf 1958031) (lf 1958031)) (lf 1153061709118554302)) (node (node (lf 10671546503) (lf 9297915703657241051164) (lf 10671546503) (lf 10671546503)) (node (lf 97318524526761) (lf 107761669537806) (lf 97318524526761) (lf 97318524526761)) (lf 69825498701855) (lf 3293455)) (node (node (lf 18144022421519) (lf 9371720695450234617886) (lf 18144022421519) (lf 18144022421519)) (node (lf 16778756283) (lf 90170691190816) (lf 16778756283) (lf 16778756283)) (lf 7449960547) (lf 3195211)) (node (node (lf 99517145063557) (lf 9298276008120105762874) (lf 99517145063557) (lf 99517145063557)) (node (lf 96718788228421268019740704) (lf 8191237171017337569328) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 2007267) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 105563585773596) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 9372063014101892137072) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 130853695766576) (lf 565315) (lf 565315)) (lf 16443547861)) (node (node (lf 11544002701) (lf 123158724870216) (lf 11544002701) (lf 11544002701)) (node (lf 130304007577741) (lf 103363488743436) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531287650685304900) (lf 1949806) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 70926621089857)) (node (node (lf 10805780629) (lf 7379535384781250838556) (lf 10805780629) (lf 10805780629)) (node (lf 11363716799950966136852) (lf 130851414065166) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 15101206689) (lf 3227941)) (node (node (lf 53328528793625) (lf 9298113868637915480104) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472891) (lf 129753110380576) (lf 139101174472891) (lf 139101174472891)) (lf 138554371768492) (lf 3440993))) (node (node (node (lf 13221568645) (lf 131951999451166) (lf 13221568645) (lf 13221568645)) (node (lf 10920724715757726105608) (lf 96766150443016) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 127008023044231) (lf 108864805060676) (lf 127008023044231) (lf 127008023044231)) (lf 8523833403)) (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (node (lf 4228243471) (lf 1146892) (lf 4228243471) (lf 4228243471)) (lf 14430150809) (lf 9482770506746634698944)) (node (node (lf 1270064576834289692) (lf 8855401011470265925660) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 1564839) (lf 8707655917696434176020) (lf 1564839) (lf 1564839)) (lf 59930162274341) (lf 3178801)) (node (node (lf 1008894837821505688) (lf 9371846803936382615596) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592303) (lf 7674728330355460833316) (lf 4362592303) (lf 4362592303)) (lf 70926084202577) (lf 3244397))) (node (node (node (lf 10134560903) (lf 123156845821996) (lf 10134560903) (lf 10134560903)) (node (lf 3959808045) (lf 130851011411976) (lf 3959808045) (lf 3959808045)) (node (lf 936859236700815496) (lf 129755526299716) (lf 936859236700815496) (lf 936859236700815496)) (lf 141304224653501)) (node (node (lf 7822230220957885309074) (lf 8855148809891132719132) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 26941189365801) (lf 90169483231246) (lf 26941189365801) (lf 26941189365801)) (lf 1117015867118911640) (lf 3227913)) (node (node (lf 103914654638221) (lf 9150666010240467468316) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526441) (lf 122055723565076) (lf 12953526441) (lf 12953526441)) (lf 1892455) (lf 3440961)) (node (node (lf 55528357404707) (lf 8855464075059188760628) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114325151) (lf 130852890460196) (lf 17114325151) (lf 17114325151)) (lf 132507057660081) (lf 3408249))) (node (node (node (lf 110512261111941) (lf 138550545711156) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315234829) (lf 87970325725196) (lf 7315234829) (lf 7315234829)) (node (lf 1513271053890756680) (lf 140750776959046) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2105473)) (node (node (lf 1253401) (lf 7379472334386467536924) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 8781532962685419290638) (lf 132503030849705) (lf 132503030849705)) (lf 12913153249393756520478) (lf 3326229)) (node (node (lf 6375596047) (lf 9298113863140357341214) (lf 6375596047) (lf 6375596047)) (node (lf 35738222026797) (lf 96767761055776) (lf 35738222026797) (lf 35738222026797)) (lf 1007723) (lf 3178833)) (node (node (lf 125906229436549) (lf 8855446067257749012544) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744817) (lf 108863462883376) (lf 141300197744817) (lf 141300197744817)) (lf 137455329886418) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p23989 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c3cb478d8f461e323d4c7d10f551cee3e8873a8f4b1fcc3ea479d8fe61fc23bdc7f30f5114b63ce852c8eb71e743ad47798f922012364c7db0d911dc63ed87708ea31fac3a846c58fd61b122f9c7d90be51dde3eb85f28a5b1e9429644638ef2118a3bac77708c51d4e3bd84628ea31dd423143378ea60cda3a7c751066d1d363a783368d8f1d3419b40138d8e004a368c6d100251b3636680128d931b2400946c58d8a004a6f3c03f086135b61e58d6c9bcb1ab469a479b8f921e6a6a0c14d016a350404b4de380c6046c01d8de188aa02126efc345023a0c9406d4ddd8eca1b72032c11b1b62093c1238d7700ca06f2114c2c904511f2e3ce87ca9bb719ac2d740659aee0ff417e834500ca02c26e7c11b1b9d37662058dd09baf016421086dd0de21dbc03a8077014e02a421d80eb0792084466d4dd580620a3c29f86ca9ba3017c6e84dd387fa0b3c1894dd180c20d126e7cdcf01b9336e6c2807506a2336a6e7c01b0105199e333823a9b9b34042c54dcb888a00c46e3cdc7090537260128dc88dc31d743704dc99b86371e3c08dc58dca02426e1c4490905023628484848117022c00a808c99c3014c6c2420b866e17cc670874c8407082c00c82028e1f1b3c3874755866e1d843aa47098fda1c226e0c01f01c136fe4008dbd8fc2189a6ddca9d170f05245c34db98dba1b963f686e49b6f012c2184db587e230ea6d9c14f15a101b603680209b3b054455e472f9b3a1cba6d8c05d0076020a1bac3d706e936be0a5815114f936b61f482f29b57049c0e147b38fc61eca6d4c15115651f563ea85f29b4f00741024da5803a08023dec6b7120d01ee3de87ed0f0101e603d800100f11bf63ed86fc9b471c2c6d0c0b50281367e3f0879e9b3b1fac3b142d384320b4a389c1a70e0f1c1c3f587129b37017401c80868e331d7438c4d9987d206aa6cbc4bd0d79365601f845b0861364e07f80dc8ccb17dc2fd866486e719141b947578fda1d5a6c8cd7d0385363e08d80848eb31f243ac46ed8eba1bb238bc7c90e2d363639787eb0e7d362e01280929b131d143c24d87893234fa6a3c14d1a8d361601280769b0705246bc80b51a811c363e4870c9b0312bc06e4d7f852a0c2a6bec401081e0d12662ccc50b1935ee07f81a5011208ac17a47458f3a1d1269fc0311a7d35e60168153012135de0c18187068935d61098cb69ae733142c547c38f3a1f0a6b8c04b086535be01f845b086535b631b86830b5219b26b5c0d51ad30d6c1974d678396330a6b2c0750ddf1bbc3f586da9ac7047c0e2433d867a0ce40ca477d8efa118a6b0c7650f01357e0188d5d8126356e2408d598dda1d743c34d57809e34a604986e700ee1b7e3ed86de8ff734a43fd4d558de2354e3f687bc9aa30b0c60f4d4f89ba136c3538d4d8c2e34c26a5c3d30d52106a3fec7fd0ff53526272817f0279351e05a813c9a8b34f40494d438de21d963f687649a8304f466586e29a7f02442148d3d8dda1d743b54d3b8246021269cc0cd16e51c0e0778790896b3034601844517f10d7e30d835f074e07e4196431f81de123425a40c981921c0c18f4d37824e021269ac3671a2d34ce19f82529a630d9c31947918c0e32fc3158d290f21336e11d833719b61c923a4c0ef197d15ae297856a8daf1b5c3a44d2f87a619ea696c6430ce91e2e3f9878a9a570e9c1ab861d065d34a63fe87dc9a4b0d4c692472b8fa21caa693c75f0fc31f8c3f04d258482348e3158d218e561f443f241938fbe18aa0c6c3d10319063e0c7834103251b5624686d50f1a128a68fc1a90e2b1b943f687149a3b2afc68dc14917391f4e1e683708f2b1e543dac7d10f691d1e30c835d0c651c0e3a3810c8db31b643e985f28da71c0c369878b09451d1e38187f30e8d1d2e36c874b066d34663af87298fc61ca23d7c7fd0f5d1c06086833719b61c0268bc6150c651f3e3e887ce9a2b18841984d1387ba19ec16583449a23049c0444d0f82922c92686c12301112a6613b827915312a0e5da827f1505342e0f0823a8ccf1ebc3fe87248cc709fc2ba858c8adb1ff43c842d78c8619da16ac2d5067e0b5a114c1d30451157633385f50cc50dde32283768aaf0884298856c883b155c2fb855c8833107419c84188c3f187c2aa467987a619e2684c15b1a0f010404d440d881a0ffc1a24d05854a340e021809c9a031efc3b3c7db0ecd09661af825919ff0cfc20a473d808a10c2163c2c7066e1cf43f1874e99fb011404e4cfb86be0d940e1425b852e027210ec21d0ae1095612a833b04b533e6017828301260bc437287ed0e8133de3f5872e8d97024c37386cb0ece10aa67ac41f0a7e10aa39bc41f0a7e00dc21546cf8d9e1cda679c037083e10ac0f48cf18ed21c863ce872099df11a423582da8e631fb43984ced857202a238dcccf0e3533ae0548cc7998e1cc2661c02f1986024a674c0370466111c673c05300ed33962bd82b704c9338e25985f30f2633863f987d48edb1fac3b64cdf8b7a162a66ec5750b15336e3fe874a99b30abc2db830e99af092c0434cd58e5e1fac3714cd380b202a2668c6e3199f1fac3774ccd822a0d12665c7eb0e0d33263848cc78fda1bc2662c7c30f3a1baa661c1e70dce1c7e3ed871e9983183432947a18f461e8265fc48d096532f610e8344997708742b64cb98a52150a65bc5290ac9) (q (ReplayFast.packedGroup 6 0x10ea79ac57b1bb53cce290840903893cc66ac84849e5f009402787ed014e361403a83c901d20b7c10887aa9e5b1dfc2404f2b8dd61bdc0498001014d3ca62ba82689e4f014c21d4f259ac210a237dc0310121033e0828147016a033c37d8ccf1d553c8e042808701e21f5a68cc34d1a313c861098d189e3f09fc40b423f842608fa78ec6050c4d3c6e010821f0689346612083f79a320fda298c0490a610f2e1e5866c9e33005400e82089e2f0adc1334f15888a1202789c6370cd90fce303868d07e53c462e48dc29db7120c77b80a899eb05fc2728edb014d199e37386e50ece33d4333842a9e1f00bc14780929e1b3bac6e147298e521fd2785c3df0cf9096e021825a9e13073c10a82649e0f072c761c1d1039e1c9a333c0530dba1dbc03a8077087a0d443334d278dbe3b0a393c23b0e4e150a3bdc0531c9e00ac20f86dd0ede1e0403a843b0902040c28581a3012234fc3738e930ece184421547278ef61c9a1f9c6291a4e0fca73bc0271ced3c167798480822f04a408b83449e07381c36d41358e621b942ba827f0eea02540498135000a09a271ac277039638d2780ccd11c513bfe0e580129dfb104418a4efb8f86162a77cce070efd3bde37c87869deb02d400947238e461f12779c6e10f0d2cbe13b8b2e9acf09dc6b34ef180a6393e0128e4e9ddf072c05a86c49ddb154414c859a83cf072c0f34eeb8ee21e0a774cd590125385e05a8e169dcf0bc40558ee5999e1cfa771c17b01553b860058eba9dbf00dc3978cf49dbb006c0444edb8df21df276cc02b088e047476bcd4308553b063108ec09dab38840a04cf1850a33c2766c5350e793ade0918db099e315cc766812a8e2315d43be87110e723ada1e1ccf103cd0b1e1e182c69da708ac1874ed180360382767c76508553ade75b813c9d9b1f0c3a94ecb8eaa1fa2764c0370a7e10b2763c5750ea13b1602c80a69d8700ac21480751b2712646c94ec183fa0cb275fc5750ee914c625785309d7b0ae40554ebb8aea09cc1324eb98aea099275bc00f04c93ad61618cd28e531ca41204647816a3a6a1ecc64707b219da759c3e106253ac614f809c9d5f0b0c7024ead8a8e15342ff4e87804e013c73b86db199e3a1a755c173023914c6226842e83af088429881d6825714fc0954ea98932337e3b38428825715cc66f4119825604641a24ea789ca1d42752ce5f012d3a8e0918ea180ba343a74fc03d00ba335a74ec6dd0dca20120f8c1f10041360e0ba84e51b053a6e0ba84e50279393e0a98e4f1ced3a662bd82649d2f139c2748e95894617ce3c685f28ccf084c3338d749d27123425984a30f161e4a748c4af085d1c1e38381a8824304846e84e8f82f606a2746ce8303523a2e38b86f49a1b00ec6864e89807a0212743c173014d3a1605a80ce9d0705ec0534e8180b205cc0a48e7f814e33440484e7d8ae6169c2c54e4d8aa2393273dc04f00e939e672f80909cef041403a4e75856a02a2739c039013539c636786cc9cdf0a94736c043014139ae14f809e9cd30a0c04947a382fe1e8a733ce5d19a539960bf80aa9cc7049c6874e618126397e69e842a9cbb1bc437280929cb702d40a68d489cb309dc6f4c57b039637a272bc2710af6362c376877c9b0301246c04db79bde1bbc03940e58aa236da06fc0e5002e037a72acd8b1b723612661c00b1985394e09481c49ca3011c102801f01b9393e6dc80909c9b0a647114e139c26362a725c17f014d39263718ccf1c55391e1b382529bef05bc6fb4e09807e3822722c45b0109390e02e81af030e060c3eb80828f931bac37186cf199e1f22720c00b015138fe22785511bcd38f601781cb012e33546724e3b807e049c7044e399c5638de37886e5012938d63628e309c670a7c67e4e318dc6025a717c04b0aa210d2360c6c30d82190c33e4e2d87b2191c33e47778a861ea43bb4e2b856a334a714c2c30fd9389e66a82649c4b12bc21a4e238ba6166a710c70d08c5387e29a859a9c3b107c02984470da21dac2144e1b807a01741258e19824e020a70bc4e50efa1c4409e4ccd895212b42ff4125824a333270ac76b0dda0242709c031088e3384708c1e10855383e01f84af1bfd383607f8499019d382e02182970131382622780630109381e66780a69c0b02b466382649c07006c0424e01839609926ffc45b085d00463988575056a1dd400882649bfb15d40e586d10ef937ee6ee842a9bf3049c0454df7855e02c26f9cdf304c937d66e880828dff1bfc3e24df38e721df26f8c045013537be0278cec9bdb10440e14deb8f4a1ec26f4c2c304c9377e0e980209bb310442eb83128aa7012421a454b8a96154c2ff4dd5822a1f5a6a0c0471bbd343e01e824b0105336e1fe8dd8900b009404847f389ca1e8a08ec04f014d0446088811d06891fc63e7874e8fdb013c05447eb8572334a3f1c17f1a92002405347db803e036a3ecc00b01591f5e123824f06891f5602786e30fa3333c05447c98152002c13247ab804a336a365c0310d951e8e0168d408ec3107c6ea475d829a343a214c41f085110b620f842c8857107c2154439884210e221ec421087910ee210843a8e5b1d8439647058ec21c123a6c7e30e991b463ae86d08e731d7439c47238eba1c8a388c75d0e211bfe3ae86fe8df31d7437c47758fda1dd2009c7ed00251c763f6871c8f2f) (ReplayFast.packedGroup 6 0x2de282acc910af63a9a829c27717a541461938dc1040603fc1158078a09f13940ba813e9bbb112c0238203041208ac00f8d4301c603fc24c80791bba3e32826c50b0a1e326a825c4450905412628584849ac310a46b08486a08f082400f811f1a8541160188f94a08735647ca47398e721e1a820cf31012140fe310832c8bf717d42fd8558a07b1b1436d503b8cd6232a81cc031088a40ca7f7c32704050f0e01b83c2873309ec1cc4e35805e38d21f9c34f07e538760158e1c802309cc0084f5d88963d723d1c4e50f4538f61388e3c9f1f1a4c7f74f61806a3d82296c0251f1d033e01380ce8847108c2964ed587a23b527cfc03d1f3d3f961e08fe49fb70f1c7ed4dcd9b9a10aa7f6c3a71fd940de022842e9ea30d6c7a850358af609a2819d02b090540c62028314a05f1b1436d8076a05b336c0e2445380c6114c66b502b9ac210aa814c6eb0af63e9a16cc3cf05b13f9e01e8fe68a5f14bc65d502788aa34327d0c0471f4140962218482a04704446a15021883e34fa80fc045014140762278de6a03711646f34f5b80a63d6a80cc4491f0904ae142812a9bab40640428dd5010d4066030805f024a1f5c0455017854e02726c7c03b1b1d405608d8d0e99af00f466b5013857233e269bc05d1a6d40460318de0a01f0aac67e500d888a1cda770c77f199e1e0439882b51dc239d238fc71f0e65402e07487aaa013034c0105007809e3a0a329c6d90fde194a323c1470c8d3a160a38e8480f701ec6e14743856e079c178871f0e8540162dd84829da70abc7694e2580923892801c03f089e10ba800c7630ed61d9c66786e10f0602a403b82e509050f0e1e1842a9fff142c24044b7888e3cda228c451096e136a7fec6db199e39d27fdc51f09153a360bd8e8c9dab06cc20b4ddf86de15ec76a406b80d6377a7fcc63b0ca53fde0a68ac09b7736bc6dd4ff589ea1d226b4c62301b235a2316c3530c510d561aa8f5e873f0d4c3164377873e0dda6decdbd0fe93fce3f086289fe315b43f74fef8c0618a27f6c3571fd718741964fe981aa058a7f3c24b04090f761ee867a9fcb1a1c337c6370cdd0de61ea83789c0f381c402414199ee332c133826308c2003c0a04fe38c523f863298fdf8f3a1f7a7eecef71cc93f6e31f866e9d3b00940278e9d00ed3f661ac862103f20cc23a6c05500ae1d321fbc34d07ee08ea7ebc35d0c320cb21ccc15106de025c1cc87598eb21ba27eac2af06253f4e2ee8fd18cbe16727e7c7fd0e4938e61388e389a7711442454323807634ea100c03d064609341004fcd80723e8a7e5c2f1069a0bca7e4c1cb19c939a60178e689f8f05bc0524ee59bde0ae47724fc59cea3b9677282f09f870ad41784fc180860a8404e4f178af63c5a7d9c05308923ecc6e14fbf86b60caa0d7c05d1ce606bc0584fbd837a13540e04f7b8fda084402780a7004a01d407483c91ef505de02a8177014d3eee091808a9e073c0c03a4da7802a369a7dcc5ad0f9b1ce43e64fb78a3e07127dac04f09063ece77980769f6311246e18ef319c13ebe01c809c9f5b017412782471f5735dc0584fa98992022a7d3c6cf04d13e960af829b01313e8e0af80989f430c9c1004f9f848a074c1004f9d84960c527cdc54f0a9217fa7ccc17b135105e60bc811c9f2f16ec2424dab8a3e36aa7cac27101253e4e2b985790eed118e2ba827d06de118c3a9870d0d9e05040078f289f230a9c04f4dff807237fa7c7c157012d01ee03d858a9f1b00ac22584289f1700c42144f89809e3cbc0f08d849e133c2465b4f87859a0b2408b8d7703853e16029843c8bdb0a2c049451d8a3a122a253c65f0b311286201824906290b1e1638268866b129c2f684a0821f1834253410b821e0cd40854dc7805a371a7c1c7e30dc53e06232846709753dfe6478715888a31ea0d6c1ad0e2a35e27bec44b009e1b8c3738ccf0dbe02a405380771eb603a41e482111ef70d443804f059e0a01d27bcc12309bd3dde029844700e93dd600f801901c137060238dc104113dce691823a9ee3110c73c4f6f891a128a6adcd5b01213db62e584869ed7052437d4f698896298a20bc361082d3d9e22584809ecb170c2414207808e038400f82069da300ec768808286ff0dfc43b48099012206c06688229ec705fc08e4f6182b20242456c8211046109c414489f913e22b421388b69ebf181c31449b795c62bec29f8b1c9363217c23e8858886b152c21a49ab90fa225c1be888a886b012c21a49a9809e3c0c03b49a784fe09ec61b49a5934a26dc4d4837d136126964d289ab070e269a4d2c381072226927aec02b1bf63d6a7a8c0d91ea13d6e225802b00e93d6601880929acb013c6b280a88fc7332c66787e29eaf1b943c084829eab17442ce470b8e3e1c2a73cc0311cf13d4e3b3842a81eb03d40104f518c460cc2789ca8d0a7e2b2a052c04f01491ffe31b8f130ca61e743ff4d19877e0b8c1088d189e9f35842414f4d806a10a23fcc6d70ff135160188d4508513d2e02780769a87011c06d46cb883e1b2a4f0cd4319a525ee6678cd2925f2784497813112f535266648d489e93005c00a80fc9e8f15cc3a84f458b921212703c04f1c0e1b8a7a1c03901093b1e2728ec69e83016421e4f3f9e3a20ba79ec27f01253cee0a4828b012903de07b80f101093ce601c8eb0998b331404b4f3780b2))) (q (ReplayFast.packedGroup 6 0x1b7c05380a9213e01d26fdcb1313fa09fc6fd84431a32320a6fdc4111906148c52d80311b16013c37186e7199e1b7c03a807701fe08ac8504d198bc2429a4fec411162642cc4fe828f1472112c6fd49fda16600c458982dd01261bac3e189fd1a32112c53290ad147134660188761201527f60188581084a1074208867f032e426c2258a390a7e148404986eb0e421f0c2ba8e4103ce162c68c847d13f9426e2eb803101261b942088761213628e2859c27f216537ee6fd85b7090642e63bf8783199e1b7c79750b3962642cc0ec803105ba402c2258a65216f0b0c720500b81261b9c36f86e3199e42548058a64a16709fc85950b58062024c37386df0dc6333c52d900b809e1fb4053807505760afc80550b38bae1044859844b14b542ce01880930dca426c52d50b1806228b458f844b212942be018909d15e116362b985bb0b1942b629f90ab8ae616ec2c550a985861f263e48092a14f148c2454e4181261bac37186cf199e390475c4f259e4a120a852c16f0381428e0928df49daf0a5418a4dfb809e09ac0188ed7055e0c341158fb500ee16146fd4ed7809e00c476d87ed0b0a3b5a850c1c3062602960b782af0149427e07483c9058b0b143d546678062199a84ec36f02a20504718509b809e1b743788d850fda3f561158fd49f8f02d42644423855e3f1c0e141d183a2108a84cc14d0121425e2dd8cf0a12b16ec7744e5f812e14d472f5093829a3a9c718508da11a2d62848c44719c1030e0618074a11f2d643f98c8aa11b319c5cc8ef114ad1eb629486110dab150c36a87aca11741546454f498a7e2f4a028c051190515e62bc84e30ea13a6e0a48e9a897312e47a4405188e20142844c4450896293a821c46d1929014682f8c1300a232742e480311eae17b27d1c14d16dd0d5e1ab83449ed300c482184829e2f32a4763c50b1abd29460218fa2949b00f469b4a3580163ae2177c36f1e2d01466418051157e3b1c221844b05de28d401c8a3e946b34dc51f42ef88ee111422590890072010c23a8f6908e2293452882ef14694226222844b088634dc843c4711495421623a8c96a10715d46e64ec79826327423a85c9083e32542418ec70efd42061368bdc9b2314846c8507f883a23027d1c2a11f4541f615b857b039637ca7c9c11f1aeb057419380de8f1b3dbc3c68d748aef15dc7c9405180a2320a680c42b1a02163a83dcce51b1a37aa389c1750e26191a7cbc01f1a853c262b987748e931e5c3a4412b8d6e106202dc07500ee03fc115820680a3016c09580509d7716ec2b9853f1f2d3a5675f87808f4b0abc2da405180a2304a24dccbf0f2a3c22144c14b06de413a028c051173908de36280b7816e3a4a03cc1d50a65014664e8a5b0b92120c2e487811aa641e42ba802b0eca10ac29b8f8d0c22107c02887750c72123c74a40518b921e046a9907904e600ac3b2842b0a6e3e3430887830dbe1cc40828e77093601e40058051046e3aec79482890c761e9283cc57504e6163283bc3e91bd50d5602183549fcb123476fc5f31edd3b2e2b9858c9bd70adc13782f29b5b038c00f82088187030c36247b78b923d3a3c6c78d0f6d32e630888c5997232dc3d787a680b7016c64148b589ca118a17acedf1f9d016e095847100b60bd464e47b18a7e0f0a3c9c2b710e51b1e29f8b7885eb0bd45ce44c989ca377a1f3cd210c510bd617a8c1286ab0a8421c42f58b921b1c17a8081114a11dc2f342f58b921b1c115805d0072021424187850e8a11dc04e85e7043a09ac40888c505e20bd40d2821507de0f9c1f888b90992134c26088af118e22d41aa80eb1d951b1e6cd805d0072020c26a84750b9211dc2f388b909f3142c64a44a39ffe32a221cc16101310ace2858ca88563093408c808280b7016c565424d849a09141a2428985620acc363423f81e20d1207ec2891b59016e54b847100b604ac2e48a8d15621cdc3b38783209502e608980b901f9016e53f847115621724825877f0eda1e143c0812b04e6076403787cb0eca1cc43848d53083e15d439f87750b1a016c15b823f19ca16bc00584f90875016e31c82730a6e14f402d8429000210ec21e84931bd63c2202dc63904e6123c3d286d90f621e4c3c48f09094610f421c805b0c8e12ca7e7c57504f238027cbc2791b993d3e7a7873699e315cc6e64cdd8a1611fa3c3c53f03cd1cfe1398cdc847f16f42b987cb0e8a1f0c13982b70b1a16bc2d682f105e63f2c7f28fcf047d1c662228ab089f70adc2d742ef89ca107c67841a989ca3884323412b888611c423a847703522adc83a8d9b045641d401c809d04d6109420f84b51732323c6458c91056e16f482a87bb0e7e04ac1778bd307d23f0461641a98bce110c212841f0896111482d84b5149e2ac463d8c7518fa172402e80391ce6142c7cb8085117205143bf878701fe130c7a38719035213ec45a507598ce111c52b41f183fe07c2839c2031a560c525c3c08f1b5e2e1a838c157172d41be5e78e99190d41b6193815d077310141dc506b82ae2e1a834c47720cf11c463e4d3d812e34f42145029806205441b79029012d419613b8bcaa0c70b340c380b0a0c316fc650505f888a31ba6d8c11b1b6141760188ee99dd2120a82dc44517253a660e58e98a0b329642368a4a997b0dbc61745578aae08141248cbca05740ac7ff505784ee) (q (ReplayFast.packedGroup 6 0x41a483185e318ea107485983969433112c2229086901f09fc40748c188ea32aa407c5c520b91fa6272815108c51efe3268eca8e5b0d4c7b946638a7e34022ebc4051afd114e5e58c2c88473f545eb41eb8a1211fa052c53f17d10236052844303d6429c046851f0916176413f8c9f1626427c52d41eb814a110c13f808d0a3e122c2ec85b7006207ac0938df9061207140a280970dd61f0c64f8bdb0ae614fc2c541eb814a110c13f808d0a3e122c2ec85b714b6327c0f58bda873714fc5f341eb9b1615cc1cd408d99060294225808d0886429c52d408d990609fc05284430bae160421284450896107404690b3149e31fc09385c510c2022c18288c0811b09fc01880930dca1e0437387670dd61c842c08425083a029422584430bae023429f8ec914b6049c6f188610116203c182822b118207ac2e28d38811b2fa423685c5011a2f8a1f2c5b919250e6e29f8d728033007400c43978cd619ec50c401980320212107c0631cc507ce0318440814b029413f81f305ba00c41cb820f0b4217645b08c2f02b2025c28f8d3b091631bc22e866714b5083e1cb80a504fe07cc85081d90bae0b74018820f073632d46fd8a67049611746fc439b96c20e6c2dc8c9e873700c41cd845318710e6e0188573198a30ba1cbc0a504fe07cc85081d90bae0b74018872d08461fa42db839b217a30ec04b8e410dce1b2c15d82bf0dbe160c1cb804f07ca39821cdc03108461fa42db81d905ba107c81187bf185a432c04b86eb0dc61b9c3ad86df0ece10a41cd83978cc6092c1cb439b809e0e6c73047e99dd230b42298c928e5b2c845698b0d15e24314229c57519890dae2dc8c90841f2c845698b1f215a2bc2100d0b1161d0296850829504fe175c2c08031162608040528145012e1b9c3b3842b0a6a083c52d83258496369c731420f86d63a742ec822b13f902961008b1321420a54202827f0bae160401880a50496114c7ce830b0bb20abc6378c9f194201642b98cf10a6a3f9c6d381c719ae381486390a4814b00c413f840521420a5458980a514b5080658990a104fe07642eb82dd00620c9485a8295080a092c18582cb059e083c100466394ae408c533442396b2408c5b9436b812e1b8c6678295080a398474e885901fe08ac4fe830b218e108a052cd8b0dc61b9c66786df01490c9614a840503b20b742c085e31f3a402c52b8dfb1921083e092801d1a1d080601e824b040107ce85085d704fe2c4c650836b0f7e1b2c29a803103e6083c0a280970dd61b9c3e18767085212643968a5b0236092c80a8ed1064a198c2db8dd31ba11cb60188145012e1b9c3b3842909321b7c37587c306d616042ae804f00b61d1c33188cd0d3a1a7c45e81b91135083e01881f306d6011c0ec820f14b6092c80a8dcf0036018402f849908521da43e186630b6e374c6a0420f8a7a0b742c08031083e013c6c58e611a8a1b8c37380ff09321b7c06f80dd00ee1d1c05983510d8a083c11d872d0fd2157431588cc83e71b2c1b5803103e642dc65a41f38a6a07cc3dfc64d185d07ce01881f3028a025c37587c31d96327a0f9c0312046011c66f8d570f7e30e40f98a65202a336c7db41f38062362c7308d450dd603fc24c87c301be198c0f985b71fdd1efe02380310f7d337e0238031003e007480a8cdf14ca39846c98d448f7f3b2c66f87bf04963aa46e74d57806208147f3822b19be355c5324cdf9d961f143768d8b14b50ee628f8d6286d700c4202829502ba0c9c1dc83b10c960dac02385751a0214d4104801f038e038c134849919be1cca866c581134d3cbe13581d90062120c3c0877f0f061d9466786df08563cbc29a8fe714853696023811b0496369468750cb985a05645ac50bda17a30ea052c04f1cf6361407f822b037a02941854f03809e3c0a7dbca651922046c7db50c98a7e2f6a863c4890bc543162e28b209f2f0c9c7cb50c3803e006407150c18dba1bc479743e582021eaa1cdc15902020334061839b039e0f943d550bf89063bdc05550bd82b22d9a85dc64d11913e5e7cb8fa0a15b16e42b98cc4a04717147744fef82a20e5a7eac53f0e6e1da439086cf1f9e3f540f34cc58c9a05646624397812e1bac3ad909d06de0abc75983969daf025c6ac847e9d9716e476543d587aa408a678c5b919e139866c58db91cf537ee84d8d8a99870a547f74bcb8c9a054466249fd880a3b5a3c3c5351cc1175e4fe8dfb0bae0a3c22181270116092c5ed45d79bf627f42eb81270822110c68c90ad0062022c1158521038a37b40a280970dd61b8c3908ccf0f0e05bc01890b31796079c5e94bcb888a330c5e550b38a7e3d24857c44517951e1e115803108da378c3c390ae9987330c05350af966a1e8c5f145d79bf6110c68c89fd0822160421290ad136e42bc2eb8031161a2c7c85587c50a42049c37681c5028a025a857c581084a27f46fd90ad136e10748578443024e022c17b8860a15f1044189822b215a10440188ae30a42049c0e28145012e1bac39081e6a15b110c853c24b1bf137ee6fd89fd08ba34626fdcdfb0b6e09fc01890a39dd2320a100c201214537ee6fd90a18ec22f6a6fdc9fd0822092c7ce831304d637ec15780311c8137ee20889fd04960c4c1578f9d052a09ac85749fd962627f46fd85e114ae17842eb827f1922427e7808d8aa137013c37186e7199e) (ReplayFast.packedGroup 6 0x9fc12580e300621b2c1de84a08b5711ac5cc43bd8b6e3ba21b5c27f08a2428412582950be62c4c36585351b4e187c2d5803101261b8c3b68ccf0dd61b3c3658d450aea175c1b583bc8c3f4284228824b052a09fc2f98b130062024c37287811ffe3ba481190950b6e187c203830d055e390230fccad08e632d2071c295006210940718cc3028a397a2f9d0a1052a1144125827f011a1b2c29a8da70be616ac5cc45f3811a09fc22890a1007a092c36585350062024c37586cf052a08140e38eb9055e3ba481185b705f62eaa2ebc031215116ae22e8cd68b07178428e452388ba3eea24dccc30a6a39e40a280e2859f0b3c1a244518016296a1fbce810fc641621ccccd30b4e3d021b5c0591e823cdc75a81771d06126a162c173069905f628a848a8017002c235803104fe024c37386df0dc6333c3b0800b05ba05f41a7836b0732013c7308e4f02062d44162866687332b4c7788b0486d700c404986e3199e351424c8b13009e39847418e4f01fe2da428a8450858b013c0bc82c501510d3e0468b9c82fb00c413f809300160b7405f817d06d611a41a7436b8062024c37386df0dc6333c36585370a7a3514714876d00620dac582434f8cce31f20bec27f214205f401880930dc6333c589804f1d06410a0bec03101261b9c36f8d4509321b2c29a84230ec2023416e8b8915ae013c6c2805b062e024c3718ccb0dd61d6c3678151069e42741b7839902fa08441ca864d07ed128629a886320e6160c433436b80a60dac79380eb00e90fd60758e928783054c599436b8eda107c7a38f2706d6123c7b785790be50756283848a82e300c466183271f4214d400f842b1a861dac07f86e11cf5002e0ea8a5703aa023413f83c1161a002c238908c801700c40468b990ec21b2c29a8bd301261b9c36f857507ea1b8c66586eb0d9e351424c82dd084630b41a7836f079205c4794800b039e1eaa211c29520a10fd604986e70dbe1bac3678bd305ba099c132800b039e393c6c2807516b208ac0818cc30f560db461643c18062024c3b082dd1bf6199c1decc91040311bc63341d594b609fc0ea847704010e5e2388c6e840300c404982dd19be199c83341d584fe00c404986e50f02337c0ea8fff023a2c6c239820083ab1d8404682dd216a2b5a08ec0930dca1e043718ccf1cc204740cf848081c7011c1938cc31f42007c0ea861f01c50dae3b68e931e4d0d3e0a8834d86de3ca4007813a85f7101c18641998f021dfc3c186e5199e1b7c402811d033239ea0c4c40706210236046818908860bec1a7805d20c602c40c18be285f70624221836b011a065c2c0842505920b44166834f00de11d474f8471083a15c41cb8d19014a09fc33d8ffb05ba0bec17f8301136a273c4e5898d069a0f047904397811a0d3c1cb81270a4202bc6f643978b021094046818908860d3c74f841d05a20dac052827f0bc632d41f289cd05ee37e21a7c08d17960626046834f00ba398c046846b08ee00c413f818908220e5c6b18fd517cd0e5e13f808d08d611dc01885b7072d062613f808d069e01740c480b102de11ac23b847506d600c40528d41085632bc3b18fad09ca332c6d88d4716e90626046834f1c360234157834f00ba418c23b836b077a10441fa827f0312128421141898e5e0622211c27f011a11dc0188d6308451286046827f08ee0abc018847b1ac628621fac36b011a11dc15783bd006216dc2f0827f072f358c1cb43bd8062029421587690d9e0ef413f84a0869f023423b808d08d60d3a0c4c08d06d600c41cd842b0ed21dac36786ed012e05141de84110a4634642f081c1038a062426b86c0877b3f3c5f5434f84fe0d3c0468471077a08ac0188a6518fa014c69443bd877a0d3c13f836b196a10441fa8312877b0ef42d5824906d60d3c0468d39196916ae2eb83bd0b5627f22ebc27f069e0abc018880e8b570d3c13f83f58b6e417464843bd855e0d3c0188a18869f0234235808d077a11c4018827f0ae60dac0cb82dd084a35cc22f8411135a1fa41bd82950bae0c444d989a3043a16dc1df83f5137237343af85ab0a7a1f844df86a7137a0d3c31447e9811a11d420f8cdf19161fa461649ad884a117c01885730b0210746ab89d70856425c6e6876314ae319c2d3876d1f092626753877e877b023423583bc8e5f1cbc5ed44a18e5e2fa21dec08d055e09fc1b58d631ae60ef44c48295094234e24c4c03119be427461643bd86d609fc6b98411011a358c0ec82c9032e0b7421282fb05fe11d46bf857108be26e44c489b304260fdc1de83c1135a38b44df4d7f88e202326b9ccdf19250f962dd83e49ac71b2c6abc031212a3d226a0c573014a425c1f28dcc9a7310442908f8699bf16ec82e472f8e6e1cbc74c4cc5882217841884be38fae37e25e5c47114b6111c6374b7388ba3a7a50cc39b08561da43678fcf17cd0dae046846b06d5203e84e8c3888a730d48498b44872f0e6c841436b8cfe02342c08425072e09fc2298443101e017423b8e9f0bc60dac20e8f49139a37e4123824f05ee3eaa407c453072e0234238907488a709fc1cb808d08a611dc70d880e88a7023423b839719220e5c13f880f0cfe16042f1808d006210942b985b908e2117c4dd829508a5203e0188f4919e232421cbc67f011a160421285c5101e110c2228a1900ba11d423b84711d3e)))) (q (q (ReplayFast.packedGroup 6 0x39e0658428803700c408880e71626044c3c381710bbe00ec6a284990246148c22e824b049e0c8c42c801b053a165c7f580e08847147c22e848a82e305c464184038062024c372878106f20fde5ce8c6f1ffe410a19bcd3109bd05c66f18c8306f231ba089cb1301ce044405f817114b600c47308d8b0dc61b9c6a28ccf0eda1b7c089833708ca0fda19bc5df0a3e34ec234833682e3296c05f8111162605c464143f78062024c37386df0dc61db46678d451cc2044c7558b92866f38a463e411380623d2c1a8804f096e3e147628cd301d6084c1e48113066e3a0c3a442db86720b6a089c351009e1fb405382110225067658d846d1609043614e84a681cf0444071803101ce00ec086812307ee323c22e8523010a01342018ba70126202c42c86e30606333c449819d014d100e28f848b0bb20c1417f8cb10586268a1fbc0e306f2404463d43798062024c373876708561b943c086e30eda333c6a28ee9058b1e5424042bf8af6175a086c0e31639039e08880e30062107c16e810d03b22c745318e611b16013c37186e71a8a1b7c3b38f4b08560d443088ec30d8a1f5407382bb057e1eaa086c111017e038c018841f163a2f945318e611b16013c37186e71a8a333c36f87671e9610ac1a881dd0c221b1407382c51d560432162c4910da505c66c58031023a3df2089c0e907921c02088c27b04d6044408981710bbe05241dc417182e2038c61b4171858a04441bc81708773387c73c437984d6177c30f824b064e0c3c18a8f9f07f233ba162c17104d6038c212827717ca092c24d4171822609ac018841f05ba05c416281491a7e39e404884990a6a1b8c3738e230dbe0de421183f686f31b1c0188e9d03c2426c5f342c5822609ac018841f145a052469f8e790122126429a86e70dbe09dc8288ae282e3044c0718a63163a05c411581491d3905c607181711d3a39e40f0853519862f920b8c26b01c605140b884508227044c617421f84ee2eea089c11101c60b14089824b048e0de40ae821e86f326a4089421f84d6046c20281bd0b56177c18883db19dd044e135811302ba0de2089c03b04d62e9c2ef830f062a0fe42018df50226415c1a2821f1f410de608d84052062022c24481c4858b0b140a2815d14662b5c74e8e79045614d40f08cc316f10b1608883b9058a09ac0188379045606645198f4b0dba1b6c3b28ccf085614d47118e2917510de62ef826b206228cc0b89056858b177c1358ad7080a0c44162832720da0ec432e8378877304440718ba7033310141dc41118222066461787a50496187a3d2c1491cf214d4661861e8e5f11b4637426184ee2f320ccc199022200c420f8261185a2e2439781451a7e39e404886e30dca333c3b687811bc612042418c2b0f2b0e64314472f8f2a092c3974795823600ec0418795205909861308b9902ba046c20281c50f2a092c8294795823600ec7d48dce84c309ac3ca8261131a1e944d4c24b20ad263601881451cf20244407c5350dca1e0424187e98b6e166a3d2c03b04d6415c1938fa1003e048c06d426184d6057408d840504c206f40e2824b02de141c240877f199e3b146f190648f2b09ac0718ba702ba09843adc24b08a117ce13b8b7a84c3046c2029031037a0c2c2db816f055e42fa0ccc11103322bc413b8ae30496330c29a81491cf10666088826b15ae2bc413b8ae3064e3692088c031022209846168a4315e2066473c80911d3a1b940f090c084c304442f9826114ae414c0a48e791d3a14d41158cc284c309ac0a4803101221b8c37386e5199e1b7c3c084830b6e098452d45f3822200c420f8a2d04ee2b8c0a48e79012234fc29a86e709321b7c2114199806206640978f6687ab09dc5ea412f8336068c781411184d600c420f83d5185a290c5c48af10e5e076486086e50eca02440a2875b0b6e0444115812e822310ac29a80470be608140e981108eb700c40ec90c10dca02440a28765008e013c2418f2f0f06007c693472f84ee2ee2088c11107fa0c521eac26b0062187c0ec832707aa2b5c5cc8a3321821b943b280910856051429a8ddc87ab0c9c13580e302ba41b420283b10e5e1d6c3228a2d161a37742c88f9b062a0c4405d824307a91d6e0ae832700621d6c29a842b0ed61b8452d803102e208ac7a5475b808e411a397c1d904d600c45318c8f163a377429a8ecf21811b1e13b8a388c3f09dc5ed45ab81c6114613b8be4858b09dc57142619e963b4c3f64133809e3d2c24180a904563362097c04f00ee1b844d4812f026609843be412f809e26a403b812f2079038e2d582c508a2038c39780310eb6055c04b86e70ece1cdc5b98bda8b57038c162808d08f616aa1a7c24b0a45038e0718451011a1cbc162805d069e30b45cc81570c3d0d3e16284770e5e00c41a78093212a1b943c08fff11810d3e22882c500ba11dc39780e3011a00c45c48ba9212e1b1c1258eb7164e056430f42c5869e1cbc01880930dd61b8c3678ccb0eb6055c1628b128ebf018c813475b81c630ba090c03b010e0484045472f81c64332353c30f062a0f3c20684168ccf157c3d246299e823cdc7628cd3042a32dc3ca8ff48c3f00c404b86e319961bac367909d1bee0d322f9c42b085214d424c8e5086d70b241668118859f0b2c16740e381c61144850836b09433a7c22e8c8281c7160422890a1052a) (q (ReplayFast.packedGroup 6 0x48c21281a71d6e093c17f811305fa00c423b847502ae1494826889503421202089c26b011e107c0898169170e361c06f416d8452414c0b6807f08ee069c1148b9d059a092423a842503c61774203815683c700c482684810f0209dc37283c1012105b603f82c908ee069c22a857104522e74124808f083e01bc16e849102da0fdc0a98d3f03c61264127808106562022114c08f048e092c14c8eb70451091e23a824683c7184440a882b042634945ed882f03c63f5c40d4247973a01fc1578249006211dc16b80930dd61b3c83742298eba059440b41578cbe04342fd867d0d7e134c35d4113a07e3fac2cc40f19d420dac03fc24901c6055c03f875b00fe055c135805d016211c423b830f06160f440898ea1007a03c412382290561044e2eb811280ff055c159824b20a609240d3805d016211d40ab82b304960d141b0808100fe00c41df818906be413429285b70612121444a81a1901a1e040d08dc4877f0d14124847502ae0acc125824f04d600c423b82dd07ee14d42cf859b1bca3fac2db83090bba41342928d2d10e2225445d8d6110f622fc1c783bf07e50fde8358e78868b0acc125905702ad0ace0ab826b00ba02c4238824908ee0c2c1e88eb7068a0acc1b0d05304d6169a1a2c47102ae09ac02e80b106160f4423b905705673a8401e80f106c2091c114834482af092425b805d0162055c75080f1049600f4238847705320c2c1e8824704520462123c56b0aad055e23a824901c6055c1598c8e82af069c1fb8081049e091c23a82490062107c23b8b9d02ae062421184030125108e8268d5e82af00c420f849b185a055c211449b8062023c7748d45012616dc24c86e70ece10ac29a85971fd605a406f435f853a0c442cd859d07a20eac1af819101e6036a0c4c29d0bba06221fbceb7048f091c23b824908ea128c16bc4f91abd091e02e8475048e02c2159cf17174d091e0b78b270fe62e920d3c1a71d3e187a0d3c1a700ba09240718df9049e091c7d58df905ee0bf44d9847108ee08744dc82ff13760174831847505660fdc290867b137e16943488cb4856711c423b8df9043a0bdc4dc82ff1376093c02e90631922323c2d2859d1a720b5c4df41a784923a7c0d382b30936415c17e82cd059200c482981191016224c0d081a51ab5126e0d382cd0592126a159c1a7059a0b24124849b05ee21620d3c05d1d3e092419182b3034e09ac82b90530b4f09dc59a81531af2203c73c41a788e211dc0d3821d00ba0c8c23a8249006217645ce886f1abe3ba4451850b0b4e32aa2eccb9909472d64018841f02a6108e04b8403a1161b8a0d3c05d08ea02c404580f1034e09ac18583d587a206420d3c05d064611d41248b9d034e2d646af850b16d1069e5ce805d011603fc058816f08ea0924018847702a6025c374871707aa3ba40d385b71d650f5601880970dc6107c84542b380ba0c8c23a84711d3e092407184770946087415983d50be621bc4518b6f1962054c2d38dc68567108c5d3803102a6025c3728781191e100c1598f1489473a7c02e83230492038c23b84a304d6044c187830b0baf101c2f144a388ea00c42118ba702a6025c37287810946323a211cb5b16523b1c5b5440398d23ffc63b424988d60922162cd7919aa3a62124c44300ba0c8c124847108ea0b14222905b16a2360c63a42c588e2017423a84430646092474f8031083e11dc5ac8b991916054c162809720aa1b8a1fbc9b110c5098613f826087ab09fc1ea43b99e62024a089c27f022509260478249088637e4123824f024e01746c78d7701620bf40b581bc849311ac2218e9f08e20924162d053088a4192124c40508d6110c02e808d1d3e00c4124829d024e37e4115824f048e35dc05881bd05fe05142cd80970a6a1bac39081e717b509262388f7e820f0c9c083421f829228c20edc82d103e1a444194107808e041a09dc13b027e003c0ccc46104d1044e13d821e822309241218344820f10ac2148535093236b2062c15d0331006e00d84b70bae2c4c06280e3011e0b740838b9d16c2076c0a98a5b0806320c22e885910420a740b641079a8a038c16e8b6103b6296c083812706f231bc03184551a1e37e44058859049e033414e832b10f1031658985d7096e006c06241078846320a062c10704d62d8464180c514b6108c5ce81530771031607182dd0189041e20f8b6104f630bc0838b9d02a635e473c8d3f0dc61b94667876d0f020fdc1628482820f2d8416e80e3018a296c13584051f3a187a062c031083e013c0838111085203140658e7b022635922ebc4b7006216dc2ef90a3003612dc2ef8b130b6e175c641803109061e043bf86e5199e02442ec875c8d8f054c5b045d980621b9404881450eca10a45b08f61019630bc2028127037a202c0b784551d8a31ba2ebcb13190600c424187810efe1e0c3b28ccf0dbe10ac7c48a5a8b5714245d24523829a39e225bc0e31939126e08c808a83b700c420f80931a8a1b9c0ed8f52892309ec59741db8c22024c37386df03b61b8a083c031083e041a244c30d05b70cec16d41ad82a606b212ec1730155076e730804f1e960d4478380c282e3056461841079cf234fc04886e70dbe1b8c308804f1d3a39ec06181e1020d044e36e825d002504460278031083e1dac3b286e1218239ec7a581db01821b42083c1071d85) (ReplayFast.packedGroup 6 0x401429e85370f021dfc6a987651e121db42c68f8d1e4e18e42478ede86372e7418d8c8302da2f6c5b080290892014c73b836b0db504e6794813900250dae2108eee86c3150429d8e9686372e745b0831b1a0a320c0328a5b00a6112473b86df0f06401464e435f893240da1a2c3ed0c9a1efc35187790f810c6e18d8c8283d707ac373432b8f021e0c37287650dbe20147c680cb1eb50c6e55f8065173a0c6c52d40b7888a00dc21080531de21dec37287650126384c7c6842b0db61b7c2a081df0eda1e0c3628f271ffe02da18dc4491de22d8217bc0b51c690b5e3f08f1c859b143c2df8486857b1124778420b889231320f1c4471de106be0e58275016a0dbc364873303a1042613a81a881db014c223803708421684829857b0396351404986eb0dc61b9c367876d0ea21b1436f876720de07447c28f27091e03b403a842b05820af432085610212150410541a986de07420b6c06514b502e61a9823a80cb0194750812700ca3a7c22d80b900ca01fc12d8aa88173019474f845b017201fc11440b9817201fc5c740b980ca092c75b80b900ca3a7c2218fff0f021b946bc807f169102e62508064810700fc22d8d3680cb017404181710106019402e816c80cb02e4041806508ee0b1456140b98106017405c816da0c6078a05cc065017211dc46040b980ca11dc5b8847700ca360c5d0408380ca01fc23b8c6080cb020c032847100fe01740b6832308b6310a032c03b00ba418c08d8d8f1b6201943eb8fad1c860bf405c84c1038505b6041805d02da05c622d832282db11ac041807f00ba0c8c23a844308422e3c6268c590a1615ec7538f2c810701740d4906302da00e40b881af010505b602e81a920c601fc23881e302da2aa45e28b4b1886108423a807f18b215ec13b909283c700fc22d8dd48353078c0d4807f058a11c462141a983c606a4162ccfd0536059c6f841a9884201fc5a58b8f0af611d40d48c58845311d462c41e385ae2a3416b82c504d601fc02e81e3059a11c40588aa1007e116c0438f23086208a41eb83d11fb20c6a166c07f05ae078c02e82c9059a0bdc2388aa083c70b5c0f1431b82ca0ec2182c50f09090b5e5ed8277058b0b142388ab103c7108453c84750af6078a162c2d7058a0c1402e80b1007e116c2188f23085e0f5c1ef84a9193a1d740b28ead102e1654324430580ba0b2416682f7807e116c17b42c580fe2aa403f82c500ba02c40b7847500fe2d2c3f98c5885ff15ec7dc8e9885af11ac16b827904fe2a3216bc2d717b50bde08c808485af0b5c23884750ae60bdc17f8a79156210840f142ff8b7615cc0178ee90886024c6f386eb0a6a3bea17bc47508e215cc55b8c6716b2322c017842121250b5e03f8c52858b0abc5548b4b178a0b145c741af824a0b240d741d1839640d20d3c31903d105b60b68a7100662a120b6c02f005a2cc203fc07f1d4611dc0b681d1034e2f7a127c29b0871069e01b816d03a2069c23b824f045632c41cd87370ed21c84159c27903cd05b603f805d02d9093e75b807e83a3093c5ed824908d6320a0b6c443064501fe159825b03a20b5c0b6847700fe2b3216bc4431d3e11c423582b1a15e2f4a0b6c2b102d90ace0e88bda82e300e41598fac82db05b470d817082db11ac0b6417183a205c20b6c16d0563074412d8bda82db01fc55b816d0b7615cc03f841f08ea0ac45378a7713123372158c16d08ea01fc2b9841f03c72b1c0d48a7e82db069c03f8a7b034e01fc540841f08ea05b456441d183a2078c158803900ba3864159c2f701390ac60f181d100ba00e47d68e1883a311dc0e882b108e20acc2358c908567111463e42b1856207440f1803908ee0274135829b16e214fc0e58cf3063230e2158c1d1034e11dc65841d188d6069c0e881e300720174221808708e23dfc2b981d9084a10740428475013a0a6c1828fbf0562107c5cc8c8b03522d62158c53f0b7611144ef8b51063230aa0e8c46b049e092423a8b5903a2322a127c1a71939078e23b807f159a11ac0f18475034e01fc1278ab514e62ae40e8c7370ed21b3c3e187630ae614fc01b841f03960bd413c85790ea23ca473e8cf319e23404270838703a20c6c329424f834e01fc5658249806e3aea114c2751535078e23881e283d71d9c21641e380fe06f638c8ab6834f01fc0d0cf39157d05c603f8a8c82db15ec0d4407f88d60924071807f193902be0b88b6280ff02bc03f816d02ba01920b6c0af00fe017480a815708ee327c02e901517b6072c8148c2e815f01fc0938ea10c3e02ba0abc277022709ec5dc40af990601fc0938ea108ee11d40d3805d20c610940b68113080a055c5b8829d080a11d41248031034210ac29a80af038606f42cd8507028a16dc76b40af849200c41de829d080a02bc18841a18ece1e0c8308b6703d62d7a089c16d08ee2dc403f847502da049c7508113166905b603f81271d4211dc23a81a700ba418c21281a1080a0a740ab8c9f00fe418412481271d4211d4018841f0af605b40f181c5028a025c37586cf0451055e2ee815683430684123c477193d08a674c82af1f5a0c2a0f1c41f0a0e11fc3bf8ea7192906862bd807f024e3a8423a8031083e044c0b6d09317b1044e2bd8031083e072c814845281e305ac0e2407f80fe092425b407f81e208a4829824900fe0b345ce822902da))) (q (ReplayFast.packedGroup 6 0x5660ac814f14e905660ac8b6087130e2447588f70716239a1c4c5051b3a202c1c98389132d26b628284f3121224a41c58c3493530cbc2fc80bc9347248c494868b125926366d7894592aa24941c58904844308844a248e591ca262600d8afa928b089c10d493d8f4a2922472c0251cc113f605c860309f9236e6418abf18de0dac62948d98b76327a27ecd210c4d13ce27988d9127a13f44a748d989ee13d44a244f391b6236427988e48593019c16480b08eb30e543ac80948f2303bc1a9879083e307c481f421b81ae402210bc21b042d261e3ce86030c7625e613c8650879718fc3fe82b707950d7e221835e8e2305fc38849778086026a4bac6e70dbe1b8c6678f7a92e7049c22d808a9293018c0938de09183049c03184551e85228e0bd8f02912b3344741487b8062397474145a38b463e1243bc01b153d1c3e7708f448e1b05ec75e44b98ec61d9c667876d0f063b1479b84f50901085e10b8020876315d47d3418b895e3de20c2cdf90762062c0c287d6876337e409381c319b60ff404284b90fad01ce0148072869b2f6c609823314b50a2629f8c52827f1c24398834c816f34240208eb1013a026c1358145016e04fc38683b10e1e0274135846705121194636470f84b611945e443b188d602dc3868d0900823ac404e826b0136051409f825b0842119c2ba836f0e1e0ec45ec487188ba1472387c28903962c440b980590e6a11a464c428986de0a240e5870f1e511cd62bd8eae8e1b01047588c9c827f04fc5cf4269858605fc702413f84b62ddc233857503960dbc5cd826909ca1cd4386813f02fe11ac56a40b7816e30ba0bac1751079198e01b866290df0f4c234867c909726144bc85a9130d1c8e31f866c892300a424842b385661c8c39f481f82921f8c3718f6a8f6f1b943db481b9cb633247b1464180a61902407c4991d0919660758ce28233022c04380610231195610882df1a15029665980a518c517ae32a85eb0cb1203654c8a829017202c4e2897509fa2722405c80b12e613cc4bb480b89ea13dc4e3480980c6113c01f8e09010e12fc29781f28fe73ffc77b8e828fb710840298449205d1f56014823319cd1f0601f844f00c602223dfc23317b51c1e0ba8706881f1484207477984f61de2133c38704cd1ede01690988017065c00547ab88423a9a3d2d08920e9184e1368fc88a7b0d8c29e43218c260c82086c5dd02191d0e1a98f8e8e3709b43a144919c561c6c2484629999e1db4314432388aa0c8a388c04f1df23d9a056c2b502fe004438886f1001a02b2383c6470a16051c0828706881f103c729478788423d1a3bcc27f04e22fba1bcc44506f11d6e01884451dd11246248823304da110c76681e68ea7120c7798e7a82b7056c705474980561b7c3b38e111e950476012811c878308cc1e0464188923c12024c0490c811c6601f8e448e03005c70146d585161e8a369c57319e91b16141828b17b91aee24a8f8083d700c40f580968d4700c470a842c8c83115c748416182c23e4231cc1531a3e35e2061c027018517ce0128f3c8bc70b446ec45d985160ad472045d78e8a0bca07ec5bd01f9169e15a80aa8b1b3b8424142a7854e197c7aa45718b8612122b5c025012d158e0b98ec48aaf09b483e453d8d6618ca190c34b019a0c8229dc96312be1a2c4a44537808e0c9c104452d84fe0afa27ccb9d0d8e2afa270c55100960812260c15b1ce512de0a88287012d128e426884b05ce211a250c02f1dd104d67869018800f1b9479e8007026904f6384813c892308cc248449d9eca170c3c08ee90e62126e0028ce480ff01fc00d4491809e3ff47a5447f82be3e42229c271057d10e624e88c48863019402844238456359a201cd8d05e10fde22287b687e700e480b43df998e3f3a1e0c5c91f650efe43b8881070e226a1cdce711e510db6257903686d7111400d41a7839600cc0d3431b858615ec13d87c8859b09ec15f42c18896006a148c6e50eca1b8470942678c1e3fe2127c88510f60df444a41d1854e0282089c50b18b1016e5ce800b82da0c6c02d80411d62002c67e8e2504d614d46418c9d0ae6074202dc31b1906112455f811300b630bc14e824f0f021b940a48804849f0b342418ca10b6e3f4202dc44905ba016a089c449004a327480285bb212a093c3c18dc904d60a445ed86df028a044c617424f851e42520e8c5bb00f5002e0058c52835315447124113804a0c9c023805319c201d411580ff01db1f6c7d0405b84f614b437586cf035215ec029802504f614b437586e30dce1b3c3b686df1f0a01d42b181030f560b041b6826680170c6c005805b016f0104127405b80160c6c641805b157e02dc5ed405b852a2afc22380530ef61d94193802b085610a408385350932051402d8db90df5002e18d800b190601047588447017e1084076857b005630c480287810eca0e6c3ba40ed817e0dac64e400b8636002c07681d1016e044c1de41d1953a111c05f8421151209d42bd802b03a103b655980ed179d002e0058abf077a0d8613d8c2e80170764223831b017e10840328c2d156e002c8388d3f0df639e437186110eda3e1479385610da907461b781d10e661b3c3b387531f1a0d84215439b9f1a0e6c215436b84fa0daa1dec02b088e024c372877a87631394710904e873714f429b8e9686d700ac2238421212e) (q (ReplayFast.packedGroup 6 0x243447384f705ca1ef4481430387160b7c47542f9921e246c1c588fa85970b2c17c890f0716246a17ec6070c1a259217cc2cb05f224a41c5896485f3189c0fd87dd11d623e43fe8fda8597242c48689091b7e19ba111c1b71fd107ee16f81fa84370d4c7af409b802a026c20c81b7023e086a06ac6950d0a259a04dcd7d0446035c06a809a8487253447184f712d1089e4b288e311ee250c3c8893a844735f406a821b92ee3efa095c1bb025507c6413881309ee20ca0f7c94b1246253c0e9c6270ff63f6a0a5c14b023e05147df897702b106465f6814f167106361e7835682cf09ec84e415783660f52090c3cf04460d5a088c35b01a626a2033c1b30319005600a84d502420c24180830706b6019c1968601022235a481f85531fda3f5c0b38157044e005422182dd0fa6131408f812303221784354845f08e206342798505123e006c56341919daa131408f841707a610fc4c6838903a60644491838b1205074e4b2890b123607840fd41918a0a13cc1f389ac82c71a044a7412186b6019c196812107fe17d40888d69207e154c7f68fd7002a135409186b902c619f4237886f08bd058e088835b00ce00540918d69207e154c233846d08bd048608880671fda3f5c0b38227002a3b5426a84c5023e105c1e9853b09e61414656406d8ade1a4c340896280cf044408f806707a20634034c4750321019e03480670222034c06b835b079e3c6a033cd6905ba089c0b381d900ce1f4c00a844302ae044408f806900da131426a821b03de074c0b189b1087e13cc282827b158d01b617e830303f202c42a9840d0242247a034c1110246047c06b816702ae089c00a84430fa635a400e81f1060607e41218553081a247c0368069031a048643b801b024107c6033862503b2059c11382dd1ad207c41658da683e3044408f835b1d8207c418082230d4d07c66b4822702ce0764033862505ba07c20b1c8e71202058c47d406780ce044208bc7b30ac9019e0b38227002a135c26a84c500ce26c43e98929022e0f441b7843e822f0d5c033c2270fa6059c00a84d7125235a449c84c5128213544a5811f017e0cfc0e98417043619fc033818d11c203bc7fa84f50f2e200c7ed89670d4a25943068e928223059c0ab8227002a0b743e98d6906b63efc1978d2b03b217e430085f50c32188421a830f09aa04b41fe81b30822131408b8111041a0be419483e512ca23844a0890912a6252c49485890c763fd41c58ff10cad0f9639688eb11ee239c477838b0d2a30ea194c933127223b449d869509f90c3e1ad832f0c3200540b38fbf044e1f4c6b4812701020194221818d0a3a0be443b801b024210320b3c1b701ab03540b342f983b20b74165c2f903e10b260e98204844f05140a582271c16047c7df42278296047c0ac41579c16341c7df40af9b5230b200ac35b015e0cbc08f801506020d6c057832d1ad6382c0ec830905ba055a0fdc2110e59055e6b481571b7607c640a8823103220bc0b1c21101720d4c3038d2282af1acc3a3412191ae29b2057cc2f002a187431080af06521f4c06a8d6901ae10cc18380990242047c6dd412189b2048440b8157155102be18387d31ad20d6c7df81631ae2382c0ac80af09b2048448f40af9ae202ba0acc159185d04864a28427017b2404490838b127502be4568c2680d73c4c5544015802a3efc08f814b03e2188430c8d690fa6187400a8fbf01ae035405e80af07fe01ac219848b1042082c23887a4815f10cc683841707a6202c29d80af18c502f600a8fbf01aa341c00a81f10c4235a47df80d70866314c00a81f10c423efc0dd8d6901aa02be6dd88ac80d71f5c090401583e218843e98d6906b60ca46b881631c1600540dd893c802b07c419485f9017a0d6c6b487d303e2187430c86210652269c0d983fd06ae0b2408884110916058c7058d710bea005466b822700d60be41658599015e14ec65040af98a607ec498808d015d07ee00d83e480d7122c705830f03f601ac46d4227891619dc165830f03f624ba00ac35b0fa607c431083290c32058c6b489a703660ff41ab81110822122c2fb80ff002a018411182271b4e0a6449788e4934f058c7058d71127b04b427c80650f4b06343d24163836e04b41258cd71b4e0a5c0b141f186b60cbc08f81f0925f382c4d8811100d60b2418781fd1ae2236a472c5b511ca0d5c121806b061e082c0fe843291cb382c1f289a702220d5c18782c903fa35c400d88e514910f965658acd07ca24ba498ca2908962ada3d2c8ad0a3b309c5c788d715f507c60f8851c8d071e941c58929121e1a0c47547a591ce23ec4848683842213f22b7c96112ca1a244b4453b8a7615bc34c8683129d15be4b2869d129914761ad8d6b065a382c28e414b985e052c5ce451d86b618cc20b83d30fa635ac4058ca1197a249c49486891259103653f88ff171107c61ad832d07fe04441ad832f02460d6c19780d31ad615bc19680d7081a01ac6b481f103fa35c428e882104171e9449e820b188507c60e9830f040a088c0f848d786de05cc46b491f984e2aa447fc36f04f623f22b7c35b065a35ac7058dba89b324c448f838b11fd10fe28284f31869089e113856f087e13624d8c3d306ad0f9e34a8c9a84730d4c1f38238844b0f3c112835690170ff46dd4393823e0cba036c35b025a034c22f846b00d9) (ReplayFast.packedGroup 6 0x20603e801507460e741d3837b01022194430886705af217c34a82d71fbe3c7217cc2f917610206033809b010209fc194cc551ae2114218bc7e50fbe1ea43c585450be2127a040c07d00ce026c00a83a5074e227c45682cb010206cc0a5c27f021f026c00a8b9f02a62d8c193845081030e740408589011e0e941ce810f0292052c1938b9f0d2a0be42028409184502064438131107901f600a835b00fa020409681f788121d1a087cff716c5021e42a8817026220da040c015074e019c03e84c701360e8c1ce80bf01ae0c9c219808110b22174430886710aa216c246860b0c76109c0878bc118aa1e2429c86d88103005419380d7011e026c1228451051e07da03ec06706b618640918331002a0e8c043874707f60932033c4d700cd01a61e385a50ffd019e00a8081080a01f41d183a50132131426a80671ade117422a806511b5019e0fb8015080a0d6c096832707460e941fc809b073a0e9c1bd809900ce0ca418b82791581019e034806683ef0054202835b025a0c9c1d183a50132026c5bb8bdd1512052478f4081802a0e9c1ce84d5074a02041ab83d107f607da040c015074e0e94609809b07460e741bd835b067e0cb403e841b013219fc04082f910c20b26433886505ae182c6de408180fa00541d1835b064e0b24040812c865b00541d383a509aa304c262809b07460e741bd81b3013e0ca464e828b157d0ca642e886710aa219442d885f106e18ec34a8cc11fe23fd203ec35b01ae01f40964317851e1142181c27f18290be63628ac1050a2a2216bc86710aa21943018ff8844308841ab42cb9166230c21388a8848b09c44064243848a0b22111c0390141021e01e8da7010d06de0db814a83ef052c0db8ca083e32b140a68b66836f058c0c88131104e1a544184191911e1a54442416390761a54421414b905e223409888408223209c34a882e81ab2a4c1368a88813700541d383a30b3d005600a835b01360cfc20980d5023e3efc0fb8111042d03561ad801501360cfc20980d5023e34aa06ac35b002a026c19f841301aa1f4c0b181b7111e1f4c446814b0fa621241ad801501360cfc20981bb0fa622143e9801506b6026c19f84150826065c0d988390c1a19fc10d87dd0fbe1f9c3d7879d0f42144c28884f703e2047c0c841f186b6005404d833f082a19fc10687d311221aa444585c905ca170c327886b0bde08942b28888836f058c1ad801501360cfc209814b082a19fc0d981b70c1a06343fa87e1026207c400a835b01360cfc20981b3108107c610d8131106906de1ad801501360cfc20981b3108604c40a541639ad222cc0a5835b002a026c19f841303661f4c6b4816312fa04c44f3416382960d6c00a809b067e105420981b30fa635a40db816283df3fcc3fa41b78cfe180c31687df0f3a220c0c6c38d1ff1058e4b581311321052e1ad801501360cfc20981b71ad2208c1ad801501360cfc20981b703760634325814b082a19fc0d981970fa60bf40b186a9104e07bc41786270fce1e84289882d102611f427a8821098a20920f7c64b05fa19fc0cb882f0c4e367c2884163904e20bc32582fd02c506360a5801501361f4c1ad833f082606cc20a81b7037635a441886a5104e074c17c414b86b6005404d833f0826035630c8392817b1f841cf409b802a02f4695818d01aa026c111814b1ad2074e4118607105d063635782ca8257017405840d5802a02f409580d50136088c0a5835707a226c43e9882702c707c416b881c825706ec358841881ab052c04d8223105d02f604d822302960d5c1e889b10fa635a41ad80bd1d8204ac0c680d5124a23744ab893512a6251c27b82fd03a503560c6812b0136088c0a5835707a226c43e98d69060607bc4d1824301aa058c4a541ef9ad2052c04d8223031a07bc181c6050c2224e20f7cd690fa626c41ab83d10296026c111812b031a07bc17cc81d03e220bc16bc1d3106507be499861103e207ba121c969048625340e98964831b04ac1ad80bd1d82026c111814b06ae0f444d88d691fae135c2638d710a0a13cc4568c58825702f404d822302960d5c0c689b1002a1f4c0dd812b083219fc35a881906b635a41dd8ec105ae0be44ab893512a2254c6b682fd1b7d0be6416835b07763b0416b88331ada20043f08f3e85af24ac4b4891b12aa25844b2863f0b520b5c33640bd8136088c0a5818d136200543e980bd05f20c0c47f8a9286071f4c0c6814b0136088c00a89b1017a0be4137830283a71a2c0e943038296026c111881685af0b5c40042f99ad22fb418182f91216240448688fd11f6242431d868107961fbc66042f985f22fb2187cbed04e630da183c83110661a04417430397da14d41ad8619065e205c1398c370b321acc165c11f083102f604d8223029606344d880150fa602f45f682cb0c323f5c18181f90a7a0be447d88e705ca241a181c925122e097c48242cb97da35a41ad8829207e07e416582f984e22a7a165c90b1202243447e88fb1212239c306868107961f7431640bd8136088c0a587d306b62514310832f023e0d6c81f81f90296026c111835707a226c400a83e1062e106405e86b5098e14142798ac718320a1c1b78758817b005420c81d91ad21f4c0a5809b044602f41ab83d1077606344d882fd0cfe0be4165830312ca23dc0fd890a860719fc341830311a6))))) (q (q (q (ReplayFast.packedGroup 6 0x541d183a50102205a05ec3cf0602106a040c01507460e9c433808100fa00541d18864810300541d1839d10aa02f400a83a3108a04c404040d586a618aa040c01507460dec06a808110d1035600a83a301a620da05ec4cd00fa00541d1898b138203544e18681017903562668015073a0e8c4d780d3026225c205ec4cd002a0e741d189af00fa2704301818d017a1fd2069c50302ad02e631f83c70ffa097c336891b0b4a08944ae40a18c76161c32882fd0c0624e2043c8fd124e24ac49689211252161c31b82fd1b7a1942034c6b70cfe01f400a83a5073a0e9c1bd81ff01aa021c0348927125624a4475858704861d0a034c08701aa1adc33f84cd00fa00541d283a706f601a44af893712c2043c4794069810e03540ff801507f6101c0dd83a507c203fc03482250442145c05082e916722dfc3898c108143097c4744069810e0354355867f099a01f400a83a5074e0dec05088f511e223b447c88f70c0e01a2050c0870d5619fc266807d002a0e941d3837b01420bf449c82f912750286050862d0fba1f7c3fe879d1ff225744b485a5078e1c8a050c95b12ca01a44b3408783fe0054203867f07460e941bd814b04a2021c30680b91ff21fd43f787f70fc21ff439d813101421aac35b867f00fa034c4c182d7143d034e33f862c81430ba42c380d301ae0c9c05040d383fe005420381bb0a0e019c1bd83e106b603fc68a81d90526023c0d640b984a2021c306814b03fe1aac35b801507f6101c33f81bb0a0e01f403383a5073a0dec1f0835b01fe02e41128357041a088468a812d03b201bc0698239035a27c473785871829034e17482df13a102e630680b913f227d43168587048502e6306863719821fd43fb87e10f9e18b44f689f10b4a0ba42c385cc810f09440a581ff0d561adc00a867f00fa0e741d3808713e627dc4fd82e906a6086c3ee87e50f5e1cac3e780b913a608944f782130b4a15a412085cf089213544f140b985d216a410885cd04f202e2043c251029607fc35586b7002a19fc03e83a7047a1ff41818a2304361f94395808704be2772043c07d002a0e9c3558a230d6e28840ff82e900ce0d6c1128a1b042602e40ec8d1501ae034c0434303802a0e9c1e3863f02623f6c33684eb02ae212c4c282250b4a260211ec251029607fc35b801507f619fc0dd807d00ce0e9c1ad87250fba086c50e82e90606345409681d900de0d5c106823c860701f400a83a703fe0d6c06b80d3010e097c4ed425182961aac00a867f099a01f41ce83a7060627a45068a0904a21f741cf42518ffa04c47ed825112fd0c0e0a586ab0d6e19fc266807d002a0e741bd830313ce27944f586030e8618dc7f04303829607fc35586b70cfe133403e801506f60be45038a0b0b0e17ac3f787fd02623f6c128897c85f3005433f837b03df0d4c30181ef1ff1052e06a86ab0d6e19fc266807d002a0e741d3837b029626744d0899b1322267c1e386030ffe16942d48999044a263a06ac1ff002a101c03383a3074a07e47ec80d70143028406a414b83fe005403e839d074e0dec0a542d79fb60946275815682971adc33f851704a204c40ab896d12de181c0a54251932e26544c985870c1a189c121cfdf0bd507fe00a867f0376133403e806707460e941ce83a706f6090c7ec81ff09f22424480890b11fa239c087c607021e18b20d6cb39152606b45bf41ff86b6090c00a83a300ce34540ff83a50131090e00a832701a6035c203835b0486048c10b82508487005419384070746048c1a6884481ab035406cc27104ee2ec203ec01500ce01f406c832701ae135c1d386210a7a0e8c2ce81f7885e1072090c161203e1072043c3cf02423c6a03ec06709ae00541ad8d1500fa021c096411985d2304a04dc6490a95021e0ff8fd902320fec3a3407d83ee0052033c06709a2019c06c8f51002a0e8c1ad807d080a0fe40968357007a090a03ec09b010e01f40bac2710605021e00a83a50746019c7a88e6d1526021c03ec0150746219443083a710ce019c1ce837b00f9021e04d8273158101f626682d680d71a5442f406780ce021c06b8433002a01f41d183a500d60264552811f14fa0ca404c8433154a05d4233815682eb0be444f851502ea2af2194cab30246289c22588a080d7019c04380d708660054193807d01360e8c1d2809900d50c5e2258f02810f01f400a83a3074a0d6c043812d04462afa17cc83d033620a2165c3f91841064e139880c810f005420282cb00fa021c1648a510325021e00a81b307460e941ce8086859701f404d801507460e941ce82f90366021c2028ac114a20b2a17cc07d013600541d183a506b604b41118ac08597420460a42c984e62a5a0c9c27304f22ec20a5c627021f3f7c7fc40818c1a18ec1a986811fc501f604081bb00fa019c00a83a3074a0e741d3837b06b6064c087814b1051043e1ad801506f60e9c1ce83a300ce01f404081930136043c45388b1119a109c2c48328821f18141ad801506f60e9c1ce83a300ce01f40408193011e026c087828b051e16242c282cb116623241648317061218ac1a9884e85930be46b88bf4821f019c04081bb06b600541bd83a7073a0e8c03e819301360e94194810f1159064e0dd886510b22184433885b0c0a109c16486810d2621a443184c31a962174184848d108a127c1a9878b0325) (q (ReplayFast.packedGroup 6 0x49c04b81bf08ba122c04581c3061233ec11582d71ba2363c0428f43004600f4156809b0baa0b3c20a83a50756029425e806a814b16dc2c082ad10a6216c5ed8581083a0ab405288d10566033459e40a585122f6a035c581083a218403580a48137147c22e848b024e022c04b82d701361174093851f012e06fc0458cfb1ba2363c7a1816a8137049c04581c3061208fa04bc51f08ba049c045846b012e089c1678d1908ce03dc04d8253067e065204dc09701f21174093808b0a3e089c24584dd059e346407b84670d66071423285d5043a176c35684db0c2e353c00c846b007a09341658649013614cc2ff84ab015a057c0ba40ad828a0cbc05682088137117428f81270916022c04b822709ba0b3c68c80f7049a0b2c04d80f90d6607140a285db0d5a136c24c846508d614d40fc81f51f5e0ecc10b89a5153e07ac181421784fa0c3a04dc45d024e147c045848b059e346426e86ad1a9e089c26d8701007e406c38c84a9042e374412982cb013503de1a182ff01ed03e628f845d0916049c0458097059e176c64e409781f2025c2fc8f80812f05bc28f845d0916049c23582f90bb6346417984bd0d6607140a282c905fa11941808779063a31bc01880970dc6333c7628b12863b0514181cc3f17ea38e457b4301807e10ba17fc03d04a50bf6164851f08ba122c17c85db1a320bcc3598467193a0bf46848abe85fb049c28f81c5028a11ac0b58faf08ca02b613582fd18da2c0c5ff84e501590bf62108c2f116a3252164c467024e147c17c845d09160bcc35981c51a32176c235815f02ba05d60ba8abf162632543d18b6082eb05d41648aca85e7117428f80f9024e0bca17cc0f90a3e1174093808b1a620bce35d84de85af147c19f83411b220b3c7c085f9092a0cda167c4db1a9a1372165c3cd07ae36aa0c8c21903210a4e01885ec84470c9c8618222851b283c508869713fd09467988e6884871424120c5ed1ab23d1211fc4090bc908f615a8cf8847717b46688cec8473174c2ce422786ca0d9c26e40d1851a0c6401990ab0dfe0342112c57504f2162a111c2a30a6d08862e4858c83ef09b40fb421b87d60a0417941338ece1e0c3b586e10ec6333c0994211806602d403e41858a320612106c57304fe0b0c3e48005000233ac75c41d3850a08cc0e941ff809e00ac2259000827b3d8c0bf84e5016a04f437841fb88ae03920fbc2b705fd07c67b288c5203107be201861283a716f477241b780c6115466b41b384e2126c7ca41ad86c618ca0c8c3db047d06363078391063905f630a83af0b2a19942aa40fb8c320d7419840f581f603d20b4cd2d0b39037606e80e1064e05a20b1c57b0ef9055e2b9877c829709f40e5853f0aea1cdc3318cf30ed20e1c1d8414784ee0afa09bc2c3005e09dc3e4412d88ba05f2090c14902e6204a067ce8706be033a03ec279039637f403e86c90de21ccc05381371e51047672c8cc71c51044615c8fc4821f1cfc6aa8e7481df1cc470040d7849625ca06ac15f1be1034e15787d0817b009477440b990fe0df444740a1856a0f7c71540998aea14fc2228dcc810f112c015804f0b0a120c76d87531f6a1dfc1088351199e19540538725079203a43a54081809e024c08e89751ca901f639881cb02723afa034c04f1eb9019e2ef859c802b019c00a83a3074a0d6c0348a510132035c68a4069802a06cc034807d00ce047c04384bf1fb210241d2839d074e0dec04081b703e101ae433806b10c9020604081111061021e033835b023e34540ec8fd9002a10240d9806900fa0e8c1d2839d074e0dec0438831105e207440a88251026205c301835301de0f1431581fb0fba20643a58225042620aa043c087111a06440f84087826220d4420884302c607ba040c823102a20c40e9882f103a3fe47ef821a80db09cc13f8a8e80d301a4033806d1fb2035c26a81f9099a07da034c015074e0e8c0dd835b00ce01a403681f90b3a0c24699841a80db01b40dd801507460e941ad8081025a088c0dd84f88103005419380810c3e01b40dd8067002a0e8c1d2835b010e04b41118a7f028e29e2043c32702423472036c06d002a0e9403e882e80db01f400a83a506b606ec03480d5017a0204266839d074e0dec0a5806d11ee23ac47986931b7a0282036c015074e0e9403e81bb099a052c1ad806901aa02f4040839d010e24ac4b080d300da25a431680b90fb9034e0dd83cf0836130c0698d1309d6089a043c353002a0e9c1d2807d037613340a5835b00d20f3c20d82dd017a08941d1839d06f6021c4d884c301a6344c167820d09d619dc31a810f0d2624dc49f870311bd043e1a982dd06f618b43f287df0e561e744bc823a810f0d4c0a5806d0c5a021c3f287df0e561e7405089590426261c11d40d5810200541d2810f11d2035426a891081ab00541d383a512360e74487863b00fa246430181bb00d20dec1ad80d50fbe1e740ab82dd08360f4c48e82730d0219420abc1bb099a00541d2891300fa24641d3891b0c0603543ef879d0f161f9439587dd0ada0d4c1ce890f0c7601a4033862106f60d6c0ab8d25047601bc0ec812d098602fc48a848d0db212942938425088e156c18f858111aa194406986811239055e1d383a5123608344d8891d0d020b2c1ab410f810200541d2839d021d052e17e86031275043e12f881c8103) (ReplayFast.packedGroup 6 0xa6c11582fa82ef11147a7413f8ac605cc09f405b80b62e74589847b0862314c67e8e73193a019460985c917b61084155847706f60e841d783a9075a327c2f3888b119221f42ab81f7112e18ec30784e70ac20fc4329405b97b62e7464e8a5b0892014c02d8b1302ee1fcc8028c9508e6327a02dca5b193a2f6c01481eb182611ec02d824682f31094864841d08be22820bbc44900b21fcc014877f0f06333c3b686df19a605dc0bc90191e4e3d2c10a82350eaa1ee43cc84b30be2124c3c385648207041445140cf8afe1dd2053cca300b62c52034c47b00a22c541fb8ae8802f005c76e4041814e06840538abf05ba16045ce829f008216842e982391c4614d423b806917b6314c52d8b130052407c2398449019e0c340a28c95185e142c7cc9007114605ec2438235045a1bd4081871703560fb41f187f10b9901a652d8b1303c23b64034819f1e29010614f8b9d08f601040d28bdb18a6327c52d8b1300a6033c1b18c2e83c32c4c3bf8ccf0ac5033e0b080cf16c1069602d8cfd18ad010614f8b9d08f61094222804116262f6c64f8a5b08be01643f98037054e412c78a85b720c20b3c28386db0ec63d2c7ad8f8d0856078407f81a5093214d44d984df0d5e16621a9c36314bd0a9e0158053088a1e043bf87830eca1db436f8f8d08563c9c7ad8e770a820fd2020c445084211ec02d8bdf14be3ac401b8053039601045b28e771dea1b72140cbdf17620acc56f41e787d236d2053c3c907962afc5ce81e707e6314c7078c13185e2d8423b847302aa2c4c64a850b014d079e5ce81e7054e2f6c52d834d182632842248053005201dc2878ef31ed9079e6298bdb14b60d346098c2f00520d4c14081cb0dba1c740f381e50a6a0c647128b6087970f241e58abf17b6314c64f8c1308b6383c6f385c316c214d401986130e361b3c11586f71b361fac58943cb97b6296c64f8c1303df170c0f743c9973a0f242228477162601643f9847319290f265ed8c9f088a0f247b28c1287931e04398861318250f1652f85c314750f0e2e18c9e87772f7c2e18bb08763116c01f84af024635bc045870103f203821d5c45b02461c046c043a788b603921d2c5c91dd104fe09f86f087471d94184439f84ea37a21cec44500fd0e6602c8210872b352472543658632116c6ff836510f10a46222900d08e6052c1484389888a3ad477b90048437142410d8d890909050e1b784e502fe399437887090e620e240a143938a6a1cfa1c6c5bb05863b6a152c2a509c10e2e2228037078640cc21582e513c10e26007826285671fac77b82b282830dbc0e587810efe1c743ab814103ca0b8c1ca43878c261ce415943858f020d9e398861286cb12b41994291897230d20eec76f05221dca061c0290f021dfc3c187650dbe10ac214807703ba030a1b1c27506b9069e13a81a6861b014c224877f0f060d8c36f84730b66190c03b822b061a1a9433c436380a6333c3b680a90cce4062187c44920663c9482581351f6614a4308878304261b7c3938351061d0d7e2bc8fe4858f40cc65c8f24845f072c13c8575058e3f3a0f8c22f03e10cbe6828bda81d7112482590331e4a04d43bf87830c2214a43b686df0a863c9c18787a701d60cba1aec2c319d637a20f7c2b7046609b40f743598c460d64198435b805610b21abcef70e190be6445882d070a21f216cc2f905b10d4e22487d4869738dc2b1434782922dfa0c6c39103190d060178e7e8227044c5c7433f9e2a3bac21e40fb9fae057407d418d8c1e06343fc865086770ae40188e66866f30b42228c2a865f15b465f432d80623a92194c2b705862b9a18fc19720d50c76223877a861f00ac7bb42ef84de0bba14ec29d1fa5058e21081628317116c0c54309806210aa064c61501910c0e22c830085ff00946eb42fd805e0ee20cac19505860adc57242f9867633fa0c6c34703190bce5f8827115410bae13b83b885af09c401882b51ccd04ee1b7813a859f333c3b683988597016443d42c9804a3592159c5c320950a86222803108523514792876305c225ea13ec1cb04661f6a122c5c3196908fe6688d8a842f0b0c05541eb8b921efc7d940a780b205ec0538e8b1b3103b6023832705460574076404380862afc0f585510a6a085c2218e7918a5085e023814d16c1082652f8477145507ae0f58209008e00f40218551157e320c52d8c5316c2119463781e30a3e2e72104c59103d6122c64141eb808e00f402185510a6a296c6298abf16c2112c291419597f60ad457f419393122bb20c8c863108a0b944284175912a35e207cc365032103de1f085b705d6128a066c2a1203d032635781ac815b3d5c04a40a586961824064409b8aa2166a04bc29b1f5d01ae1f5826f20f5001614582b50bb215d4002800104ca331c73a40238046049c28f845d0116025c67d848b05ae3744042803d1e86070c184809b00d60914565409b824e1174045851f012e33ec24581c30612119416b8dd1010a00f412983430e3206fc2ed8467059e105425d83a9075617e42fe85590b3d01ae093845d0116147c04b8cfb0916070c184846505ae3744042803d00461c647a181bf028a16dc115846b083a317c1568861136e3c4c035823d183901ae5e68e391769008e093851f08ba022c04b8cfb09160b5c6e88719010a00f47a181c3061216040c985810a3e))) (q (ReplayFast.packedGroup 6 0x23c21b8445008204040bc8c5281830304009407d80d21114629807d01de38cc64e40ef811e10dc03480410892296c6f8815f008a110c17a8bdb185e304c5b08d3701422c4a03ec06908920bd40778b6100fa2f6a077c437011e03bc02041018892296a03dcd3715f501de69b8ad280d3023c21b804100d201dc0bc807b17b503be2c080ca80fb045c210839880f70d4c0348df102be30bc03b806903b237c40af82f506c901de034804500ee01ec16e8fa519fa096c135807d17b601a409980530066108405a81cb01de08443ed86cd0dba1e0411a822d0d9e01d48028101045d04ce0198421148202d40e5836f1e520e6c0f58059041101f6034807b1be2051467e826b04b601147d2807705ea10845a18b3306de072c2318f2909ca07ac5af847316c901ee03b8069084201f40a78c13004e014c2ba84211e22172409982730f021dfc3c1813500f6139427484e71aa61db436f852920f23c9c03a860b0cb1053e51d81330442139451580cd88ea296203ec2f5167228bc0f38f1116661e04066873116860884177807c80ef01a402282f5084201dc7d28eb119fa096c61b8a5d16c609ac5ee8053004e02d41b781cb070e050636684611f4d01de1a98c9d00d201140b68077028201140b6832f004e014c05a8421039609f40cc414194762904515814f04de341451b80330632050423b83c5090501de022816d016a296c0d780771a0a2ec203bc02700b2108471586f10de6004c36f81c700ee08ac1528bda835f009c02c80b50842072c24881998d9a2fb4367836f070e09d40cc40a18066108402c80a108c20e1a034c06918a505e667e845b12e607d439e40cd82be03320b6c15f03a1058e0198efe8267172474a8482819703548074069811e10dc03480408187091c589407d95a211dc5b2406980d2096c0618581067d01a6061807d00d211ec2c084370196045e0b68b1280fb030c17a8b61006a02d45ed8059084201f2034c58108f60144099811700d22b7a099c58108f601442d082490501045e1108bb10522305a065c06f02f1030e061825b01860bd423d80cb022e014460a80b5039e2c5208bcd050185032e6828b628187032c0f2802b00a60bd4210811716c62f7405a80c31e2a04cc58a8475192e072c27285090da21f6c65281630456178c65141338842014c17a8b6317ba030c78a802b035e04cc1b641af8842014c17a8b6301863c54015826b053630dc0e583191c3a004c1638cf2822f032c0f28353022e2f6c0298353005611fc21081c9162611dc23a8c99035e30d20e4c0b508fe108427281c908ee07340e586d102c507361c38c3283930e1c5774117816a0a7c16e802b026610ac29a81170fd20c3a08bc29f005604cc2158f8d00a6108406183171e29032e0f2805306a6065c23d8421016a07240288c15162a2f7406580c3022d07260f282cf06a6072456f847f039a139423b83bb01d507365db814f016a10846ef847717bd072605a8053032e1084061837b022e304423a8ae8822f3c54825802b00a633a41198f650b961b6c3ed85110eda07340e4879f022e10f21bdc42100a600ac272837b08fe2fb41c3c14f016a072c1b786c91b450dee05a802b04f90b3e1a980cb01460b3c140847317b10b3e06580b500a61084061904b1e2a0dec3b181ff059e30442398c1686f700ac029842106db3e3421583179dfe0b1a065c0b500560d9c25c817f1f1a032c18b435385ea2d82163c6f10ede1e043ca904a83cb07941638f3919390b1e17a82c7016a28dc52e8e6b08fe0514520836d14b211d4515805908e60d4a1b6c42106ce1324104436780b20e52163cb631e7228ba0f2cc13058e11d423d82c700a211fc17a8367007239cc02e8faf028a3864135822b16c22f6c01a8c95185e13940e5836f0632368438581e486cf28dc1c3847714bd0b1e5898a5b00720b1c05a81cf806a0acc02c84211c561bc4379876500261dc47a6842b0396073c21c8f40858f0bd4599809d04d60b1a19fc47b00a2304c17dc22116250bd621b808f1a120102163ce2b0142072c01b86f10de615f42bf838b0eca1dc42a084291fca3cda148d00d08e612e4608404180820a4455f8239058a016417d82c708861cf429a82f5061b172408742c784720b1412d82c685f7096c6298445058f088460942c588ee2c4a157c05118a90a4614882af157e2e741638b1300b2327c2dd8563199e1dfc80284430e7a0db41628535021e304a17ac25b18250b1e5898c530712327a157c04104722afa148c04108ea0a4455f42a7805611247d98213058d0a4611c825b193e304c2dd8b9d192a41243c28fc10e8a41dc61742399a0a327210acc570b862fd2050c0a11c5507de384864681d700ac07541eb8d9e33dc3c287bb200a42ac2218ecc83cf00a41e041e186ce1bc20d2c1e718420fb45f6419f806606ba0bbc7cd1bb504fe01480530892190419f8f15020a1e043bf8783054e1d943b686df20563e3479380770a821e3209cc1ef18c1016e029844900563c5419f86410f021dfc08287650eda3e3421587ad08750106020805b157d03be0e582790aea1cc409c8774814309b415a80ef0de1016e5ce805b17b632740bb8c530142304c6f88cfd028a09ac14d813f185d05de22283f7049205dc64f85b70b8a09e40e58059088a0bd423982910fe61ec41578c111936) (q (ReplayFast.packedGroup 6 0x327406080750082012c5b7814d00f201d402580ad00822dbc0838449100a32c437181f508c21eac0c24107815a01040a68dc88097001c005855116c2012c2db81019dda304a03ac041015a01e42248b6100ea09f46584075800e002c2a883c300970104056802500a611240058007009610847d88dc909063ba411587810f0609ac10286df038e01d203cc079000e002c0808477163904067268c1280f3010405680250892001c0058b61020230bc1438d8b1dd21b8c2db85cb0eda3e142af8c9d0aa238bc03c8ca10332165a080c041029a02b40208007001637242db8c9d0546026a07ccc37023e077a075c7b70de1030600381a90015021e13f804080eb030403a408185d20b8467086ef19a501a602080530892002c0ec86e30dce1b9466786df0f02334c6c2848305ca0bfa02dc0411b16112400581d92171005e29a8536800f005c0038c5300b60acc034405b8082028c02d836b0892002c0ec8c1506f20bfc04383a280d3112402c8041026607fc150814f06f20c2478a82e90c521b6c848405b8892028c020801b0082160407581190b6e0de4135859a800f005c0518007008229141b58041000e0b5c51d401798a6005c020844501c6327400b8445008202b400d800b05320b74222804101c601a40a2803103b20c3c2db847b000e10dc02d8b9d08ee117c42c80811e2a141c64f827b20c230bc2088efd0312070407c81c481030104018844500161e04195876516c2041c1b0405b85ba111402080e300d2051400582bd063a1d947c58309093214d402d8f150a1e0c7c111810d16cd016e00581d90f061b7c02d81a31eb501a6020800b03b2020437d401798a602b400b8069008204040a88bec8203010400581d904e207c200bc041088a064c02086fb000e002c0ec8a5b002e0742056c00714b501a6003804100d202b45fa81cf148902b60348581008211ec222803100a20404574406998a6002c23d8069054602b407585b70232166432f8c130b96328208cc053088a010429a83090ed61bb43708d8b02323612075c053008200c4222800b03b210842418f25207204d43bf832b0c220a9c294876d01d60d7c21d40ad80160a8c2228007008228ec138827d0eb61b2c52f80ad0a6a07320e8c1f1010102b651d85cb14c1005e02086fb0dce1b7c6e58445001607640298d8505d20202003c00b002e0ec400b800b000e092c13780ad0d8e0102056c017015a002c06b8006815b2e74056807f008209fc1a540ad846e001a00bc247000f005c00583b1000d005e056801703ce2fe2056c01700fe160423d807b97f201445764077864e05746a14017800e01ec08d8077028a010403f85c905161d6c005801718a501ee03b8d1b008101de003804100fe1724145875b051602542e486eb0f86314c25783931add005e22d84af1b02084c6b781f9002d001e609804100fe01ec05680050082053403f85c9001600f40038483088601da003c04100fe001c3c040ad80f61d74020407b982608bc03d807f008202b4221800b16c207440058211949a2c4a0e8c28b012a1b943c08f45015a110c01e8b9d051602542e4802d0dce1bf43758745162601746bd81d080f708445fc807f0082001403d421180f6079e03f804104fe0de2056c5c9051602b203dc07f001600f402081e7088a01ec5fc8b4b15f62e7401682410a1608a20f3c04103262fe40f38b4a8327160423d803100a204040c9407b8886111403d40c3895210ba03fcc9d001601fc22180e5050101fe00583a7018601fc62940c38422030c140c44518a5030e0618c1280ff01fc02040c38186010413ec271093909be4b98b9c8187030c64e800b074e091a124c15316c9091e020839d18a508de0328b12846b33447ca422f9c720102109c4af0246037a061c0c3193a08461d3800a8187030c629804106f209c460940cf89c6033a0efc4af1ae907762bd84fa839b1744253413f824e1c62005c00b008103362df88b88103111437186e70eda1b7c3b38f8521223d6c7c5830904260d4429486110e4d002e5ed81cd0102111400d803108f61084108800b019a014c1de81dd063a04fc15e843b0dca1d942858f8b0612384c2a081df046e1b6a066c081042208bc0e68081088a006c03f86e50f023ffc0664211973a07341088080845f09dc7ac4211888a006c051821081032f6c13b8c53010200bc740802f01020734116c0930dca1e04371876d08f6045c589844909063e140058d5d1ffe16dc2af8c9f0a1e325416885b50ce632820c2d085163902060e68277173a084402c802f01261b8c667808114b6116c0c28e4b192908460178117162611d464a827700a611240498d5d1caa3ba4371850904561db46508f270bc613b40fa8c9e8103112402c802f084202040a682f683eb10840fa41cd9826073402041f19eb21b943c086e70dbe1b8c3b684451a8a1b2c3088031020207c4848420985062f6a0fac7510eda168a0e6cbdb1cd21bac3678613039a327a0d9c6e50e6206ca0f3c02d020107962e28304839b073416241d1901e0c020e7c449004a04020e6c041182606be0d78bda8083010455f41c988120aa20d7ce491cd1066632d8ccc829f1e043c186e50dbe362c1748d84826700942248fb11b863ba43bf82df12f5040614583a481df14245fb407d8dee0ad42eb4069855e2c52020c06900fa) (ReplayFast.packedGroup 6 0xdc04d867f002a03dc2df850905d62a4a07cc67f002a2b7c04d867f002a03b407b85bf0a122ec415c84850f0a1f2c79a40f781862f7c0618acd006e142407c8c1681db19fc00a809b018607b462b85bf090a1e0437280ed17ee2a9c7348bc281db07b40618c570b7e12143c287cb0136030c0ca8f34813719fc06180150136016c79c8d0901da30b45e78c49083e03dc6468b0b16ae2954027819e81ef030c6438b0914a6013c0e5857b04ea09a2076c09b0cfe030c14f81691e72016c00a8bdb01da03dc61a8c990b7e09d443140f78cfe030c14f81691cd63ce400a850901ee16fc3358a1303720c54188812984320b6c12b40f78a122c5c79c871114bd03b607b8af9186a31740768a4681ef02e462b40ed809e0d8a074c0c31921026e04d8c8281bb15ec1618e5901931f342d7409b8186032404d8ac701722b32064c67f002a030c04d80c9195631445ec81471621032664f80b98b7e40ea04dc67f1a5e19d469683dd0bea073c698831280f30b0455f404b835e2c32021c34d109900566828015007a030c4a48478802b0054025804300f20a8c2ca80c305aa34b4098809b019203740dc81c1105a029605c8c828137073430a8d351a2e1d1c33080f7025219141038bec80f3010c00a80c305aa012c69681310136029403c8259032102960618d2d01360ddc06480dd037206ec05281fd0a9e152432e832700ee037c24b85fe814b02e4431887304be222a04dc1cd1a6a345c3a38213067203b45f68373029d010e00a80c30096010c1518d2d0262076c0648d2b06ee0294641404381360054061804b1a5a010c29a80e9026207346958377014a080a098c2d5184206b464940e98c2a07d2021c2d51a5a320c02180c91a560ddc09880a5832e037405c81b9036a06ec17c88c710fa20b441f881101d20292021c2d5008604c60d68c2080870b5469681cd017234d468b8873109a084c09481951022089c8198071147d005677681310532012c0ef8015064a068a00ac2990086068c1fe840b0029077e14c8f9d034504c6061804b1a5a07c41bb8405019207f40ff81b9036a04c400381df036f06dc63741ff819203720fec0dd037202bc417882d0d1220ca098c82d107e04c444541f18186012c696829903e20732076c11f01d907c669a84891a2d07b62848c5083bf16fc5668c61058229920d6cca7048a1e4a09acc6b026a313a07bc4a3035a03dc10541ad912e0b8c439413595760b5c5874015849600546fa404b809601a205cc5cb0b7e307a025cd0503e2030c0ff80b9035a167413582991a5e0f8409a8c21192632d45908a670b86013c0254135826a070418341ad835a153c2cb40b983e202e20c6c229119102e605c8596831319ec33a83390bea18ca05cc59d0532030c13581ff03b2160429a855103fa06240f681cf0172077c1ec818d06e20f5c7de8145157e0cb463141898b3a07f42a7855103fe076406185810c660ce433d833906d20cf41b881c30172134c0c4818c8453225c1c8887c826b06e409a41ff8546167206ec0dd03fe231c34588ca81bb22fc45d86891171011e02380dc80d71704035422398da1f8c581420b85ca21b2103c9ab040e132c12786a10d1e22720edc15902d6076a0a6caaf029a2d420c6c8a910f222ac44986370d0e06320e3c44301ca082a07ac0f50975064e558801b1885049603184551a2104560c981c70446320200ac115002a3e7c09241cf839e08a434d869f119908a644c86931135068e0d18c88844f00ac01a80311449088e2868b968407322c5868b5914ae206c55b41f58e8e34c41014191982607d40c8421b9822142460442138946064416f82e910e507d60fa884d05be21ca102cb7f0a16304209ac13503fe232c34288c883ff1a7434788ce83eb0ba41708846826b04d445e41f1807a25220e6c1cd03e21a7c34888ce83e3231c34688ca83db30b45f68c3b0b96073e46488c70d2e225a0a7c1cf029d06260c48c2c83cf0a340f38a150d3e280a0f3c69b0d321a4c50041df9906318c2258a6683a300c469e41938326324a077c0ef1841073e0e7838306fd073e43a838f1101073644b88990d1222720e3d04d0b5502e61df80b907020e4443a41c1957e054461741a983da00820c4c1891485068e5678a670582318a0ccc50b1461064e8268ba28313112c6134185856a086a0a7c85310aa0df442b414182e639fa09ac8b90d2622ea099c17b0a1613fa097c063064504660bd8638821b23040344107824e116c06089730e32018402f82530976089a080cb0d191605fc84740f98506172c1dc40c388de01a60348c6e818300fc22d80c2815b049c79940878666188c2a68d6e806700cc0e5836f04ea0e1c05a814081030d9c3f180031c6101e608f807880fb39247ca4079854601dc00f853680eb08c41f782ec80d3001c641405b82be39aa025c07d1ce9010615183271b81002e5868007808202b400380690096362a003c00b000e01040568025089223640258ee88017002c0038041015a0094029844900963954774822d045617145ce8ca10bc62c4a025c087000d002e02080ad000e073c60940078016001c05684490082012c0348805004a016c240812f173a01d46c581a904f603e203ac075015a010402580691f46201203ac007001602b40208449009601a402d84830b6e362c04081008097)))) (q (q (ReplayFast.packedGroup 6 0x6e40c640718006030c641805500e239cc0af84c11a0a30bc0a2807f000e30fc636841f1f8d01fe5a48b5f1666107c272855680e3001c639405d857215ec13881b30f921bc403840558006049c02a8083074e01fc6108acf0186324c0038c7f0f8208ac65a805d17c101fe04180c3010201fc0f68ab280ff36542a685471c1e030403f80070bfe053432d859d04d6025411186e28103116c0938521007e10bc6ca854d0a8e03041d387c100c614bc22084bd0bfe196c2ce81c90d8501fe7078d950a9a151c06085ff0cb61674135810080bb170c8098b1880ab015402e8acf184211c40618c63196a114c5904055957e304c001805d1906148406180550812197c36186bf0c5e18c43348e2d1bc6020423882d5028a01fc63081950b8621ca03fc6fb0dd61f2c048807f1955024637d86eb0f961b8c07b807f8b86077202ac05d190611c402e8c530186378c64f8c95006210dc2e181590122410437586e30e8a1f2c6678c2f162633b475e82870572015c02a818109ee3f2c2d885af0e9e14ac3da856680bb000c02e858100fe31ba02ec00300ba324a056c28306750176290812700ba02b42048ab7181a049c0e1816f04e2423a056c16b037e05bc5598c0d185a0a1c8474081876a0edc151833080bb322c02e815d0159017601d8521024e030c61680af01b6020475b8d3700ba087405881c3030e060c360824d01f6133c05d85fb1e160dd435f817d029d02c620081b105a602c205dc03b1d6e148409381c3030e060c360824d01f618bc0708f75017614cc2ff865b0b2d036e01d8521024e06fc0e2840f080237446fa8d8f0886036c1268c4d156e30b413d81d1065a126429a80df1fd6165a06dc03b068603cc12981a901b5020661680af03fa2fcc5518c3d15ea0a1c04041fd815e2c2455b8f830df503d60bc8019838200e4290812712e6116c38c801900c2391c07a41f980a22fe20fac28f05f9000e0018c1283e3001c5ff41e781fe073e28581188217142c085400b80162c02001c0031939042e1ab857080e30004676404391820032001c00318a6320c64a805100862c4c038870e808701446418043039e296c0858b12839f001c4608c6e81eb137c07a84dc8313107c0c48dee821f107c0c4870c81eb125407a4043808602fc55f810f00a20014589410f80062a940018471000a2bda085c44b0441010e0018c4d00a206d2006c00718f5000e64e8c83017e000c6418471089a1cf429a85c904e61cfc3dd8cf71626043c15a8a348007320c00181ed000600340218c830b923254704810b039d000e641800d0b9232545ce850b209209043c080030e123a6a006cc951906010c00681e703db001c557400d83ce003423881118e1e29aa006c5c904e611c4535803f024a08ac2378ac30ae6044415c800d05e23b9c3a084f10ee9079e71d81df8106076e0038199800a2c0a021c043157d042e2858a7c8087325464180430516042c0cc8f450f021b9410f80948217009412080718a162e72021cc95190601c412a85c9008501c603880bf800e31ba038c471089a07640cb85c9084a229458981db017e047c25788111ae222bc19a878f0dae1c14190810b10fa01c40fc884c83b72afc36a8b60839f22e42669002839b09c47e141b5836a2aca0e0d003203a11bc40441bb80b205d20dac005161106be7a88359011106b6142828b150d068e864907e833f001458d4191855a218a0c4c6f902ad061680e8809200504ee0608ead1b29045613d813a81f300ac2259032819b03e464580f9002a19fc08a85250186033465540f981f2320a0bbc0c3175104ae0618c1e81f3142400a867f01861494035866b0b7e284c6978d2d0312079a07bc7e3163d02e60a88804802b02e464080150172001c2388c6c81db030c64c40b9990603b403585bf002a19fc06180b91a5a032423880f7000e292a07bc02b089640cc29a859681db005423880dd800e30fa05cc0b900d5032633d83dd030e04aa04dc06517f101ae0618c9e802b026c07680c901ba302c33f801517a230d40618c8d039601aa06ec0ed0192037423f8ab481bb03b406480c3191a026c6058b0b08a6312a064c0ed0136032406e80f70b8219ac194867f018611fc61683eb01f20f7416c8a0481f3276469789d481ef03b404d8c0881bb03b407440c981da026c07b866b01f2170406e8177065215ec064861282ef19fc0bb801515b905de00a8453150d037607b80f90b8219ac076867f15462bd400a80dd177d03e604d80ed0cfe00545d78a9115ce03dc0a38bf281ef03b404d867f0186303c5878abb002a2f5c73486e3199e0ad473240ed81ee2c4407680c3013603dc64c85bf05720b5443940ed8186026c33f801501da03dc64c85bf04362fdc5d98aeb000e12146008783118228f4225804f0e920d7207bc0f701da19fc00a80f902ee11fc2df8509090a1e043c287310e8a06141f58dea830b184c56c41778b7e142415c8fdd090903e604d80f915d104c62bd82c302ee0e7a07cc09b0cfe005407680f7176216fc28484850f021cc423f839f17d903de076867f002a026c0618b1f182e172c5ef847f030a30ca076c67f002a026c06180ed01ee326407c8b110262114c55e4131806e16fc10d82eb152903e65d98a8b08a62b8207bc0f901da026c33f801501ee16fc2848131070a1212098c0f901da) (q (ReplayFast.packedGroup 6 0x96c5ed800718e630a40f58108808b11c401dc0bf0096314c01d8b13009e33f404180888077113439e8535008a10bc24c853100762c5c0458ad50a622b44383846d1621022e56880d519fa2bbc14b80b51b66034456f403b889a1cf429a853119fa11b41358df1028a00ec5b2813d193100ee855803b0f75020e14b8082811338cc651408399fa38cc135835d17b901c600383968097012c036c47b0185012e62980bf08e201b40f6800718e62c0c025820d18e1012e0f68007160631cc08e8bc91dda16dc025406d80da2c4c55f827f010501b6038806d193a0a748308c9e8107362c3718ccf0fda0b0c64f4071993a2afc589804b193d01b60368c3719462b0458a8025063501b622680e5003330bc5898019193d000e2f3800280c311ec2db8002805f00bc175405f8af604da025ce290096333c072877f2049012e08e8bda8077333c7144019809e0d8c5ed4015852a3e5a006d0c9083a20f2000c001008600ec23680150032012a000c05f0086113c0318089007600040068409007e1484092806d0186197c71f90031b2a06bc2c9852f00c20eca036c00108de179a02fc043002a012c01d801981aa07b200ac0010186179c006803b0086005400c80010186179c025804300be38fc0f8405f81120004006803b0186179c32f8043081200fc02f8063089e400c80e81af0b26151c290806c80bf017c00cc001001a00ec06185e70cbe010c204803f0032018c2278e3f00e100561d3851b0cbe102401f812708b604ec33886bd0c62005200cc04b0002030c2f380430b6e0e9c041803f024e0062044ce0f0085017e60180070097010c01d80d5156e010c041804b0002010c01f805f17fa02242f38e3f203a2ebc29a842302490226025805f08de2ff202fc04b0002010c02f85e7011238fc635805d16010226000800d0076017c2f3865f0086012c204803f18ce018c2278071a00614c40d7901d0b26151c290846d00db04941d98cbb00c338b46cb81f280bf0804025c0430076035455b80430106303400080c30bce010c1d3804a8077010c01f89490002010c01d805f00c236542c98cfd03d9018602f803b0002003402185e703da11cc07a405f8076010c000805f1b2a164c67e8ab680bf010c02f8cfd02f20aaa02fcab30077010c000800d011e00ea00cc007003100ee0938521027e00ec030805f1afa03c2021c043182501a615b8b1e80ab030c63e4043821a010c23880688087010c5528af70186017462b4043957e030c5898453193d0066581800718e6010c5e44015810a022c0308252801b030c2f4400b8a6a1a8a000c0010382002a000c00b0002006423680148017002c0f88c0d00170034041800a801b00340618019014a0152006c00d0016020c586400d8002002c1d380a301860064005806d1a12035461682d5001901b655b80e918ce1fac37886e51cd22f3a005c0010186006400a84750016172c02ac00705aa21cc15a82b7160d010e14184a108860222005c0010032005423a8b0d0002002c6828019002a2adc682847500ba01c2005c00b0002006400a8475018600e40b684c1185a0b54584800d801a0ae42e08872801b2f5c63580a116b9002e0008019002a11d40618ab7001631346338bdb015a3242000c0011c760154021800c80ab3214021c001008605e402a8001007e01b44a481f080db303402ac055000200fc0418949000e06640f640558002020c02a40438002032c0008e3b00da010c0f8406d981a010e55f8001008600640368e3b000e2f22036c083024e171c017824303be1f04236822b047a2c42021c0190b8e06b40c84001808630740218bf91906006402180010cfe01b4528855d0032171452890bb17d901b664180190b8a010c00088c100da3f341358bb117fe00dc04c406d8b8a19fc5f6855d0c9a02ba021c06d1906010c000406d800200640368a5119062304049406d8032320c000806d18a5024e00385cb0cfe1574464864d185101b646085cb013900060588c1d016202ec64180190b8a19fc000809b15c90006547800717e211b45fb80ef090a1e043bf86e5199e01b404980011c9502ee0588a97190600c400c80070b8a300c2368c190a1209fc1dc40b18162320c00c85cb018200f405d8aab000e31142368455024a316c526822b0a122bf424287850e8a073205dc0b1159602c46418019019211b42e58271017503262e587151ed103060588c830032172c0608aab178e001c622846d0192316a060c0b101822b2a064c50904a1030664180b10032003423685cb041202ee01883b90a1232a2058c0bb01622aa205dcc83000e02c400c85cb000a02ec06084550421030633f8af308ea11dc62080c92076311a05dc007188611b42388adb15f200bc12140b1816210c46418019017611b45638509022102ee0588431190606f4003822114d102c66418431003200c412181db08da067a057d0c9083a285a04ec1a30019022615c85c31cd233e4371822b199e02240268cec8123170c63e403b823600ec22d84af03160eac1d8870101f60382043c46d180902062368c028033320c00c807f800e1cba038c0c30269015664281b51811006602a88c100aa39cc0af81450982030c00c8bed17fe10846088c171f8e2ce200cc00300aa13046828e7302be01c40438c830072027406180191b2a041c1228c3b0b2a) (ReplayFast.packedGroup 6 0x1a2009c47b0066001401785b700ae0334032841f008a030c01d800d000e006403d806900c61154561806d17be326401c803702f60ad40e5826d01561bc437b86f50e62033c3a2879b1c02098c23081330a0212c41e384410cda075c40080210166004c03a874c80f711ec022803b025501a623d80c30122301a022c065001a011423d80570076030c40f8caa80af00ec02b4065807601a2022c019000a3ce4022803b80f6107c01d802f0b8601940068c1102f615ec10b86f109ca1dd203dc02f00ca11ec061803304290196015806180320684002403b805600bc2e18007000a006423681ed1e720202017c00d00760184036802f090a01943bf407988f603b2032cccf08f6030c0328c9880db11ec061850b193101a623d80c30066315a032c17b0b4d00be01d802f08f604aa030c03b00af11b4025403b801a00ec02ac10b00fe325201dc00d005e065c01d8205090a1dfc6678083005e304401dc007010100be02a803b001a2f6c02b846d08f6030c0178caa80af00ec0254055807600640028f39008900ee0158019000a3ce40068055090a1dfc667803b08da00340418ac6807700ec00c40558032001479c850b03da11b4563402f8a1600ba006c00d08f6030c0158c9e8097001c23d80548077001479c81ec801b2e7400c8005006611ec0d08042800b327402b85c90096003401d82930dca1e048248007003211ec21880050339015e00c847b000a00cc037811700f5012e00c800d0076012c23d8431000a2b5a025c033003211ec04680428077012c01d85c90066022423680570096003479d803a80af1b943c080688097024c01dc033003211ec01d806503f100ee0198afb000b0034002800d003211ec01d80630096015c0008b8108da11540978c191d12079c59e4057807611bc00c804b049600ec3af800d003200ec0258057011a038c221806100c63a2407f820d16e211b40e78caa80c308342378ba880af0064025824b0076003403080570ebe0064031803308aa3a2407f8b4b032e00cc089811918b101ae00c8063006611b422a875f18ba3a240f38b4c80c3012c01d8033171e083c00c404b8076012c23d8019000200345ed8b811e1e1b94236878100c2412460c404b801a022c046801900de43245ed8f0f0dca1e045ce81e51e1e1bac36787210f860a3c018857500960aec03c405788da00ee0f8803b0032003412580570112038c046806b173a110c003801918ea05ec285887b009a34347448b5101fe18e2035c27f0019015e0068007011214b42398c7c80770034003803308f600ec5d68bf1096a1d8201dc019001a001c019806f04c201ac04a8b9d007617146218c7517b600c48648f5910f615d437580570f861c84367807880d700340038033083a0984051808f012a2e7403585c51886064c63f90c908fa145c45b406b800e11ec036806b01c6432411282b080d700cc621403b800e11ec01d803101c60ac40358c748077001c0198bbd00763102035c28f00d502560038033011a310a041c17b042d003600c847b011610c4589808300fe022c55f800d192a142c3878c12810701fc0458abf08f60064041800d801a006400381b6801b006423d8431012a0264037818f173a045c019817b0019026604a8ba5003211ec2188b1b0066063c0b9800c812b00640378c95012a382c0ad814516c2107c08b857502fe385a04ac01900723e946178bdb003200e44a4905f0295024e00c803308f60b740008b8e811700cc629408980660372041c001173901e62c781cb1ace3ca40f483490e52099a036c7c50f861bb43c28f2b012a066c242403380da00ca035c50b0771017e02f839e8067001c0198c6e80bf1c7c0d34033830a0062015c05f17b5006652d80bf08e201ac00c8025157d0066589806b003200cc01585d9157d01ae05f801918a611c4035847100f2013c589407988e2110c39e8535162600ac00c830d006501ae015801905f600ca034d04918b100ae003802b149e001c0158c7b000e00ac23d80c318fa01a4682806a80d311ec0618007005631f4034807901ca110c00c8033000e00ac13e8ab080f311ec0618007005631f4035c019006607bc5ed406980560064019800708f62a840348bbd0186311c2e182dd038e0bcc05e406988f6030c00381ef188d00ae52d8c9d003200cc16e847108f6030c16a802b089a03943df8255108e014615a8068805700ac00c8c5e805700ac682847b003200cc16e847101860b540ca880700a211b455485c30366017472b87810f8e2be424284ef03b9014616e819515fe2ab402780a9004a08d2015c019006611ec061813917b5006652d801900a2112c01582211939014600c802b08f60b740288b128057296c015806a808b11ec022402b803200ac2258581083e170c7b280f91e4a1e043c287cb0e62184c308857b00f2123c3ba4079856e01e2035c47b00d501e62bb87750b5e16b431e85290eed006600c8c1280b716fc63f40538af633d2022c0c315990066038806d162601fc02280330896013c00c8b9d0fe6325200cc019193e013c225838c80333274682805b003101160388044809709dc0e58e271eb1011603c8033982600cc52d403b8a1607d2019c0bf08de012c01d804501ba11ec0418e3319fa0a6c61b825b014631c45ee842100a6029c684803316c5020e67e829b04d6))) (q (ReplayFast.packedGroup 6 0x11b440f8b6c801f04bc00380a7000201b40478d1d0df61b8c667800b19a6300c0458c7c8017028c0288d50800f001c03184550016048c7444007800e002e000806d00122dc42298b3c800f002c0538001000e114c138806d05ae00fc007846718f1001e00380a7000200c40368019180e3a045c2401997da0b34000400b800e0004036800500160b34030400b806201b4229807d005d001e09180a7000e000404782a3064e002c24c8041008e037c29a8701028a3dc2005c00b088635148108271068d002e74487011e32350c0a2800a800f006413f80a7000e2e0c000803101323a040434007800e006e22980008033001c15f8000801f3d643718ccf00da0b2c77182b5180d001e0038001006201b463e807d183d001e097800100da0024003845300da0202003c08916810006004800700020064024800f08ce2cea00ccbf9001f017400740018012000400d804300ca0064022401b8012383c01e400f80da00dc0368009001e01b4003846718b9003e0248b70800f00240078001000e0114707803a800f003c004803d000e003c7078019829204bc02a4007801e0024003803900ca05ec1d881710756006402681450681003e007802500922fd2007c023001e007c011804900ba006a007c077001e01240368c56801f0ae438686f10e121cc42bd827104ca003c74d402580122ce200fc009164d005e52d80250176005c0298c35003e37bc66884b6803f005c0298c3502a2007c02b8a5b0176002459d804917ee3c0437d40538176296c00b801f1ec61bc4398870902fe02c40388bec803f005c02b8a5b0176023c0418f6309ca1bc437c86e50eca007c20f8d8b0df6055c1358151186e177c2cd85350612110c0558dba803f015c00f80528107296c05d80171e0202e461a4053802e296c004805302fe2d140a88e0680a700245b4401794b602ec780801714b6015c05d807701063dac0628b9b083e013c029408380ae007c03bc00916c1005e52d80570176002400b8b3900ee114c5a440778012013c0128b3904762d8c0fd811d1665005e05d8a5b01221bc43b2808300ae005c00fc04918a5005e08f8a5b1b1602141358f9300ee126400f801706b502466f78f631821021652d80d91b15020e52d80570146063c0418049010a3dac0a4856b04e22fd2042cb8d208a2dfa041c009011e2c940b2812080b7083402d408196e200260048465013900fe0368b94803701b45c84009803600245ce402d88ba160a004c09d08ce0204636817b013a020c22b8153005a35e40ba8e070dce01340048a4b0dfa0c0c01f8e0d0109020604881bb0102083464b4081837601640488083013a07ec0408bd88123024405a4083805a3a0461f8083012300b47404083810601b4638820d18e5020e0488d790dc6333c75a8083013a119c6364083812235e43718ccf010502466bc86e3199e01b4052817b012102960528d790dc6333c036809d195602cc0578c071aa2334a059c06d03c631f2057c5df025a297a052c2b508a635e43718ccf19a602d204ec06d006e027400d8032813b35e43718ccf05860972046c09d1dc502061618ceb1cb1006e00d806d006e0b0c05780eb0fd9006e00d80b30175006e05d80af1c52006c05786f10dca0204609806f0156327404680a48103006c05780810156083464e40818102039408e8bb0817701b464f40b580da31f2059c0af016309c4027823f19d9006e22b8c53015e110c051801b00da327c05882b9182502c601687ed05921bc4372876501ce1bea057c057015b008c52d40ab8bbe3fea054c0d70001029e0118000814b17cc522401189ca05cc2ba8273056a00446f986f10fb1026e04d8bda8143008c5ce409d83ee1bc204dc1cb04f214fc01a841f0e3a1d940b181e9018e3b2204ccb83103e306a04acc2f0286325200ac15d0029024e20f8cf481233b1463940559c720152045ce3d17b502261068b3e8103083460a407f98aa03f4612407b828e314a03cc15f0536027a03ac7bf108d01c60a8811480db11a4061406b8052013c1198db680d309d40e58734800b00146164065800a2fca030c005181d016e0028c8480af00146414055800a30f2025c005189901160028b8a808700145a3403d800a2d5201dc005164500e60028b36806f00146434033800a2e62017c00518d500860028c64803b00145294019800a2eba006c005156d001e002800116f900160388b130032001c097800d003211ec00380630042115474480ff08da007400280c31956073c5b8401d88f6006400e82dd000200140bb401d80420014006847b0186006400e800700c611b422a8e8901fe048c017806d04921bec37487171d1e32aa017c021000a003423d80c3006600645fd824b00d50076002800d0032001c031845519ae11ec061801900022e12003c04b000b001c02a8c1300c2001400682990032092c051847b0116006c221802f0ebe343400e8fa1059a0cda017c08b0146018400d800500323ce4003819709f21bec3718ccf20be11b410b817b1929001e5ce8005006611ec00c8043001a0a641258013000e00f485389490886386402d8483009a336c3bf80d30615008600680051a0a2afa009c5dd1df90036017807b001a00ec022801308f6030c00c8bdb1cd21b8c3748ccf0e2e0084236812f00f2142c0bd80ab05ce09240d54021800e) (q (ReplayFast.packedGroup 5 0x1c16e84eb00da1604001400d8002004c006800f0026005400bc00100922a9200ac01300da00045668007083e002402786d28027003c02b80b700920024027800700da305c5fa85730125002602b8015001e02dc609800f00020024024800d095e01246ff801c80130054629806d193e003c6848b9d0012001a007c017001e005402b84eb0176004c7e08d0318260ad41358094802700640038013182500660568b9c802f003c00a805716c2005c2c1845704b6001c0368bdb173a327c144807900be30ba00bc00f173a005412d8bdb000e01b403c8ca1193e30bc2dc8130801f015c00b8019001e00b452d400f802e015c00c85e1002a2d840278027200e003c00f86f08033005400b8b610032013c08290070de2007c746850d1941007e12d8007028a055404f8df10536026c6124019802a005c05d8a5b1f5e025c1358ca1000e143433585b9068a30ba00bcc130032005c5b0401996c201b460b82b50119005e15c808c8027074c5ed400b89ca0622004c4e5021d001e02b80090142001a004c19700da327400a80570146002c2ef85db0012001e0038a5a8017001c52d819700da327400a805701463ce4438800987e60b540d28419001621b2003c06d000e006c00b802900420024221810316c10026010801f000e006c64f8009193a005402b8019004611940094023802e00a464e801500ae39ac2ef8145001d004e5fa801317fd008600f8007003605ec64f804f193a005402b8017016e05840348bec803313ac59c8b49053e177c2c1846502d22d9c00c8b4e803f001c00d90070de21cc464f8613002d006e02b8467192900260038057002e002400d806b020a01242338b5e8037015c00a8c9d1c66119c6084009802e076402b8015193a38cc037834d000e013c80386f30dbe01cc082800900922ce2004c007002e0784803400780de327400a8057002e07640518007000a01b400482d5182e0ad412a8074800f01bc0038b9d0b42327400a8057014600246094007800e005a00cc66b088e22aa00bcbdb047200560008abe802700d42238102801f013c081810508860754746400988fe3414719829f0bbe166c033861b0bf6198400981291989001e0f08dee800b01b45d4400180ae00042338016800301b400780370056000400782c300120014125875f004200cc02c8149000e016c1d3804a800b048c12580a9002a00140b380310095002600780090079003e05d800f000200245b0834f00f62f6a007c04900ed001e0188140800300040188007001e006403e806d0012007c5a04019801e001c00080090032006c00fc1471659006600780a7000201b40048b2b16a6) (ReplayFast.packedGroup 2 0x2b846b1626006c007800100063424006800700da01240048c57000a107c00840098012013c0038573012600340048def0dee1d1400381d30572003c0018049000234242c08b8d17820d5403f400180120034003801300da00040058acc8027003c00b8003801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23989 : (runProg 6 (evenMask 217) (s23989,get4 s23989 0) p23989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h46 h52 h72 h77 h85 h103 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6657 u46 46) u52 52) u110 110) u116 116)
  have u89 := (R (R (R (R Z6658 u46 46) u52 52) u110 110) u116 116)
  have u59 := (R (R (R (R Z6659 u46 46) u52 52) u110 110) u116 116)
  have u123 := (R (R (R (R Z6660 u46 46) u52 52) u110 110) u116 116)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s23989 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z930,Z5735,Z930,Z930⟩,⟨Z1642,Z7655,Z1642,Z1642⟩,Z2946⟩,⟨⟨Z187,(R (R Z4838 u8 8) u72 72),Z187,Z187⟩,⟨Z1106,Z6943,Z1106,Z1106⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R Z7803 u46 46) u110 110),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,Z3265⟩,⟨⟨Z567,Z5093,Z567,Z567⟩,⟨Z1236,Z7137,Z1236,Z1236⟩,(R Z2406 u39 39),Z3432⟩,⟨⟨Z744,Z5305,Z744,Z744⟩,⟨Z1504,(R (R Z7430 u52 52) u116 116),Z1504,Z1504⟩,Z2753,Z3690⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4758 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z977 91),Z5871,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7684 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4862 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1138,Z6992,Z1138,Z1138⟩,⟨(R (R Z2139 u44 44) u46 46),(R (R (R (R Z7839 u46 46) u52 52) u110 110) u116 116),(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,Z3284⟩,⟨⟨Z605,Z5129,Z605,Z605⟩,⟨(R Z1331 u25 25),(R (R Z7169 u52 52) u116 116),(R Z1331 u25 25),(R Z1331 u25 25)⟩,(R u108 Z2480 108),Z3495⟩,⟨⟨Z789,Z5389,Z789,Z789⟩,⟨Z1534,(R (R Z7477 u46 46) u110 110),Z1534,Z1534⟩,Z2806,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4781 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1014 u52 52),(R (R Z6833 u46 46) u110 110),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1815 u97 97),Z7736,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u57 Z3124 57)⟩,⟨⟨Z460,(R (R Z4890 u8 8) u72 72),Z460,Z460⟩,⟨(R u21 Z1163 21),(R (R Z7024 u46 46) u110 110),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u108 Z2254 108),Z3315⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z5169,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨(R u91 Z1388 91),Z7236,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2561,Z3546⟩,⟨⟨(R Z827 u72 72),Z5478,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1560 27),(R (R Z7525 u46 46) u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2868,Z3814⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4807 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1049 21),(R (R Z6873 u46 46) u110 110),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u37 Z1885 37),(R (R Z7764 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z3207 u110 110)⟩,⟨⟨Z509,Z5070,Z509,Z509⟩,⟨Z1205,Z7090,Z1205,Z1205⟩,(R u37 Z2287 37),Z3359⟩,⟨⟨Z714,Z5188,Z714,Z714⟩,⟨(R u91 Z1426 91),(R (R (R (R Z7279 u46 46) u52 52) u110 110) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2606,Z3620⟩,⟨⟨Z896,Z5668,Z896,Z896⟩,⟨Z1606,(R (R Z7556 u46 46) u110 110),Z1606,Z1606⟩,Z2905,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4733 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,Z5814,Z934,Z934⟩,⟨Z1648,(R (R Z7661 u46 46) u110 110),Z1648,Z1648⟩,(R u57 Z2950 57)⟩,⟨⟨Z191,(R (R Z4844 u8 8) u72 72),Z191,Z191⟩,⟨Z1110,(R (R Z6953 u46 46) u110 110),Z1110,Z1110⟩,⟨Z2054,(R (R Z7807 u46 46) u110 110),Z2054,Z2054⟩,Z3269⟩,⟨⟨Z582,Z5099,Z582,Z582⟩,⟨Z1245,(R (R Z7146 u46 46) u110 110),Z1245,Z1245⟩,Z2443,Z3443⟩,⟨⟨Z759,Z5317,Z759,Z759⟩,⟨Z1508,(R (R Z7440 u52 52) u116 116),Z1508,Z1508⟩,Z2771,Z3707⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4762 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,(R (R Z6727 u52 52) u116 116),Z985,Z985⟩,⟨(R Z1734 u38 38),(R (R Z7699 u46 46) u110 110),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4866 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1142 u85 85),(R (R Z6997 u52 52) u116 116),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z2145 108),(R (R Z7843 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3299⟩,⟨⟨(R u108 Z610 108),Z5135,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1353,Z7199,Z1353,Z1353⟩,(R u57 Z2490 57),Z3510⟩,⟨⟨(R Z799 u8 8),Z5441,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1540,(R (R Z7484 u52 52) u116 116),Z1540,Z1540⟩,Z2815,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4787 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1026,(R (R Z6844 u52 52) u116 116),Z1026,Z1026⟩,⟨Z1825,(R (R Z7742 u46 46) u110 110),Z1825,Z1825⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z471,(R (R Z4899 u8 8) u72 72),Z471,Z471⟩,⟨Z1180,Z7028,Z1180,Z1180⟩,(R u108 Z2260 108),Z3321⟩,⟨⟨(R u13 Z673 13),Z5174,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R u27 Z1396 27),(R (R Z7251 u46 46) u110 110),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2574,Z3570⟩,⟨⟨(R u1 Z833 1),Z5493,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1570 27),(R (R Z7533 u46 46) u110 110),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2875,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4812 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6892,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z7773,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,Z3211⟩,⟨⟨(R u27 Z518 27),Z5074,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1214,(R (R Z7112 u46 46) u110 110),Z1214,Z1214⟩,(R u37 (R u13 Z2296 13) 37),Z3376⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z5192,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨(R u91 Z1430 91),(R (R Z7283 u52 52) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R Z2619 u52 52) u59 59),Z3639⟩,⟨⟨Z908,Z5678,Z908,Z908⟩,⟨Z1620,(R (R Z7563 u52 52) u116 116),Z1620,Z1620⟩,(R Z2910 u116 116),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4747 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z941 27),Z5848,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1652,(R (R Z7673 u46 46) u110 110),Z1652,Z1652⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4848 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1115,Z6974,Z1115,Z1115⟩,⟨(R u57 Z2074 57),(R (R Z7813 u52 52) u116 116),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3273⟩,⟨⟨Z592,Z5105,Z592,Z592⟩,⟨(R Z1251 u72 72),(R (R Z7158 u46 46) u110 110),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R (R Z2458 u44 44) u46 46),Z3449⟩,⟨⟨(R Z773 u77 77),Z5354,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1513,Z7451,Z1513,Z1513⟩,Z2790,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4766 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1000,(R (R Z6787 u46 46) u110 110),Z1000,Z1000⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z7720 u46 46) u110 110),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R u108 Z3097 108)⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4873 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u21 Z1149 21),(R (R Z7005 u52 52) u116 116),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2170,(R (R Z7849 u52 52) u116 116),Z2170,Z2170⟩,Z3306⟩,⟨⟨(R u13 Z621 13),Z5155,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R Z1357 u89 89),Z7205,(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u121 Z2529 121),Z3519⟩,⟨⟨Z806,Z5452,Z806,Z806⟩,⟨Z1547,(R (R Z7506 u46 46) u110 110),Z1547,Z1547⟩,(R Z2831 u39 39),Z3786⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4799 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1036,Z6854,Z1036,Z1036⟩,⟨(R u108 Z1849 108),(R (R Z7754 u46 46) u110 110),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3180⟩,⟨⟨Z484,Z4960,Z484,Z484⟩,⟨Z1184,(R (R Z7047 u46 46) u110 110),Z1184,Z1184⟩,(R u108 Z2265 108),Z3327⟩,⟨⟨(R u13 Z679 13),Z5179,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u27 Z1402 27),(R (R Z7261 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2586,Z3577⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5528,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1585 91),Z7541,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2887,Z3830⟩⟩,⟨⟨⟨Z161,(R (R Z4819 u8 8) u72 72),Z161,Z161⟩,⟨(R u21 Z1098 21),Z6907,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z7784 u46 46) u110 110),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,Z3240⟩,⟨⟨(R u91 Z544 91),Z5083,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1224 u8 8),(R (R Z7124 u52 52) u116 116),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2386,Z3384⟩,⟨⟨(R u13 Z725 13),Z5213,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R Z7288 u52 52) u116 116),(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,(R (R Z2645 u116 116) u123 123),Z3645⟩,⟨⟨Z918,Z5702,Z918,Z918⟩,⟨Z1626,Z7643,Z1626,Z1626⟩,(R u57 Z2926 57),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4754 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z5859,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1656,(R (R Z7678 u52 52) u116 116),Z1656,Z1656⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4856 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1134,Z6979,Z1134,Z1134⟩,⟨Z2117,(R (R Z7835 u46 46) u110 110),Z2117,Z2117⟩,Z3278⟩,⟨⟨(R u108 Z600 108),Z5112,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1324,(R (R Z7162 u46 46) u110 110),Z1324,Z1324⟩,(R u108 Z2468 108),Z3475⟩,⟨⟨Z778,Z5385,Z778,Z778⟩,⟨Z1525,(R (R Z7464 u52 52) u116 116),Z1525,Z1525⟩,(R Z2801 u117 117),Z3724⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4772 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1010,(R (R Z6802 u52 52) u116 116),Z1010,Z1010⟩,⟨(R Z1786 u39 39),(R (R Z7728 u52 52) u116 116),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z434 65),(R (R Z4885 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1158,Z7013,Z1158,Z1158⟩,(R u108 Z2203 108),Z3311⟩,⟨⟨(R u13 Z637 13),Z5162,(R u13 Z637 13),(R u13 Z637 13)⟩,⟨(R u91 Z1379 91),(R (R Z7232 u46 46) u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2548,Z3525⟩,⟨⟨Z819,Z5468,Z819,Z819⟩,⟨Z1552,(R (R Z7518 u52 52) u116 116),Z1552,Z1552⟩,Z2861,Z3792⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4803 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1040 u116 116),(R (R Z6869 u46 46) u110 110),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1857,(R (R Z7759 u52 52) u116 116),Z1857,Z1857⟩,(R Z3184 u46 46)⟩,⟨⟨Z501,Z5065,Z501,Z501⟩,⟨Z1199,Z7084,Z1199,Z1199⟩,(R u108 Z2270 108),Z3341⟩,⟨⟨Z688,Z5183,Z688,Z688⟩,⟨(R u91 Z1422 91),(R (R Z7268 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2591 u116 116),Z3602⟩,⟨⟨Z883,Z5583,Z883,Z883⟩,⟨(R u91 Z1592 91),(R (R Z7552 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2895,Z3840⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4828 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1102 21),(R (R Z6913 u52 52) u116 116),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u103 Z2009 103),Z7789,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z3260 u123 123)⟩,⟨⟨(R u91 Z557 91),Z5087,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1229,Z7132,Z1229,Z1229⟩,Z2394,Z3390⟩,⟨⟨Z732,Z5233,Z732,Z732⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R Z7407 u52 52) u116 116),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,(R u37 Z2714 37),Z3666⟩,⟨⟨Z924,Z5706,Z924,Z924⟩,⟨Z1634,(R (R Z7648 u52 52) u116 116),Z1634,Z1634⟩,(R u121 Z2933 121),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z931,Z5736,Z931,Z931⟩,⟨Z1643,(R (R Z7656 u52 52) u116 116),Z1643,Z1643⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z188 u72 72),(R (R Z4840 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1107,Z6947,Z1107,Z1107⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R (R Z7804 u46 46) u52 52) u110 110) u116 116),(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,Z3266⟩,⟨⟨Z570,Z5095,Z570,Z570⟩,⟨Z1238,(R (R Z7139 u46 46) u110 110),Z1238,Z1238⟩,Z2418,Z3433⟩,⟨⟨Z755,Z5307,Z755,Z755⟩,⟨Z1505,Z7431,Z1505,Z1505⟩,Z2764,Z3691⟩⟩,⟨⟨⟨Z35,(R (R Z4759 u8 8) u72 72),Z35,Z35⟩,⟨(R u91 Z979 91),Z5872,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7686,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z300,(R (R Z4863 u8 8) u72 72),Z300,Z300⟩,⟨Z1139,Z6993,Z1139,Z1139⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z7840 u46 46) u110 110),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3288⟩,⟨⟨(R u108 Z606 108),Z5131,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1344,Z7194,Z1344,Z1344⟩,Z2481,Z3496⟩,⟨⟨Z790,Z5421,Z790,Z790⟩,⟨Z1537,(R (R Z7478 u46 46) u110 110),Z1537,Z1537⟩,Z2807,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4782 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1016,(R (R Z6835 u52 52) u116 116),Z1016,Z1016⟩,⟨Z1818,(R (R Z7737 u52 52) u116 116),Z1818,Z1818⟩,(R u121 Z3132 121)⟩,⟨⟨Z463,(R (R Z4892 u8 8) u72 72),Z463,Z463⟩,⟨(R u21 Z1164 21),(R (R Z7025 u46 46) u110 110),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u108 Z2256 108),Z3316⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z5170,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨(R u91 Z1390 91),(R (R Z7242 u46 46) u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2563 u52 52),Z3547⟩,⟨⟨(R Z828 u72 72),Z5480,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1564 27),Z7526,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2869,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4809 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z6878 u52 52) u116 116),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R Z7765 u52 52) u116 116),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,(R Z3208 u110 110)⟩,⟨⟨Z510,Z5071,Z510,Z510⟩,⟨Z1206,(R (R Z7091 u52 52) u116 116),Z1206,Z1206⟩,(R u37 Z2290 37),Z3372⟩,⟨⟨(R Z718 u77 77),Z5189,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u91 Z1427 91),(R (R Z7280 u46 46) u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2613,Z3632⟩,⟨⟨Z898,Z5670,Z898,Z898⟩,⟨Z1609,(R (R Z7557 u52 52) u116 116),Z1609,Z1609⟩,(R Z2906 u116 116),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4741 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,Z5815,Z935,Z935⟩,⟨Z1649,Z7662,Z1649,Z1649⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z192 u72 72),(R (R Z4845 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1111,Z6954,Z1111,Z1111⟩,⟨(R (R Z2063 u72 72) u102 102),(R (R Z7808 u52 52) u116 116),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,Z3270⟩,⟨⟨(R Z587 u44 44),Z5100,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1248 u72 72),Z7147,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2444,Z3445⟩,⟨⟨Z760,Z5318,Z760,Z760⟩,⟨Z1509,Z7445,Z1509,Z1509⟩,(R Z2776 u38 38),Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4763 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R (R Z6742 u46 46) u110 110),Z989,Z989⟩,⟨(R Z1735 u38 38),(R (R Z7701 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4867 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1143 u85 85),Z6998,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u108 Z2147 108),(R (R Z7844 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3300⟩,⟨⟨(R u108 Z611 108),Z5136,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1354 u89 89),Z7200,(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u57 Z2499 57),Z3512⟩,⟨⟨(R Z801 u8 8),Z5443,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1542,(R (R Z7485 u52 52) u116 116),Z1542,Z1542⟩,Z2824,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4788 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,(R (R Z6850 u46 46) u110 110),Z1027,Z1027⟩,⟨Z1831,Z7743,Z1831,Z1831⟩,Z3158⟩,⟨⟨Z472,(R (R Z4900 u8 8) u72 72),Z472,Z472⟩,⟨Z1181,(R (R Z7031 u52 52) u116 116),Z1181,Z1181⟩,(R u108 Z2261 108),Z3322⟩,⟨⟨(R u13 Z674 13),Z5175,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R u27 Z1397 27),(R (R Z7253 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2577,Z3572⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5494,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1571 27),(R (R Z7535 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2879,Z3824⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4814 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z6895 u46 46) u110 110),Z1095,Z1095⟩,⟨(R u103 (R u101 Z1988 101) 103),Z7774,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,Z3219⟩,⟨⟨(R u27 Z522 27),Z5076,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1219,Z7113,Z1219,Z1219⟩,Z2382,Z3378⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z5199,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨Z1447,Z7284,Z1447,Z1447⟩,(R (R Z2641 u116 116) u123 123),Z3641⟩,⟨⟨Z909,Z5679,Z909,Z909⟩,⟨Z1621,Z7566,Z1621,Z1621⟩,(R u57 Z2915 57),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4751 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z945 27),Z5849,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1653,(R (R (R (R Z7674 u46 46) u52 52) u110 110) u116 116),Z1653,Z1653⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4849 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1121,(R (R Z6976 u46 46) u110 110),Z1121,Z1121⟩,⟨(R u57 Z2076 57),(R (R Z7814 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3275⟩,⟨⟨Z593,Z5106,Z593,Z593⟩,⟨(R Z1252 u72 72),(R (R (R (R Z7159 u46 46) u52 52) u110 110) u116 116),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R (R Z2461 u44 44) u46 46),Z3469⟩,⟨⟨(R Z774 u77 77),Z5359,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1520,(R (R Z7457 u52 52) u116 116),Z1520,Z1520⟩,Z2792,Z3718⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4767 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,(R (R Z6789 u52 52) u116 116),Z1001,Z1001⟩,⟨(R Z1762 u97 97),(R (R Z7721 u46 46) u110 110),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z406,(R (R Z4874 u8 8) u72 72),Z406,Z406⟩,⟨(R u21 Z1150 21),(R (R Z7010 u46 46) u110 110),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7850 u52 52) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3308⟩,⟨⟨(R u13 Z622 13),Z5158,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R Z1358 u89 89),(R (R Z7209 u46 46) u110 110),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R (R Z2537 u97 97) u117 117),Z3521⟩,⟨⟨Z809,Z5454,Z809,Z809⟩,⟨Z1548,Z7507,Z1548,Z1548⟩,(R u103 Z2852 103),Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4800 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1037 u116 116),(R (R Z6857 u46 46) u110 110),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1851,(R (R (R (R Z7755 u46 46) u52 52) u110 110) u116 116),Z1851,Z1851⟩,(R Z3181 u46 46)⟩,⟨⟨Z488,Z5058,Z488,Z488⟩,⟨(R Z1196 u85 85),(R (R Z7049 u52 52) u116 116),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u108 Z2266 108),Z3331⟩,⟨⟨Z682,Z5180,Z682,Z682⟩,⟨(R u27 Z1403 27),Z7263,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2587,Z3578⟩,⟨⟨(R u65 Z859 65),Z5530,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),(R (R Z7542 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2889,Z3833⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4822 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1099 21),Z6909,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z7785 u46 46) u110 110),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,Z3245⟩,⟨⟨(R u91 Z550 91),Z5084,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1225 u8 8),Z7128,(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2388,Z3385⟩,⟨⟨(R u13 Z726 13),Z5214,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7289 u52 52) u116 116),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u37 Z2703 37),Z3651⟩,⟨⟨Z920,Z5703,Z920,Z920⟩,⟨Z1628,Z7644,Z1628,Z1628⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4755 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z970 91),Z5868,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1657,Z7679,Z1657,Z1657⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4857 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1135,Z6983,Z1135,Z1135⟩,⟨Z2126,(R (R Z7836 u46 46) u110 110),Z2126,Z2126⟩,Z3279⟩,⟨⟨Z602,Z5113,Z602,Z602⟩,⟨Z1327,(R (R Z7163 u52 52) u116 116),Z1327,Z1327⟩,Z2471,Z3488⟩,⟨⟨Z781,Z5386,Z781,Z781⟩,⟨Z1526,(R (R Z7474 u46 46) u110 110),Z1526,Z1526⟩,(R (R Z2802 u102 102) u117 117),Z3754⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4777 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1011 u52 52),(R (R Z6823 u46 46) u110 110),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1787 u39 39),(R (R Z7729 u52 52) u116 116),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z441 65),(R (R Z4886 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1160 21),Z7014,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R Z2222 u123 123),Z3312⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z5163,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨(R u91 Z1380 91),Z7233,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2551,Z3531⟩,⟨⟨Z822,Z5469,Z822,Z822⟩,⟨Z1553,Z7519,Z1553,Z1553⟩,Z2862,Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4804 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1041 u116 116),(R (R (R (R Z6870 u46 46) u52 52) u110 110) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 Z1859 108),Z7760,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3186⟩,⟨⟨Z506,Z5066,Z506,Z506⟩,⟨(R Z1200 u85 85),Z7085,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u108 Z2271 108),Z3351⟩,⟨⟨Z708,Z5184,Z708,Z708⟩,⟨(R u91 Z1423 91),Z7269,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2592,Z3603⟩,⟨⟨Z884,Z5584,Z884,Z884⟩,⟨(R u91 Z1596 91),(R (R (R (R Z7553 u46 46) u52 52) u110 110) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2899,Z3854⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4831 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1103 21),Z6914,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2011,(R (R Z7791 u52 52) u116 116),Z2011,Z2011⟩,(R Z3262 u123 123)⟩,⟨⟨(R u91 Z558 91),Z5088,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1231,(R (R Z7133 u52 52) u116 116),Z1231,Z1231⟩,Z2395,Z3412⟩,⟨⟨Z733,Z5273,Z733,Z733⟩,⟨Z1500,Z7408,Z1500,Z1500⟩,(R u37 (R u21 Z2716 21) 37),Z3668⟩,⟨⟨Z926,Z5707,Z926,Z926⟩,⟨Z1636,Z7650,Z1636,Z1636⟩,(R u121 Z2939 121),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3890,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,Z5749,Z932,Z932⟩,⟨Z1646,Z7657,Z1646,Z1646⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z189 u72 72),(R (R Z4842 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1108,Z6949,Z1108,Z1108⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R Z7805 u46 46) u110 110),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,Z3267⟩,⟨⟨Z576,Z5096,Z576,Z576⟩,⟨Z1240,(R (R Z7141 u52 52) u116 116),Z1240,Z1240⟩,(R Z2431 u109 109),Z3439⟩,⟨⟨Z757,Z5308,Z757,Z757⟩,⟨Z1506,Z7432,Z1506,Z1506⟩,Z2766,Z3694⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4760 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z980 91),Z6714,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,(R (R Z7691 u46 46) u110 110),Z1712,Z1712⟩,Z3052⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4864 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1140,(R (R Z6995 u46 46) u110 110),Z1140,Z1140⟩,⟨(R Z2141 u44 44),(R (R Z7841 u46 46) u110 110),(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3294⟩,⟨⟨Z608,Z5132,Z608,Z608⟩,⟨Z1347,(R (R Z7196 u46 46) u110 110),Z1347,Z1347⟩,(R Z2485 u110 110),Z3508⟩,⟨⟨Z796,Z5431,Z796,Z796⟩,⟨Z1538,(R (R Z7479 u52 52) u116 116),Z1538,Z1538⟩,Z2811,Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4784 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,(R (R Z6842 u46 46) u110 110),Z1018,Z1018⟩,⟨Z1819,Z7738,Z1819,Z1819⟩,(R u121 Z3138 121)⟩,⟨⟨Z466,(R (R Z4894 u8 8) u72 72),Z466,Z466⟩,⟨Z1167,(R (R Z7026 u46 46) u110 110),Z1167,Z1167⟩,(R u108 Z2258 108),Z3317⟩,⟨⟨Z671,Z5171,Z671,Z671⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7244 u52 52) u116 116),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2565 u52 52),Z3550⟩,⟨⟨(R Z829 u72 72),Z5481,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1565 27),(R (R Z7527 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2873,Z3817⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4810 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z6879 u52 52) u116 116),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u103 (R u101 Z1985 101) 103),(R (R Z7770 u46 46) u110 110),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,(R Z3209 u110 110)⟩,⟨⟨Z511,Z5072,Z511,Z511⟩,⟨Z1208,Z7108,Z1208,Z1208⟩,(R u37 (R u13 Z2291 13) 37),Z3373⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z5190,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨(R u91 Z1428 91),(R (R Z7281 u46 46) u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R Z2616 u52 52) u59 59),Z3633⟩,⟨⟨Z904,Z5676,Z904,Z904⟩,⟨Z1610,(R (R Z7561 u52 52) u116 116),Z1610,Z1610⟩,(R Z2907 u116 116),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4744 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,Z5816,Z936,Z936⟩,⟨Z1650,(R (R Z7663 u52 52) u116 116),Z1650,Z1650⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z193 u72 72),(R (R Z4846 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1113,(R (R Z6955 u52 52) u116 116),Z1113,Z1113⟩,⟨(R u57 Z2067 57),Z7810,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3271⟩,⟨⟨(R Z588 u44 44),Z5101,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1249,(R (R Z7148 u52 52) u116 116),Z1249,Z1249⟩,Z2445,Z3446⟩,⟨⟨(R Z771 u77 77),Z5321,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1510,(R (R Z7447 u46 46) u110 110),Z1510,Z1510⟩,(R Z2777 u38 38),Z3713⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4764 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z992,(R (R Z6744 u52 52) u116 116),Z992,Z992⟩,⟨(R Z1737 u38 38),(R (R Z7708 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4869 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1144 u85 85),Z6999,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z2157 108),(R (R Z7845 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3301⟩,⟨⟨Z612,Z5137,Z612,Z612⟩,⟨(R Z1355 u89 89),Z7203,(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2511,Z3515⟩,⟨⟨(R Z803 u8 8),Z5444,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1543,Z7503,Z1543,Z1543⟩,(R Z2829 u39 39),Z3782⟩⟩,⟨⟨⟨Z88,(R (R Z4795 u8 8) u72 72),Z88,Z88⟩,⟨Z1029,Z6851,Z1029,Z1029⟩,⟨(R u108 Z1846 108),(R (R Z7744 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3173⟩,⟨⟨Z475,(R (R Z4901 u8 8) u72 72),Z475,Z475⟩,⟨Z1182,(R (R Z7032 u52 52) u116 116),Z1182,Z1182⟩,(R u108 Z2262 108),Z3325⟩,⟨⟨(R u13 Z676 13),Z5176,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u27 Z1399 27),Z7255,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2584,Z3574⟩,⟨⟨(R u1 Z840 1),Z5495,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1580 91),Z7536,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2881 u52 52),Z3825⟩⟩,⟨⟨⟨Z139,(R (R Z4815 u8 8) u72 72),Z139,Z139⟩,⟨(R u21 Z1096 21),(R (R Z6897 u52 52) u116 116),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z7782 u46 46) u110 110),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,(R Z3233 u59 59)⟩,⟨⟨(R u27 Z528 27),Z5079,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1222 u8 8),(R (R Z7114 u52 52) u116 116),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2383,Z3380⟩,⟨⟨(R Z723 u110 110),Z5205,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u21 Z1449 21),Z7285,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R (R Z2642 u116 116) u123 123),Z3642⟩,⟨⟨Z911,Z5699,Z911,Z911⟩,⟨Z1622,(R (R Z7639 u52 52) u116 116),Z1622,Z1622⟩,(R u57 Z2917 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4752 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z954 27),Z5850,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1654,(R (R Z7675 u46 46) u110 110),Z1654,Z1654⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4852 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1132,Z6977,Z1132,Z1132⟩,⟨(R u121 Z2093 121),(R (R (R (R Z7833 u46 46) u52 52) u110 110) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3276⟩,⟨⟨Z596,Z5107,Z596,Z596⟩,⟨(R Z1253 u72 72),(R (R Z7160 u46 46) u110 110),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u108 Z2466 108),Z3470⟩,⟨⟨(R Z776 u77 77),Z5360,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1521,Z7459,Z1521,Z1521⟩,Z2797,Z3721⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4768 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1003,Z6797,Z1003,Z1003⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7723 u52 52) u116 116),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z3105⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R Z4879 u8 8) u72 72),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u21 Z1151 21),Z7011,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7851 u52 52) u116 116),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3309⟩,⟨⟨(R u13 Z628 13),Z5159,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u27 Z1365 27),(R (R Z7211 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2541,Z3522⟩,⟨⟨Z813,Z5458,Z813,Z813⟩,⟨Z1549,Z7509,Z1549,Z1549⟩,(R Z2854 u117 117),Z3789⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4801 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1038 u116 116),Z6858,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z1853 108),(R (R Z7756 u46 46) u110 110),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z3182 u46 46)⟩,⟨⟨Z497,Z5059,Z497,Z497⟩,⟨(R Z1197 u85 85),(R (R Z7076 u46 46) u110 110),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u108 Z2267 108),Z3337⟩,⟨⟨Z683,Z5181,Z683,Z683⟩,⟨(R u27 Z1404 27),(R (R Z7266 u46 46) u110 110),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2588 u116 116),Z3579⟩,⟨⟨(R u65 Z866 65),Z5538,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),Z7543,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2893,Z3835⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4826 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1100 21),(R (R Z6911 u46 46) u110 110),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z7787 u52 52) u116 116),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u91 Z554 91),Z5085,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1227 u8 8),Z7129,(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2389,Z3386⟩,⟨⟨(R u13 Z728 13),Z5215,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨(R (R Z1496 u77 77) u89 89),Z7292,(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,(R u37 (R u21 Z2710 21) 37),Z3661⟩,⟨⟨Z922,Z5704,Z922,Z922⟩,⟨Z1630,(R (R Z7646 u46 46) u110 110),Z1630,Z1630⟩,(R u121 Z2931 121),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4756 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),Z5869,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1658,(R (R Z7682 u52 52) u116 116),Z1658,Z1658⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4858 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1136,(R (R Z6986 u46 46) u110 110),Z1136,Z1136⟩,⟨Z2137,(R (R (R (R Z7837 u46 46) u52 52) u110 110) u116 116),Z2137,Z2137⟩,Z3281⟩,⟨⟨Z603,Z5114,Z603,Z603⟩,⟨(R Z1329 u25 25),(R (R Z7167 u52 52) u116 116),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u108 Z2478 108),Z3489⟩,⟨⟨Z783,Z5387,Z783,Z783⟩,⟨Z1527,(R (R (R (R Z7475 u46 46) u52 52) u110 110) u116 116),Z1527,Z1527⟩,(R (R Z2803 u102 102) u117 117),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4778 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1012 u52 52),Z6824,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1788 u39 39),Z7733,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u57 Z3117 57)⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z4887 u8 8) u72 72),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u21 Z1161 21),(R (R Z7022 u46 46) u110 110),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u108 Z2252 108),Z3313⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z5165,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R u91 Z1381 91),(R (R Z7234 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2558,Z3539⟩,⟨⟨(R Z824 u72 72),Z5470,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1554 27),Z7522,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2863,Z3811⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4805 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1043 21),(R (R Z6871 u46 46) u110 110),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u108 Z1862 108),Z7761,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3193⟩,⟨⟨Z507,Z5067,Z507,Z507⟩,⟨Z1201,Z7087,Z1201,Z1201⟩,(R u108 Z2274 108),Z3352⟩,⟨⟨Z709,Z5185,Z709,Z709⟩,⟨(R u91 Z1424 91),Z7270,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2593 u116 116),Z3613⟩,⟨⟨Z887,Z5586,Z887,Z887⟩,⟨(R u91 Z1597 91),(R (R Z7554 u46 46) u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2900,Z3858⟩⟩,⟨⟨⟨Z182,(R (R Z4834 u8 8) u72 72),Z182,Z182⟩,⟨(R u21 Z1104 21),(R (R Z6940 u46 46) u110 110),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2028,(R (R Z7792 u52 52) u116 116),Z2028,Z2028⟩,(R Z3263 u123 123)⟩,⟨⟨Z560,Z5090,Z560,Z560⟩,⟨Z1232,Z7134,Z1232,Z1232⟩,Z2401,Z3415⟩,⟨⟨(R u13 Z738 13),Z5282,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1501,Z7426,Z1501,Z1501⟩,(R u37 (R u21 Z2719 21) 37),Z3670⟩,⟨⟨Z927,Z5732,Z927,Z927⟩,⟨Z1640,Z7652,Z1640,Z1640⟩,(R u121 Z2942 121),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3995 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z933,Z5811,Z933,Z933⟩,⟨Z1647,Z7658,Z1647,Z1647⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z190 u72 72),(R (R Z4843 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1109,Z6951,Z1109,Z1109⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7806 u46 46) u110 110),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3268⟩,⟨⟨Z579,Z5098,Z579,Z579⟩,⟨Z1242,Z7143,Z1242,Z1242⟩,Z2435,Z3441⟩,⟨⟨Z758,Z5312,Z758,Z758⟩,⟨Z1507,(R (R Z7438 u46 46) u110 110),Z1507,Z1507⟩,Z2768,Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4761 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z982 91),(R (R Z6725 u46 46) u110 110),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1726,(R (R Z7693 u52 52) u116 116),Z1726,Z1726⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4865 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1141,Z6996,Z1141,Z1141⟩,⟨(R (R Z2143 u44 44) u46 46),(R (R Z7842 u46 46) u110 110),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,Z3295⟩,⟨⟨(R u108 Z609 108),Z5134,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1350,(R (R Z7198 u52 52) u116 116),Z1350,Z1350⟩,Z2488,Z3509⟩,⟨⟨(R Z798 u8 8),Z5432,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1539,(R (R Z7483 u52 52) u116 116),Z1539,Z1539⟩,Z2813,Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4785 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1021,Z6843,Z1021,Z1021⟩,⟨Z1822,Z7739,Z1822,Z1822⟩,(R u121 Z3144 121)⟩,⟨⟨Z469,(R (R Z4898 u8 8) u72 72),Z469,Z469⟩,⟨Z1173,(R (R Z7027 u52 52) u116 116),Z1173,Z1173⟩,(R u108 Z2259 108),Z3319⟩,⟨⟨(R u13 Z672 13),Z5172,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R u27 Z1395 27),Z7249,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2573,Z3564⟩,⟨⟨Z830,Z5487,Z830,Z830⟩,⟨(R u27 Z1566 27),Z7528,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2874,Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4811 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z6880 u52 52) u116 116),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z7772 u52 52) u116 116),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,(R Z3210 u110 110)⟩,⟨⟨(R u27 Z515 27),Z5073,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1210,Z7110,Z1210,Z1210⟩,(R u37 (R u13 Z2294 13) 37),Z3375⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z5191,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨(R u91 Z1429 91),(R (R Z7282 u46 46) u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2618 u52 52) u59 59),Z3635⟩,⟨⟨Z906,Z5677,Z906,Z906⟩,⟨Z1614,(R (R Z7562 u52 52) u116 116),Z1614,Z1614⟩,(R Z2908 u116 116),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4745 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z938 27),Z5847,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1651,Z7665,Z1651,Z1651⟩,(R u57 Z2953 57)⟩,⟨⟨Z247,(R (R Z4847 u8 8) u72 72),Z247,Z247⟩,⟨Z1114,Z6972,Z1114,Z1114⟩,⟨(R u57 Z2070 57),(R (R Z7812 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3272⟩,⟨⟨(R Z591 u44 44),Z5103,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1250 u72 72),Z7150,(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2455,Z3447⟩,⟨⟨(R Z772 u77 77),Z5331,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1511,(R (R Z7449 u52 52) u116 116),Z1511,Z1511⟩,(R Z2778 u38 38),Z3715⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4765 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z995,(R (R Z6758 u46 46) u110 110),Z995,Z995⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R (R (R Z7719 u46 46) u52 52) u110 110) u116 116),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u103 Z346 103),(R (R Z4872 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1148,(R (R Z7003 u46 46) u110 110),Z1148,Z1148⟩,⟨(R u108 Z2158 108),Z7848,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3303⟩,⟨⟨(R u13 Z619 13),Z5153,(R u13 Z619 13),(R u13 Z619 13)⟩,⟨(R Z1356 u89 89),Z7204,(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u121 Z2516 121),Z3517⟩,⟨⟨Z804,Z5445,Z804,Z804⟩,⟨Z1546,Z7504,Z1546,Z1546⟩,(R Z2830 u39 39),Z3784⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4797 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1032,(R (R Z6852 u52 52) u116 116),Z1032,Z1032⟩,⟨Z1848,Z7746,Z1848,Z1848⟩,(R Z3179 u46 46)⟩,⟨⟨Z481,(R (R Z4902 u8 8) u72 72),Z481,Z481⟩,⟨Z1183,(R (R Z7033 u52 52) u116 116),Z1183,Z1183⟩,(R u108 Z2263 108),Z3326⟩,⟨⟨(R u13 Z677 13),Z5177,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u27 Z1401 27),(R (R Z7259 u46 46) u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2585,Z3575⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5498,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1584 91),(R (R Z7540 u46 46) u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2884 u52 52),Z3829⟩⟩,⟨⟨⟨Z141,(R (R Z4816 u8 8) u72 72),Z141,Z141⟩,⟨(R u21 Z1097 21),Z6902,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R (R (R Z7783 u46 46) u52 52) u110 110) u116 116),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,(R Z3234 u59 59)⟩,⟨⟨(R u27 Z531 27),Z5081,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1223,(R (R Z7122 u46 46) u110 110),Z1223,Z1223⟩,Z2385,Z3382⟩,⟨⟨Z724,Z5206,Z724,Z724⟩,⟨(R u21 (R u13 Z1455 13) 21),(R (R Z7287 u52 52) u116 116),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,(R (R Z2644 u116 116) u123 123),Z3644⟩,⟨⟨Z914,Z5700,Z914,Z914⟩,⟨Z1623,Z7640,Z1623,Z1623⟩,(R u57 Z2923 57),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4753 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z5858,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1655,(R (R Z7676 u46 46) u110 110),Z1655,Z1655⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4855 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1133,(R (R Z6978 u52 52) u116 116),Z1133,Z1133⟩,⟨(R u121 Z2100 121),(R (R Z7834 u46 46) u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3277⟩,⟨⟨(R u108 Z598 108),Z5109,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1307,(R (R Z7161 u46 46) u110 110),Z1307,Z1307⟩,(R u108 Z2467 108),Z3472⟩,⟨⟨Z777,Z5361,Z777,Z777⟩,⟨Z1524,(R (R Z7462 u46 46) u110 110),Z1524,Z1524⟩,(R (R Z2800 u102 102) u117 117),Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4769 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1006,(R (R Z6800 u46 46) u110 110),Z1006,Z1006⟩,⟨Z1765,(R (R Z7727 u52 52) u116 116),Z1765,Z1765⟩,(R u57 Z3106 57)⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R (R Z4883 u8 8) u72 72),(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u21 Z1152 21),(R (R Z7012 u52 52) u116 116),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u108 Z2201 108),Z3310⟩,⟨⟨(R u13 Z634 13),Z5161,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7230,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2547,Z3524⟩,⟨⟨Z815,Z5462,Z815,Z815⟩,⟨Z1550,(R (R Z7516 u46 46) u110 110),Z1550,Z1550⟩,Z2859,Z3791⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4802 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1039 u116 116),(R (R Z6859 u52 52) u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u108 Z1855 108),(R (R Z7757 u46 46) u110 110),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z3183 u46 46)⟩,⟨⟨Z499,Z5061,Z499,Z499⟩,⟨(R Z1198 u85 85),(R (R Z7078 u52 52) u116 116),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u108 Z2269 108),Z3339⟩,⟨⟨Z685,Z5182,Z685,Z685⟩,⟨(R u91 Z1421 91),Z7267,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2590 u116 116),Z3599⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5545,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1591 91),Z7544,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2894,Z3839⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4827 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1101 21),Z6912,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u103 (R u101 Z2000 101) 103),Z7788,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,(R Z3259 u123 123)⟩,⟨⟨(R u91 Z555 91),Z5086,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1228,(R (R Z7131 u46 46) u110 110),Z1228,Z1228⟩,Z2392,Z3388⟩,⟨⟨Z729,Z5221,Z729,Z729⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R Z7405 u46 46) u110 110),(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,(R u37 Z2712 37),Z3663⟩,⟨⟨Z923,Z5705,Z923,Z923⟩,⟨Z1631,Z7647,Z1631,Z1631⟩,(R u121 Z2932 121),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4757 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z973 91),Z5870,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7683 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4861 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1137,(R (R Z6988 u52 52) u116 116),Z1137,Z1137⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R (R (R Z7838 u46 46) u52 52) u110 110) u116 116),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,Z3282⟩,⟨⟨(R u108 Z604 108),Z5128,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1330 u25 25),(R (R Z7168 u52 52) u116 116),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u108 Z2479 108),Z3491⟩,⟨⟨Z784,Z5388,Z784,Z784⟩,⟨Z1530,(R (R Z7476 u46 46) u110 110),Z1530,Z1530⟩,(R (R Z2804 u102 102) u117 117),Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4780 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1013 u52 52),(R (R Z6825 u52 52) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1811,(R (R Z7735 u46 46) u110 110),Z1811,Z1811⟩,(R u57 Z3118 57)⟩,⟨⟨Z459,(R (R Z4888 u8 8) u72 72),Z459,Z459⟩,⟨(R u21 Z1162 21),(R (R (R (R Z7023 u46 46) u52 52) u110 110) u116 116),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u108 Z2253 108),Z3314⟩,⟨⟨(R u13 (R Z642 u5 5) 13),Z5168,(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨(R u91 Z1387 91),Z7235,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2560,Z3545⟩,⟨⟨(R Z825 u72 72),Z5472,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1558 27),Z7523,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2867,Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4806 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1044 21),(R (R Z6872 u46 46) u110 110),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1867 u116 116),(R (R Z7763 u52 52) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3199⟩,⟨⟨Z508,Z5069,Z508,Z508⟩,⟨Z1202,(R (R Z7089 u46 46) u110 110),Z1202,Z1202⟩,(R u108 Z2275 108),Z3353⟩,⟨⟨Z711,Z5187,Z711,Z711⟩,⟨(R u91 Z1425 91),(R (R Z7278 u46 46) u110 110),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2594,Z3616⟩,⟨⟨Z890,Z5639,Z890,Z890⟩,⟨(R u91 Z1598 91),(R (R Z7555 u46 46) u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2901,Z3859⟩⟩,⟨⟨⟨Z183,(R (R Z4836 u8 8) u72 72),Z183,Z183⟩,⟨(R u21 Z1105 21),(R (R Z6942 u52 52) u116 116),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2032 u38 38) u39 39),(R (R Z7793 u52 52) u116 116),(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,Z3264⟩,⟨⟨Z565,Z5092,Z565,Z565⟩,⟨Z1234,Z7135,Z1234,Z1234⟩,(R Z2404 u39 39),Z3420⟩,⟨⟨(R u13 Z739 13),Z5283,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1502,(R (R Z7428 u46 46) u110 110),Z1502,Z1502⟩,(R u37 (R u21 Z2720 21) 37),Z3689⟩,⟨⟨Z929,Z5734,Z929,Z929⟩,⟨Z1641,(R (R Z7654 u46 46) u110 110),Z1641,Z1641⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23989 ok23989)
