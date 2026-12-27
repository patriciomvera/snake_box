import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s23100 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297969755648862617644) (lf 57349) (lf 57349)) (node (lf 7315234829) (lf 8781370831999322030092) (lf 7315234829) (lf 7315234829)) (lf 105181121517887267174711324) (lf 140754603163894)) (node (node (lf 1812127763) (lf 9150620998433449492552) (lf 1812127763) (lf 1812127763)) (node (lf 1515687) (lf 8781713109969049321492) (lf 1515687) (lf 1515687)) (lf 1099008066820260004) (lf 3162411)) (node (node (lf 33537319477275) (lf 1112485875721568288) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808193998979228) (lf 9445669804630327558180) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 132507192090855) (lf 1080949679992627228)) (node (node (lf 15235063971) (lf 8117288043145546956808) (lf 15235063971) (lf 15235063971)) (lf 7449747535) (lf 16712114357) (lf 8264979100320919928860))) (node (node (node (lf 872488965) (lf 8855446056262632734764) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 7674692288364302270476) (lf 130304007577741) (lf 130304007577741)) (lf 1135030266232471708) (lf 70926889525345)) (node (node (lf 117108525670547) (lf 8855473108646722584676) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526425) (lf 9445579727140221845530) (lf 12953526425) (lf 12953526425)) (lf 8121098341) (lf 3260747)) (node (node (lf 51131384569877) (lf 1153024870713393212) (lf 51131384569877) (lf 51131384569877)) (node (lf 141300197695649) (lf 8707854091473201627184) (lf 141300197695649) (lf 141300197695649)) (lf 70926084202577) (lf 7379454317788934766616)) (node (node (lf 95119098552453) (lf 9445525674049088651272) (lf 95119098552453) (lf 95119098552453)) (lf 14430134419) (lf 140754200477940) (lf 6862963506918730334248))) (node (node (node (lf 1543577607) (lf 9298023803242437673012) (lf 1543577607) (lf 1543577607)) (node (lf 4362477613) (lf 8781641047976964751372) (lf 4362477613) (lf 4362477613)) (lf 70925010313305) (lf 9482770506746634698944)) (node (node (lf 1761431) (lf 806241099449761800) (lf 1761431) (lf 1761431)) (node (lf 35738222026805) (lf 7674638256163890004000) (lf 35738222026805) (lf 35738222026805)) (lf 909419) (lf 3244383)) (node (node (lf 121506840682637) (lf 6936606350433440595976) (lf 121506840682637) (lf 121506840682637)) (node (lf 1753288) (lf 1062963868517204048) (lf 1753288) (lf 1753288)) (lf 141303419363537) (lf 8855301930079440338968)) (node (node (lf 22542605918217) (lf 8707854069482969071624) (lf 22542605918217) (lf 22542605918217)) (lf 135254360342678) (lf 2072701) (lf 8265006128515753967656))) (node (node (node (lf 10470137988) (lf 9372026955618059157562) (lf 10470137988) (lf 10470137988)) (node (lf 33538661720085) (lf 6936768486617095995412) (lf 33538661720085) (lf 33538661720085)) (lf 1153045214430625952) (lf 3227925)) (node (node (lf 828750302635262088) (lf 936847138179645452) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723570810925) (lf 1153009474127724576) (lf 68723570810925) (lf 68723570810925)) (lf 139104396091627) (lf 3285391)) (node (node (lf 4362346521) (lf 8781316786604770230280) (lf 4362346521) (lf 4362346521)) (lf 876621) (lf 2007251) (lf 9372026936926361485336)) (node (node (lf 828759099802173576) (lf 5903651734897633214476) (lf 828759099802173576) (lf 828759099802173576)) (lf 761947) (lf 139104664527069) (lf 9150593959243499175976)))) (node (node (node (node (lf 155655) (lf 9297996777246626889772) (lf 155655) (lf 155655)) (node (lf 33538393350157) (lf 738667310608580620) (lf 33538393350157) (lf 33538393350157)) (lf 123709890977949) (lf 70927023841401)) (node (node (lf 14161240211) (lf 8265105231896812109908) (lf 14161240211) (lf 14161240211)) (node (lf 1466519) (lf 8117288053041151606810) (lf 1466519) (lf 1466519)) (lf 16040911075) (lf 3309867)) (node (node (lf 51129237069845) (lf 936847139790258212) (lf 51129237069845) (lf 51129237069845)) (node (lf 70922862567473) (lf 846773492874969136) (lf 70922862567473) (lf 70922862567473)) (lf 16040943847) (lf 1080966172667043898)) (node (node (lf 55528894308389) (lf 6936714436824497684488) (lf 55528894308389) (lf 55528894308389)) (lf 7583965257) (lf 16443547861) (lf 9298023790048298139676))) (node (node (node (lf 2483134469) (lf 9150666019036560490540) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884109) (lf 8781496932788888633356) (lf 130304812884109) (lf 130304812884109)) (lf 1843297) (lf 70926621089857)) (node (node (lf 99516071190661) (lf 9150666050922397696102) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622809) (lf 8781587012478017601562) (lf 16711622809) (lf 16711622809)) (lf 8120999977) (lf 3211601)) (node (node (lf 103914654638235) (lf 1112510068198965328) (lf 103914654638235) (lf 103914654638235)) (node (lf 1153027620096901280) (lf 936852082492309564) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 7584194609) (lf 8855193843688383250456)) (node (node (lf 125906229436549) (lf 8707709954294892953608) (lf 125906229436549) (lf 125906229436549)) (lf 51132995624981) (lf 140754200477880) (lf 8855211866882985787432))) (node (node (node (lf 22541666164743) (lf 8855446060660679245876) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879686313) (lf 5903651739295679725588) (lf 11879686313) (lf 11879686313)) (lf 70925010313249) (lf 3227907)) (node (node (lf 48929945329673) (lf 1112503466297262088) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064504365) (lf 9445525687243228184608) (lf 33539064504365) (lf 33539064504365)) (lf 16846266603) (lf 3342687)) (node (node (lf 121508719730837) (lf 8707493781512778776584) (lf 121508719730837) (lf 121508719730837)) (node (lf 1646665) (lf 8781641085360360095824) (lf 1646665) (lf 1646665)) (lf 141303419347121) (lf 7896161310237346398232)) (node (node (lf 3288670217) (lf 9445795890026731372552) (lf 3288670217) (lf 3288670217)) (lf 48934106603545) (lf 68726792364093) (lf 8486403086197690269736))) (node (node (node (lf 2214699017) (lf 9298167925027583557696) (lf 2214699017) (lf 2214699017)) (node (lf 103916265447573) (lf 8707655917696434176020) (lf 103916265447573) (lf 103916265447573)) (lf 15504007331) (lf 3162395)) (node (node (lf 1270064574820999186) (lf 990868891822161932) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 103916399599773) (lf 6936768495413189017636) (lf 103916399599773) (lf 103916399599773)) (lf 132507057823917) (lf 3391859)) (node (node (lf 12953329821) (lf 6936669400828223897608) (lf 12953329821) (lf 12953329821)) (lf 876611) (lf 2056419) (lf 8855193845887406506012)) (node (node (lf 163834346553388) (lf 693631314334793740) (lf 163834346553388) (lf 163834346553388)) (lf 16846135515) (lf 9445872513900345131196) (lf 8855464068462118993960)))) (node (node (node (node (lf 548883) (lf 9298023798844391161900) (lf 548883) (lf 548883)) (node (lf 59927477723173) (lf 9445471633052583362572) (lf 59927477723173) (lf 59927477723173)) (lf 139103322218709) (lf 70927023808609)) (node (node (lf 83417800140907063963435012) (lf 9150593984532266614870) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107986675349635222) (lf 6936768489915630878746) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 8121016421) (lf 3359031)) (node (node (lf 18143888187405) (lf 98418102566960) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 936845485422542896) (lf 106115557171377) (lf 106115557171377)) (lf 1974385) (lf 6346382606463792283672)) (node (node (lf 88255274414894044026257412) (lf 8707601867903835865096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 15034097864) (lf 2040055) (lf 8855464061865049227292))) (node (node (node (lf 11074084997) (lf 9372062976718496792620) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877965025420) (lf 8707800028486463782924) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 6510321697) (lf 141304358904033)) (node (node (lf 7822230220957885309074) (lf 9372081032898448162936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228341787) (lf 6493992592248802672672) (lf 4228341787) (lf 4228341787)) (lf 7583899689) (lf 3178845)) (node (node (lf 121506572230805) (lf 1112519963803762768) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369576581) (lf 9445669817824467091516) (lf 15369576581) (lf 15369576581)) (lf 8657969233) (lf 7822194189957278826520)) (node (node (lf 8412526037914533249156) (lf 8117504215927661133832) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 121510330785941) (lf 16980599019) (lf 7379508369780556333096))) (node (node (node (lf 92369178402948) (lf 9150666023434607001652) (lf 92369178402948) (lf 92369178402948)) (node (lf 106114751766697) (lf 8117261028144852451348) (lf 106114751766697) (lf 106114751766697)) (lf 141302345474257) (lf 3178765)) (node (node (lf 88520954912905) (lf 806225706555179020) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570860077) (lf 9445579730438756728864) (lf 68723570860077) (lf 68723570860077)) (lf 1941613) (lf 3178861)) (node (node (lf 8117414157133615939724) (lf 5903624711100845686792) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5973286921) (lf 9445804936808404729936) (lf 5973286921) (lf 5973286921)) (lf 1153054011731837104) (lf 8855401009271242670104)) (node (node (lf 101716705222821) (lf 6493920523659648335884) (lf 101716705222821) (lf 101716705222821)) (lf 66526963769429) (lf 139105067180253) (lf 7896161319033439420456))) (node (node (node (lf 5436088333) (lf 9372026958916594040896) (lf 5436088333) (lf 5436088333)) (node (lf 134702859460757) (lf 8707709960891962720276) (lf 134702859460757) (lf 134702859460757)) (lf 7315693605) (lf 3293467)) (node (node (lf 10537361555) (lf 806241100255068180) (lf 10537361555) (lf 10537361555)) (node (lf 106115557073053) (lf 846766895805202468) (lf 106115557073053) (lf 106115557073053)) (lf 1080994218402152620) (lf 3391869)) (node (node (lf 15101075617) (lf 8707556831907562078216) (lf 15101075617) (lf 15101075617)) (lf 1917146) (lf 1728691) (lf 7084324429206577840156)) (node (node (lf 4094042157) (lf 9445426597056309575692) (lf 4094042157) (lf 4094042157)) (lf 1126020867820241050) (lf 9445872510601273245884) (lf 9150666016837537234984)))) (node (node (node (node (lf 1335429) (lf 7896161321232462676012) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 8117360102938608271372) (lf 97318390243469) (lf 97318390243469)) (lf 1135030266232520916) (lf 70927023611969)) (node (node (lf 83418980840616371656237060) (lf 9372026976508780085344) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416622761) (lf 9445525683944693301274) (lf 12416622761) (lf 12416622761)) (lf 7584145449) (lf 3408193)) (node (node (lf 51129505521677) (lf 936852081955274803) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197728433) (lf 9445669811227397324848) (lf 141300197728433) (lf 141300197728433)) (lf 62129856946225) (lf 9371648634557661675544)) (node (node (lf 99517413499043) (lf 792708307113869320) (lf 99517413499043) (lf 99517413499043)) (lf 14430150867) (lf 2039929) (lf 9372026939125384740892))) (node (node (node (lf 1155205) (lf 8855274923874838855732) (lf 1155205) (lf 1155205)) (node (lf 1958065) (lf 1062926485121859596) (lf 1958065) (lf 1958065)) (lf 8657838161) (lf 141303419248833)) (node (node (lf 1253527) (lf 806229004821676040) (lf 1253527) (lf 1253527)) (node (lf 137451571470514) (lf 8117306070738196004896) (lf 137451571470514) (lf 137451571470514)) (lf 13282196226605658472488) (lf 3293533)) (node (node (lf 88521223348365) (lf 5682227753418909384712) (lf 88521223348365) (lf 88521223348365)) (node (lf 15302459524) (lf 9445723861019995635772) (lf 15302459524) (lf 15302459524)) (lf 111225898279995991998988336) (lf 9150359763266782461976)) (node (node (lf 15503532199) (lf 990866690986934280) (lf 15503532199) (lf 15503532199)) (lf 134705007206549) (lf 17114816731) (lf 7084387486198430908456))) (node (node (node (lf 1155085) (lf 9298023806540972556346) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 7674566191972782178324) (lf 1532083) (lf 1532083)) (lf 140752589652176) (lf 3293453)) (node (node (lf 720660063086346376) (lf 806234502648332300) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738221912093) (lf 8781587015776552484896) (lf 35738221912093) (lf 35738221912093)) (lf 110016824881924623630434348) (lf 3309933)) (node (node (lf 1319063) (lf 7674512142180183867400) (lf 1319063) (lf 1319063)) (lf 14027399305) (lf 1153054011597390000) (lf 9150593950447406153752)) (node (node (lf 6789194545579406164104) (lf 8117234002149041668108) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 103971162662587912732344344) (lf 141304224719037) (lf 8855401018067335692328))) (node (node (node (lf 5436219401) (lf 8855446071655795523656) (lf 5436219401) (lf 5436219401)) (node (lf 9002839869819446395028) (lf 8707800032884510294036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16443613413) (lf 3227941)) (node (node (lf 981886983818403986) (lf 1112477079225761818) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9298023808194401697964) (lf 936838888352776228) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1957999) (lf 3277185)) (node (node (lf 1008911880453062808) (lf 6493974564656153624584) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 7315628109) (lf 7852433461) (lf 7084360458003596869660)) (node (node (lf 3020201997) (lf 7674566187574735667212) (lf 3020201997) (lf 3020201997)) (lf 105181121531399715726983244) (lf 8523735103) (lf 9372080988917983051816))))) (node (node (node (node (node (lf 155653) (lf 7084387488397454164012) (lf 155653) (lf 155653)) (node (lf 33538393350181) (lf 9445453618654073847820) (lf 33538393350181) (lf 33538393350181)) (lf 105181121531399715324264476) (lf 140754603131118)) (node (node (lf 10134659219) (lf 9150666034429723279432) (lf 10134659219) (lf 10134659219)) (node (lf 1515671) (lf 6051252716781923729434) (lf 1515671) (lf 1515671)) (lf 1892455) (lf 3195179)) (node (node (lf 51129505521691) (lf 936847139521822752) (lf 51129505521691) (lf 51129505521691)) (node (lf 8523358271) (lf 1153011673150980132) (lf 8523358271) (lf 8523358271)) (lf 140203907735787) (lf 1144008871808360492)) (node (node (lf 15235080355) (lf 8707583853505326350344) (lf 15235080355) (lf 15235080355)) (lf 909391) (lf 16980549861) (lf 9297996768450533867548))) (node (node (node (lf 1409359877) (lf 9150593961442522431532) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 846753701665669132) (lf 103915460010125) (lf 103915460010125)) (lf 12913288357932333449294) (lf 70926889525313)) (node (node (lf 117110136283283) (lf 9150621013826612281444) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711688377) (lf 936833390794637338) (lf 16711688377) (lf 16711688377)) (lf 7584129097) (lf 3293515)) (node (node (lf 51131384569869) (lf 1153057306910392380) (lf 51131384569869) (lf 51131384569869)) (node (lf 141300197630113) (lf 8781641067768174051376) (lf 141300197630113) (lf 141300197630113)) (lf 70926084202545) (lf 7822176175558769311768)) (node (node (lf 125905692598437) (lf 7674692286165279014920) (lf 125905692598437) (lf 125905692598437)) (lf 14698569875) (lf 1153058410315284664) (lf 7379472340983537303592))) (node (node (node (lf 2617319431) (lf 8855337974269622157364) (lf 2617319431) (lf 2617319431)) (node (lf 4362477609) (lf 8781713105571002810380) (lf 4362477609) (lf 4362477609)) (lf 53332555800609) (lf 9482770504547611443392)) (node (node (lf 1253401) (lf 1112485874110955528) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 792721501253402656) (lf 35738222026797) (lf 35738222026797)) (lf 876643) (lf 3277151)) (node (node (lf 121508719763613) (lf 7674476113383164837896) (lf 121508719763613) (lf 121508719763613)) (node (lf 1884360) (lf 1071971067906162768) (lf 1884360) (lf 1884360)) (lf 141303419363505) (lf 8265042148516679974936)) (node (node (lf 26940786647049) (lf 8781641045777941495816) (lf 26940786647049) (lf 26940786647049)) (lf 53332287348821) (lf 70926889492573) (lf 8412580081105698816040))) (node (node (node (lf 11543879812) (lf 8855337980866691924032) (lf 11543879812) (lf 11543879812)) (node (lf 93089501971846011145191444) (lf 7674638249566820237332) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15504023779) (lf 3277077)) (node (node (lf 1269787) (lf 1112503466565697548) (lf 1269787) (lf 1269787)) (node (lf 95507501207548606221221916) (lf 8707854082677108604960) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 139104127639781) (lf 3309935)) (node (node (lf 6509830169) (lf 5903651732698609958920) (lf 6509830169) (lf 6509830169)) (lf 745551) (lf 2007219) (lf 6346436651858344083484)) (node (node (lf 828759099802157192) (lf 6493947545257412608012) (lf 828759099802157192) (lf 828759099802157192)) (lf 6241869851) (lf 139104664527037) (lf 9298167911833444024360)))) (node (node (node (node (lf 286727) (lf 8265006130714777223212) (lf 286727) (lf 286727)) (node (lf 59927477755949) (lf 8117306059743079727116) (lf 59927477755949) (lf 59927477755949)) (lf 139103053766869) (lf 70927023841393)) (node (node (lf 7748434236364146507923) (lf 9150548947436481200212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1368215) (lf 8707583863400931000346) (lf 1368215) (lf 1368215)) (lf 16040911015) (lf 3326251)) (node (node (lf 33537051025421) (lf 846775148047990832) (lf 33537051025421) (lf 33537051025421)) (node (lf 70922862567457) (lf 8117414165925346115632) (lf 70922862567457) (lf 70922862567457)) (lf 17114718443) (lf 1080987063388209219)) (node (node (lf 88253503491431971867082756) (lf 7674584199774221926408) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7584096337) (lf 16443547829) (lf 9371810766343270563868))) (node (node (node (lf 2483200005) (lf 9298239971626505338924) (lf 2483200005) (lf 2483200005)) (node (lf 846773498580074636) (lf 9445579719443640451084) (lf 846773498580074636) (lf 846773498580074636)) (lf 6510321753) (lf 70926620958785)) (node (node (lf 117110136316053) (lf 9298276037806919712880) (lf 117110136316053) (lf 117110136316053)) (node (lf 9150449853405299277976) (lf 9445669799132769419290) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6778593321) (lf 3260753)) (node (node (lf 121506840682651) (lf 1062963873282097232) (lf 121506840682651) (lf 121506840682651)) (node (lf 1153027620096835744) (lf 8117504244514963456060) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 70926084186193) (lf 9297915701458217795608)) (node (node (lf 6641602578041397330052) (lf 8781496930589865377800) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 51133264076821) (lf 8523849851) (lf 9150359772062875484200))) (node (node (node (lf 2751668233) (lf 9150593965840568942644) (lf 2751668233) (lf 2751668233)) (node (lf 12953460909) (lf 6493947549655459119124) (lf 12953460909) (lf 12953460909)) (lf 70925010280529) (lf 3318163)) (node (node (lf 48930482233353) (lf 990890333439754248) (lf 48930482233353) (lf 48930482233353)) (node (lf 33539064504349) (lf 7674692299359418548256) (lf 33539064504349) (lf 33539064504349)) (lf 16040943843) (lf 3178857)) (node (node (lf 121508719730829) (lf 8781280757807751200776) (lf 121508719730829) (lf 121508719730829)) (node (lf 5973352521) (lf 9445723872015111913552) (lf 5973352521) (lf 5973352521)) (lf 132507057660081) (lf 8265096191712208519192)) (node (node (lf 97318121824421) (lf 5682263784414951669772) (lf 97318121824421) (lf 97318121824421)) (lf 66526963769431) (lf 114852675792889672658419772) (lf 8855337967672552390696))) (node (node (node (lf 3288440841) (lf 9371954901322555981888) (lf 3288440841) (lf 3288440841)) (node (lf 101716973625493) (lf 9445525680646158417940) (lf 101716973625493) (lf 101716973625493)) (lf 15772442787) (lf 3195163)) (node (node (lf 1270064576834273307) (lf 1062947927746248716) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 139100906021037) (lf 7674638258362913259556) (lf 139100906021037) (lf 139100906021037)) (lf 139104396091565) (lf 3252619)) (node (node (lf 15100813469) (lf 7674539163777948139528) (lf 15100813469) (lf 15100813469)) (lf 876635) (lf 2056403) (lf 9150341751067296202780)) (node (node (lf 1342130966965354530) (lf 8117261023746805940236) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 14832853147) (lf 9445872513900345000124) (lf 9150611973642008690728)))) (node (node (node (node (lf 548899) (lf 9371810775139363586092) (lf 548899) (lf 548899)) (node (lf 59926403915789) (lf 6936768482219049484300) (lf 59926403915789) (lf 59926403915789)) (lf 123709890928797) (lf 70927023808577)) (node (node (lf 83418980732527781374738436) (lf 8855464099248444571744) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 7674638252865355120666) (lf 1515577) (lf 1515577)) (lf 6913040425) (lf 3408183)) (node (node (lf 33537319477269) (lf 1062947930162167856) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557171361) (lf 8117504237917893689392) (lf 106115557171361) (lf 106115557171361)) (lf 7584211053) (lf 6641530511643681980440)) (node (node (lf 88255274414894044227608580) (lf 8781388844198808289288) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 16107839688) (lf 2089207) (lf 9150611967044938924060))) (node (node (node (lf 1122437) (lf 9372080991117006307372) (lf 1122437) (lf 1122437)) (node (lf 1062952877763625100) (lf 8781587004781436207116) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6510288977) (lf 141304358772929)) (node (node (lf 7822230218758660702340) (lf 806221308240166920) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8254873627) (lf 6936714450018637217824) (lf 8254873627) (lf 8254873627)) (lf 8120770601) (lf 3195229)) (node (node (lf 103914386186381) (lf 140749501890648) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369674885) (lf 1062952873400926268) (lf 15369674885) (lf 15369674885)) (lf 8657969201) (lf 7895981166252251250712)) (node (node (lf 8412526040113556504708) (lf 8707800026287440527368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14295916693) (lf 16980599003) (lf 8264952085320225423400))) (node (node (node (lf 109961364447364) (lf 9298239976024551850036) (lf 109961364447364) (lf 109961364447364)) (node (lf 1080969475564863656) (lf 6051252713483388846100) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 123709890896033) (lf 3195149)) (node (node (lf 101715631349909) (lf 806229005090111500) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738221977645) (lf 936836689329520672) (lf 35738221977645) (lf 35738221977645)) (lf 110016824881924623630630988) (lf 3195245)) (node (node (lf 8117414155484147122316) (lf 6051198663690790535176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1712329) (lf 1153042459476590680) (lf 1712329) (lf 1712329)) (lf 1085498367919390896) (lf 9150548914451132366872)) (node (node (lf 97318121808009) (lf 6936642381429482881036) (lf 97318121808009) (lf 97318121808009)) (lf 53332287332377) (lf 139105067180221) (lf 8265096200508301541416))) (node (node (node (lf 5436219405) (lf 9298276011418640646208) (lf 5436219405) (lf 5436219405)) (node (lf 6936804533563976614036) (lf 9445579723841686962196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15906676963) (lf 3326235)) (node (node (lf 12550643867) (lf 936847138716516372) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472877) (lf 8707709969688055742500) (lf 139101174472877) (lf 139101174472877)) (lf 1135039063399415980) (lf 3416479)) (node (node (lf 106113677893785) (lf 8781343808202534502408) (lf 106113677893785) (lf 106113677893785)) (lf 6241787981) (lf 9224480056518695862450) (lf 8264916049926136627228)) (node (node (lf 3288702989) (lf 6051252709085342334988) (lf 3288702989) (lf 3288702989)) (lf 1810525) (lf 2089087) (lf 9298239969427482083368)))) (node (node (node (node (lf 1335443) (lf 8265096202707324796972) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 8707655913298387664908) (lf 130304007577765) (lf 130304007577765)) (lf 1008927827197329564) (lf 70926889590897)) (node (node (lf 86321931657363) (lf 9298276029010826690656) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622745) (lf 7674692296060883664922) (lf 12416622745) (lf 12416622745)) (lf 8121016393) (lf 3162443)) (node (node (lf 51131384602653) (lf 936852088599216188) (lf 51131384602653) (lf 51131384602653)) (node (lf 141300197728417) (lf 990888681219489840) (lf 141300197728417) (lf 141300197728417)) (lf 8657969263) (lf 6641584554839210524696)) (node (node (lf 125905692565667) (lf 8117360100739585015816) (lf 125905692565667) (lf 125905692565667)) (lf 14698586323) (lf 8121131097) (lf 9298275991627431346204))) (node (node (node (lf 11074183301) (lf 9297996781644673400884) (lf 11074183301) (lf 11074183301)) (node (lf 1958055) (lf 1071933684510818316) (lf 1958055) (lf 1958055)) (lf 6510223393) (lf 9482770506747171700960)) (node (node (lf 14429659287) (lf 1112473779482869768) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450842) (lf 8707601881097975398432) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1925227) (lf 3342685)) (node (node (lf 103914654638229) (lf 5903588682303826657288) (lf 103914654638229) (lf 103914654638229)) (node (lf 125358554284164) (lf 9445795918614033694780) (lf 125358554284164) (lf 125358554284164)) (lf 141303419363565) (lf 8855247886883911794712)) (node (node (lf 1368227) (lf 1062924286098604040) (lf 1368227) (lf 1368227)) (lf 16443416725) (lf 17114816699) (lf 7379535391378320605224))) (node (node (node (lf 3020136461) (lf 8855337977568157040698) (lf 3020136461) (lf 3020136461)) (node (lf 1466531) (lf 8117288049742616723476) (lf 1466531) (lf 1466531)) (lf 123709823778976) (lf 3326221)) (node (node (lf 828750302635278484) (lf 806241099718197260) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723839311917) (lf 9445669802431304302624) (lf 68723839311917) (lf 68723839311917)) (lf 110016824868412175078228012) (lf 3342701)) (node (node (lf 1269911) (lf 666607517547266056) (lf 1269911) (lf 1269911)) (lf 647245) (lf 111830139851395718072385586) (lf 9371954879332323426328)) (node (node (lf 828759099802173604) (lf 8707529812508821061644) (lf 828759099802173604) (lf 828759099802173604)) (lf 103972048137830297584074776) (lf 141304224653533) (lf 9150548923247225389096))) (node (node (node (lf 5436219425) (lf 8855464086054305038408) (lf 5436219425) (lf 5436219425)) (node (lf 9002857884217955877012) (lf 8781587009179482718228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 134706081079461) (lf 3260709)) (node (node (lf 1286173) (lf 806241100657721370) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401697948) (lf 8117504231320823922724) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 110621361578709332567834702) (lf 1008889885857701912)) (node (node (lf 1335331) (lf 6936696422425988169736) (lf 1335331) (lf 1335331)) (lf 6241755149) (lf 16980582645) (lf 8855247889082935050268)) (node (node (lf 7315234853) (lf 720652912099065868) (lf 7315234853) (lf 7315234853)) (lf 105180088500219139439820828) (lf 115457138711704186634747966) (lf 6862999537914772619308))))) (node (node (node (node (node (lf 286725) (lf 8264979109117012951084) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 6493992581253686394892) (lf 26941055082509) (lf 26941055082509)) (lf 123709890978005) (lf 140204511772910)) (node (node (lf 10403094675) (lf 9298239987019668127816) (lf 10403094675) (lf 10403094675)) (node (lf 2023609) (lf 6493974574551758274586) (lf 2023609) (lf 2023609)) (lf 7449927779) (lf 3244331)) (node (node (lf 15944730714125) (lf 1112503467907874848) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 8781713118765142343716) (lf 1581121) (lf 1581121)) (lf 16175194347) (lf 837768491234181172)) (node (node (lf 1017911383462019235) (lf 8781370829800298774536) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1712209) (lf 16980549845) (lf 8265006121918684200988))) (node (node (node (lf 2483101701) (lf 9371954890327439704108) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 8117414146134136815628) (lf 130304812884133) (lf 130304812884133)) (lf 1576312652178309198) (lf 70926889394241)) (node (node (lf 86321931657349) (lf 9150666049822886068324) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416524441) (lf 8117504225823265783834) (lf 12416524441) (lf 12416524441)) (lf 7584129065) (lf 3342667)) (node (node (lf 88521223397525) (lf 114361222496336) (lf 88521223397525) (lf 88521223397525)) (node (lf 869298094524989600) (lf 9445723854422925869104) (lf 869298094524989600) (lf 869298094524989600)) (lf 8657969261) (lf 7895963151853741735960)) (node (node (lf 125905424130181) (lf 846751502642413576) (lf 125905424130181) (lf 125905424130181)) (lf 981902380739747986) (lf 1153058410315284664) (lf 7822194198753371848744))) (node (node (node (lf 1122313) (lf 8855392017465150701620) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 9445795892225754628108) (lf 7583703081) (lf 7583703081)) (lf 70925010313297) (lf 9482761497348356702400)) (node (node (lf 18143619751945) (lf 846775145363636232) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738222026781) (lf 8117360113933724549152) (lf 35738222026781) (lf 35738222026781)) (lf 16040960235) (lf 3293535)) (node (node (lf 103914386137229) (lf 630578720528236552) (lf 103914386137229) (lf 103914386137229)) (node (lf 15436792008) (lf 1153035862406791248) (lf 15436792008) (lf 15436792008)) (lf 132507191877809) (lf 8486403077401597247512)) (node (node (lf 3288670245) (lf 9445723832432693313544) (lf 3288670245) (lf 3288670245)) (lf 48934106603593) (lf 70926889492541) (lf 8855301938875533361192))) (node (node (node (lf 11544002701) (lf 8855446067257749012544) (lf 11544002701) (lf 11544002701)) (node (lf 93091568025198314593337364) (lf 792714904183635988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15369789603) (lf 3293461)) (node (node (lf 50031738724379) (lf 990868890009886732) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399665325) (lf 9445723845626832846880) (lf 103916399665325) (lf 103916399665325)) (lf 130307900350637) (lf 3342703)) (node (node (lf 10625756967207516209176) (lf 6051225685288554807304) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 876623) (lf 2023651) (lf 7084306414808068325404)) (node (node (lf 163831125213218) (lf 6936669403027247153164) (lf 163831125213218) (lf 163831125213218)) (lf 745499) (lf 139104127525053) (lf 9371954888128416448552)))) (node (node (node (node (lf 548871) (lf 8855301941074556616748) (lf 548871) (lf 548871)) (node (lf 59926672416781) (lf 8707601870102859120652) (lf 59926672416781) (lf 59926672416781)) (lf 121510733455517) (lf 70927023841345)) (node (node (lf 1220629) (lf 8855446078252865290324) (lf 1220629) (lf 1220629)) (node (lf 2023591) (lf 8781370839695903424538) (lf 2023591) (lf 2023591)) (lf 1108016365720846502) (lf 3375413)) (node (node (lf 51129237069837) (lf 936847140595564592) (lf 51129237069837) (lf 51129237069837)) (node (lf 70922862469153) (lf 8707709976285125509168) (lf 70922862469153) (lf 70922862469153)) (lf 17114718439) (lf 1117024657037197379)) (node (node (lf 88255274414894044227608610) (lf 738665111585325064) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 101553901350691461298487368) (lf 16443416757) (lf 8855446047466539712540))) (node (node (node (lf 9463472261) (lf 9372026947921477763116) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877965025444) (lf 936825694213242892) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 6510321745) (lf 70926084087873)) (node (node (lf 6641530511650192507012) (lf 9372063014101892137072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1531963) (lf 1153006175592841242) (lf 1531963) (lf 1531963)) (lf 8121098313) (lf 3293521)) (node (node (lf 86322065875085) (lf 1112518864292118608) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369674953) (lf 8707800054874742849596) (lf 15369674953) (lf 15369674953)) (lf 70926084186161) (lf 9371702677753190219800)) (node (node (lf 8412526040113757855906) (lf 9445579717244617195528) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 64327403610133) (lf 8389615675) (lf 6862999535715749363752))) (node (node (node (lf 79791760605869319544422404) (lf 9298167918430513791028) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16174686381) (lf 6936669407425293664276) (lf 16174686381) (lf 16174686381)) (lf 53332287299617) (lf 3211529)) (node (node (lf 88520954929301) (lf 1062947927477813256) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723570860085) (lf 8117414157129253093408) (lf 68723570860085) (lf 68723570860085)) (lf 16846282987) (lf 3228009)) (node (node (lf 6936696433977169445004) (lf 9445363544462503018504) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 48933703852041) (lf 8781713142954398154832) (lf 48933703852041) (lf 48933703852041)) (lf 141303419117745) (lf 9150539907251877609496)) (node (node (lf 92919941079177) (lf 5903624713299868942348) (lf 92919941079177) (lf 92919941079177)) (lf 53332287348761) (lf 114852675792889672658288700) (lf 9150485872852442087464))) (node (node (node (lf 5435924489) (lf 9150666030031676768320) (lf 5435924489) (lf 5435924489)) (node (lf 134702591025301) (lf 7674692292762348781588) (lf 134702591025301) (lf 134702591025301)) (lf 1053968771944571042) (lf 3244315)) (node (node (lf 10404369013426366930962) (lf 1071955127001006092) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557138605) (lf 8117360116132747804708) (lf 106115557138605) (lf 106115557138605)) (lf 139104127590573) (lf 3187075)) (node (node (lf 12953329817) (lf 693629115311538184) (lf 12953329817) (lf 12953329817)) (lf 12175328519692063703106) (lf 1859795) (lf 6641602571436743295004)) (node (node (lf 1417261) (lf 8707556834106585333772) (lf 1417261) (lf 1417261)) (lf 14698569883) (lf 9445872513899808129212) (lf 8855473075661373751336)))) (node (node (node (node (lf 9518817198302440767492) (lf 8412616112101741101100) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 59927477723149) (lf 7674638245168773726220) (lf 59927477723149) (lf 59927477723149)) (lf 139103322218653) (lf 70927023743073)) (node (node (lf 83418980840616371656237074) (lf 9150666047623862812768) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362543157) (lf 8117360110635189665818) (lf 4362543157) (lf 4362543157)) (lf 8121098343) (lf 3178813)) (node (node (lf 51129505521685) (lf 1153019922709741616) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197728441) (lf 8707800048277673082928) (lf 141300197728441) (lf 141300197728441)) (lf 70926084202605) (lf 8264843990133075312664)) (node (node (lf 95119098552483) (lf 6936768480020026228744) (lf 95119098552483) (lf 95119098552483)) (lf 16107962577) (lf 2023655) (lf 9150666010240467468316))) (node (node (node (lf 10000375941) (lf 7084387492795500675124) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 9445669791436188024844) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8657838169) (lf 141304224751841)) (node (node (lf 7822230220957683957892) (lf 1112466082901360648) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 138001394393243) (lf 7674584212968361459744) (lf 138001394393243) (lf 138001394393243)) (lf 13282196226605658701896) (lf 3244381)) (node (node (lf 121506572230797) (lf 140754065293400) (lf 121506572230797) (lf 121506572230797)) (node (lf 15302557896) (lf 1153024867290513468) (lf 15302557896) (lf 15302557896)) (lf 7583965233) (lf 8264916047727113371672)) (node (node (lf 8412526040113757855876) (lf 8781587002582412951560) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 16443482325) (lf 16980598971) (lf 8412526037910170271784))) (node (node (node (lf 109962438189188) (lf 9372026952319524274228) (lf 109962438189188) (lf 109962438189188)) (node (lf 434227) (lf 6493974571253223391252) (lf 434227) (lf 434227)) (lf 141302345474209) (lf 3244301)) (node (node (lf 101715094446217) (lf 806232303625043980) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738221977629) (lf 8117504229121800667168) (lf 35738221977629) (lf 35738221977629)) (lf 110016824881924623630630956) (lf 3244397)) (node (node (lf 8117414157133615890572) (lf 6493920521460625080328) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1646729) (lf 1153051255569743960) (lf 1646729) (lf 1646729)) (lf 9445818464107209818288) (lf 8412724187497681911832)) (node (node (lf 101716168319113) (lf 7674512144379207122956) (lf 101716168319113) (lf 101716168319113)) (lf 66526426865689) (lf 139105067049149) (lf 9150539916047970631720))) (node (node (node (lf 3288604681) (lf 9372062987713613070400) (lf 3288604681) (lf 3288604681)) (node (lf 9002857885867424759972) (lf 936830092259754004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 130307497681061) (lf 3277089)) (node (node (lf 14698127515) (lf 1112503467102568468) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472861) (lf 8781496945983028166692) (lf 139101174472861) (lf 139101174472861)) (lf 1135037413930598572) (lf 3383707)) (node (node (lf 123708011454621) (lf 9445426594857286320136) (lf 123708011454621) (lf 123708011454621)) (lf 7315529805) (lf 8389566517) (lf 8855211860285916020764)) (node (node (lf 7315267629) (lf 6493974566855176880140) (lf 7315267629) (lf 7315267629)) (lf 68725718605909) (lf 8658083951) (lf 9372026945722454507560)))) (node (node (node (node (lf 10872832132) (lf 9150539918246993887276) (lf 10872832132) (lf 10872832132)) (node (lf 103915728511117) (lf 8781442889593360089100) (lf 103915728511117) (lf 103915728511117)) (lf 1135030266232520860) (lf 70926889590881)) (node (node (lf 99516071190675) (lf 9372063005305799114848) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622837) (lf 8117414153830718210074) (lf 16711622837) (lf 16711622837)) (lf 8121016361) (lf 3195211)) (node (node (lf 33537050976269) (lf 936852084572684348) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115288670369) (lf 1062946276331159600) (lf 106115288670369) (lf 106115288670369)) (lf 7584211025) (lf 6862945483724127797272)) (node (node (lf 125906229436579) (lf 8707655911099364409352) (lf 125906229436579) (lf 125906229436579)) (lf 14295916691) (lf 8658034777) (lf 9372062967922403770396))) (node (node (node (lf 1220741) (lf 8265006135112823734324) (lf 1220741) (lf 1220741)) (node (lf 15973351590) (lf 1152998479011446796) (lf 15973351590) (lf 15973351590)) (lf 8657838113) (lf 9482770506747171700928)) (node (node (lf 1237139) (lf 806232303356608520) (lf 1237139) (lf 1237139)) (node (lf 137451504287898) (lf 8781388857392947822624) (lf 137451504287898) (lf 137451504287898)) (lf 7449976939) (lf 3162463)) (node (node (lf 121506840682645) (lf 6051162634893771505672) (lf 121506840682645) (lf 121506840682645)) (node (lf 15302557828) (lf 9445804925813288452156) (lf 15302557828) (lf 15302557828)) (lf 132507192107217) (lf 8264979098121896673304)) (node (node (lf 15503515811) (lf 1071931485487562760) (lf 15503515811) (lf 15503515811)) (lf 1098999269653364884) (lf 16846250171) (lf 8412553059507934543912))) (node (node (node (lf 9887797121271134789636) (lf 9298167921729048674362) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1466515) (lf 8707583860102396117012) (lf 1466515) (lf 1466515)) (lf 140752589652128) (lf 3178773)) (node (node (lf 828746454143238280) (lf 1112485874379390988) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311901) (lf 990879885126467616) (lf 68723839311901) (lf 68723839311901)) (lf 110016824881924623227781164) (lf 3211631)) (node (node (lf 10738679958) (lf 8117233999950018412552) (lf 10738679958) (lf 10738679958)) (lf 630851) (lf 2056437) (lf 9150666008041444212760)) (node (node (lf 792726454291169416) (lf 8781316788803793485836) (lf 792726454291169416) (lf 792726454291169416)) (lf 103972048137830297449857048) (lf 141304224653501) (lf 8412724196293774934056))) (node (node (node (lf 1204243) (lf 9150611991234194735176) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 1062930883168370708) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15906676901) (lf 3309861)) (node (node (lf 18143888236565) (lf 936847139119169562) (lf 18143888236565) (lf 18143888236565)) (node (lf 9298023808194401632412) (lf 8707800041680603316260) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 13503521126143666995278) (lf 774704902311346204)) (node (node (lf 303139) (lf 7674566185375712411656) (lf 303139) (lf 303139)) (lf 7315496973) (lf 16712114405) (lf 9297969746852769595420)) (node (node (lf 4094009357) (lf 8117288045344570212364) (lf 4094009357) (lf 4094009357)) (lf 105181121531399715726983196) (lf 1153061709118619886) (lf 7084360466799689891884))))) (node (node (node (node (node (lf 548869) (lf 8855274919476792344620) (lf 548869) (lf 548869)) (node (lf 59926672416805) (lf 7674584201973245181964) (lf 59926672416805) (lf 59926672416805)) (lf 139103322218715) (lf 2105473)) (node (node (lf 14161191059) (lf 9298276015816687157320) (lf 14161191059) (lf 14161191059)) (node (lf 1466535) (lf 7674566195271317061658) (lf 1466535) (lf 1466535)) (lf 7449927719) (lf 3260715)) (node (node (lf 33537051025429) (lf 806241101328810020) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221944865) (lf 7674692308155511570480) (lf 35738221944865) (lf 35738221944865)) (lf 16175194343) (lf 1008908577555374138)) (node (node (lf 1351717) (lf 6493992579054663139336) (lf 1351717) (lf 1351717)) (lf 6510223433) (lf 16980549813) (lf 8855301932278463594524))) (node (node (node (lf 1409392645) (lf 8855464070661142249516) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 8707709956493916209164) (lf 130303739076749) (lf 130303739076749)) (lf 1576329145255411790) (lf 70926621089889)) (node (node (lf 99516339658901) (lf 9372026978707803340900) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622825) (lf 8707800036183045177370) (lf 16711622825) (lf 16711622825)) (lf 8121000009) (lf 3178833)) (node (node (lf 88521223397517) (lf 135803645395024) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620096901296) (lf 8781713125362212110384) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7584194641) (lf 8264898033328603856920)) (node (node (lf 125906229502117) (lf 8117414143935113560072) (lf 125906229502117) (lf 125906229502117)) (lf 1744981) (lf 136905708437688) (lf 8412490009113151242280))) (node (node (node (lf 2751537159) (lf 8412724202890844700724) (lf 2751537159) (lf 2751537159)) (node (lf 7583834161) (lf 9445804899425009385484) (lf 7583834161) (lf 7583834161)) (lf 53332555735073) (lf 3187075)) (node (node (lf 48930482233365) (lf 936847137911209992) (lf 48930482233365) (lf 48930482233365)) (node (lf 68723839311931) (lf 8707655924293503942688) (lf 68723839311931) (lf 68723839311931)) (lf 15906726115) (lf 3318163)) (node (node (lf 121506572181645) (lf 8117197971152999383048) (lf 121506572181645) (lf 121506572181645)) (node (lf 1884374) (lf 8707854109065387671632) (lf 1884374) (lf 1884374)) (lf 141303419347153) (lf 9150485864056349065240)) (node (node (lf 2751766537) (lf 8781713103371979554824) (lf 2751766537) (lf 2751766537)) (lf 66526426882133) (lf 70926889361469) (lf 8412616109902717845544))) (node (node (node (lf 94568470126724) (lf 9150593972437638709312) (lf 94568470126724) (lf 94568470126724)) (node (lf 103916265447589) (lf 8117360107336654782484) (lf 103916265447589) (lf 103916265447589)) (lf 15772475619) (lf 3326229)) (node (node (lf 1270046982634954770) (lf 990890333708189708) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 139100906021045) (lf 8781713116566119088160) (lf 139100906021045) (lf 139100906021045)) (lf 139104127639725) (lf 3408241)) (node (node (lf 10805813401) (lf 6493947543058389352456) (lf 10805813401) (lf 10805813401)) (lf 745539) (lf 2023603) (lf 8412471988117571960860)) (node (node (lf 163834346438690) (lf 7674539165976971395084) (lf 163834346438690) (lf 163834346438690)) (lf 14832853203) (lf 9445872513900345131228) (lf 8486529186987256873000)))) (node (node (node (node (lf 286739) (lf 9150449846254446313516) (lf 286739) (lf 286739)) (node (lf 33538124849165) (lf 8781388846397831544844) (lf 33538124849165) (lf 33538124849165)) (lf 139103053766813) (lf 70927023808625)) (node (node (lf 46732801187861) (lf 9150593983432754987092) (lf 46732801187861) (lf 46732801187861)) (node (lf 2023575) (lf 7674584209669826576410) (lf 2023575) (lf 2023575)) (lf 7584145509) (lf 3391797)) (node (node (lf 51131384569883) (lf 1112503468981616688) (lf 51131384569883) (lf 51131384569883)) (node (lf 96718788228421268288241696) (lf 9445579739234849751088) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1144046262788374758) (lf 1144046255204073539)) (node (node (lf 88255274378863047984037892) (lf 8117306057544056471560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 132506252353737) (lf 1040503) (lf 9298167905236374257692))) (node (node (node (lf 10000343173) (lf 9298276000423524368428) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693858444) (lf 8117504218126684389388) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 8657838173) (lf 116061638510497148122693696)) (node (node (lf 7822122132367603810436) (lf 9372081028500401651824) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094124059) (lf 8781713113267584204826) (lf 4094124059) (lf 4094124059)) (lf 8121098281) (lf 3227993)) (node (node (lf 103914386186389) (lf 1071971072536854608) (lf 103914386186389) (lf 103914386186389)) (node (lf 14295834757) (lf 8781587031169715273788) (lf 14295834757) (lf 14295834757)) (lf 62129722499121) (lf 6641602569237720039448)) (node (node (lf 8412490009117514285188) (lf 936823495189987336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14832804051) (lf 17114833147) (lf 7084360464600666636328))) (node (node (node (lf 110512261243017) (lf 9371954894725486215220) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686377) (lf 7674539170375017906196) (lf 16174686377) (lf 16174686377)) (lf 70925010280481) (lf 3227913)) (node (node (lf 88520954929289) (lf 1153019920025387016) (lf 88520954929289) (lf 88520954929289)) (node (lf 33539064438813) (lf 8707709967489032486944) (lf 33539064438813) (lf 33539064438813)) (lf 1126030764565946594) (lf 3309929)) (node (node (lf 8117414157133615939732) (lf 5682263782215928414216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5436416009) (lf 9445795929609149972560) (lf 5436416009) (lf 5436416009)) (lf 1153054011731837136) (lf 8265105198911463276568)) (node (node (lf 97318121824393) (lf 6051198665889813790732) (lf 97318121824393) (lf 97318121824393)) (lf 66526426882073) (lf 141304224768189) (lf 9298059825442386935848))) (node (node (node (lf 3288604685) (lf 9298239982621621616704) (lf 3288604685) (lf 3288604685)) (node (lf 103915996881045) (lf 8117414150532183326740) (lf 103915996881045) (lf 103915996881045)) (lf 1876069) (lf 3277083)) (node (node (lf 1270064576834265106) (lf 1153019920293822476) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 139101174472885) (lf 7674692301558441803812) (lf 139101174472885) (lf 139101174472885)) (lf 1135039063399416036) (lf 3219847)) (node (node (lf 15100813465) (lf 8117261021547782684680) (lf 15100813465) (lf 15100813465)) (lf 1925339) (lf 1859763) (lf 6862963500321660567580)) (node (node (lf 3288703013) (lf 8781343810401557757964) (lf 3288703013) (lf 3288703013)) (lf 16846119067) (lf 9335178535360133824700) (lf 9150620980841263448104)))) (node (node (node (node (lf 1204357) (lf 8855337969871575646252) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 792710506137124876) (lf 103915728511141) (lf 103915728511141)) (lf 139103053717661) (lf 70927023743041)) (node (node (lf 83418980840616371454885892) (lf 9298240000213807661152) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526453) (lf 8707655920994969059354) (lf 12953526453) (lf 12953526453)) (lf 7584145481) (lf 3350935)) (node (node (lf 33537319477261) (lf 1153057306105086000) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557105825) (lf 8781587024572645507120) (lf 106115557105825) (lf 106115557105825)) (lf 62129856946257) (lf 8855139800492854706200)) (node (node (lf 125905424130211) (lf 7674638242969750470664) (lf 125905424130211) (lf 125905424130211)) (lf 1728595) (lf 2023639) (lf 9298239962830412316700))) (node (node (node (lf 11074117765) (lf 8264979113515059462196) (lf 11074117765) (lf 11074117765)) (node (lf 1450151) (lf 990868890010189836) (lf 1450151) (lf 1450151)) (lf 6510288929) (lf 141304224751809)) (node (node (lf 7822230220957885309060) (lf 806225706286743560) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103366643826842) (lf 738678305724858400) (lf 103366643826842) (lf 103366643826842)) (lf 13282160192310947151912) (lf 3277149)) (node (node (lf 121508719730843) (lf 5460866824533992112136) (lf 121508719730843) (lf 121508719730843)) (node (lf 14228717700) (lf 8707854098070271393852) (lf 14228717700) (lf 14228717700)) (lf 70926083956785) (lf 8855211858086892765208)) (node (node (lf 1384615) (lf 9445669789237164769288) (lf 1384615) (lf 1384615)) (lf 14832803989) (lf 17114816747) (lf 8855247895680004816936))) (node (node (node (lf 900812294652502148) (lf 8265006138411358617658) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1482931) (lf 6936696429023057936404) (lf 1482931) (lf 1482931)) (lf 141302345375905) (lf 3260685)) (node (node (lf 101715631349897) (lf 1112477078286237708) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311925) (lf 8707800039481580060704) (lf 68723839311925) (lf 68723839311925)) (lf 110016382146554406048989228) (lf 3260781)) (node (node (lf 1319067) (lf 6936642379230459625480) (lf 1319067) (lf 1319067)) (lf 14027399305) (lf 1153054011731607728) (lf 8855446045267516456984)) (node (node (lf 101716705222793) (lf 666609716570521612) (lf 101716705222793) (lf 101716705222793)) (lf 66526963769369) (lf 141304224719085) (lf 8265105207707556298792))) (node (node (node (lf 5436088329) (lf 9372081002112122585152) (lf 5436088329) (lf 5436088329)) (node (lf 9002857885867424759956) (lf 8117504222524730900500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15369789605) (lf 3178789)) (node (node (lf 14698373275) (lf 1062947928283119636) (lf 14698373275) (lf 14698373275)) (node (lf 7084401006900703232156) (lf 9445579732637779984420) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1135039063399366828) (lf 3408255)) (node (node (lf 123708011454617) (lf 6051252706886319079432) (lf 123708011454617) (lf 123708011454617)) (lf 5436448781) (lf 7852564533) (lf 6862999529118679597084)) (node (node (lf 4094009381) (lf 6936696424625011425292) (lf 4094009381) (lf 4094009381)) (lf 68725718556701) (lf 8523833455) (lf 9298275998224501112872)))) (node (node (node (node (lf 1089541) (lf 9150548925446248644652) (lf 1089541) (lf 1089541)) (node (lf 130304812916909) (lf 9445525676248111906828) (lf 130304812916909) (lf 130304812916909)) (lf 1135028616763703452) (lf 70926889590849)) (node (node (lf 99516339626131) (lf 9372081019704308629600) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526441) (lf 8707709964190497603610) (lf 12953526441) (lf 12953526441)) (lf 6912811049) (lf 3244363)) (node (node (lf 51129237020685) (lf 1112503469786923068) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197695665) (lf 1153018270220746800) (lf 141300197695665) (lf 141300197695665)) (lf 7584210993) (lf 7084306412609045069848)) (node (node (lf 99517413531813) (lf 8781442887394336833544) (lf 99517413531813) (lf 99517413531813)) (lf 14698602707) (lf 8120901689) (lf 9372080982320913285148))) (node (node (node (lf 1351813) (lf 8855301945472603127860) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 8707854071681992327180) (lf 1450033) (lf 1450033)) (lf 53332555800657) (lf 9482770506747171569856)) (node (node (lf 14429642899) (lf 806234502379896840) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 6936768493214165762080) (lf 1548349) (lf 1548349)) (lf 893035) (lf 3211615)) (node (node (lf 103914654638221) (lf 6493884492663606050824) (lf 103914654638221) (lf 103914654638221)) (node (lf 15436792008) (lf 990906273405534288) (lf 15436792008) (lf 15436792008)) (lf 132507192107185) (lf 8855274908481676066840)) (node (node (lf 1892519) (lf 1152996279988191240) (lf 1892519) (lf 1892519)) (lf 1761367) (lf 16846119099) (lf 8855274917277769089064))) (node (node (node (lf 94568470126724) (lf 9298239979323086733370) (lf 94568470126724) (lf 94568470126724)) (node (lf 1482805) (lf 7674584206371291693076) (lf 1482805) (lf 1482805)) (lf 140752589553824) (lf 3195157)) (node (node (lf 828750302635278472) (lf 846775145632071692) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538661785629) (lf 1062937480238137376) (lf 33538661785629) (lf 33538661785629)) (lf 132507057873125) (lf 3260783)) (node (node (lf 1318945) (lf 8707529810309797806088) (lf 1318945) (lf 1318945)) (lf 745549) (lf 2007267) (lf 9298239960631389061144)) (node (node (lf 828755251310133384) (lf 9445399575458545303564) (lf 828755251310133384) (lf 828755251310133384)) (lf 1794139) (lf 141304224522429) (lf 8855446054063609479208))) (node (node (node (lf 1812111379) (lf 8855473093253559795784) (lf 1812111379) (lf 1812111379)) (node (lf 1515699) (lf 1153002877057957908) (lf 1515699) (lf 1515699)) (lf 16443547813) (lf 3326245)) (node (node (lf 18143888236557) (lf 1112503467505221658) (lf 18143888236557) (lf 18143888236557)) (node (lf 9298010295745849426076) (lf 8781587017975575740452) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13503584177088541573198) (lf 1008892084880957468)) (node (node (lf 11208532131) (lf 720650713075810312) (lf 11208532131) (lf 11208532131)) (lf 663631) (lf 16712114389) (lf 7084387479601361141788)) (node (node (lf 7315365933) (lf 8707583855704349605900) (lf 7315365933) (lf 7315365933)) (lf 105181121531399715726917660) (lf 1153061709118619886) (lf 8264952087519248678956))))))
set_option maxRecDepth 524288 in
private def p23100 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16545ab448d8b2a12320c2c25b030906862cb81a08783165c1e045678ace2f22618cc3117062882618cb07165a247c48d837d046e08e40ab8bbd165e2a6c18e84bf04020f946188c3502f2035c06989a314da00845d24c358852115459885f5186713fc21386df0d871b843614ba5820a2e92618c0fb027a29b40138ba580fe2e9402e4c2f86aa0152616c29101a609ac0564c2b807e0ed4614c47f067930561f48c14984f03440178c2586aa014a0ebc1d7039e2ef2371c23705211b1e36386e2984712fc1008bb8984317d427f4c1f807606ba60ec141183700b40304bed882e2fb22f4c5830bd129fe22883948d1317241ff455b84fa156c53f8692836b0d8c34441ad836a00640d64c1987360fc260bc15b052130561f3857298272f0c26d4c1180d625f25fbcc11022e2fda608c9f902162a1a607c1e9181b24d43384be18c822f84321466b8dde19aa605cc0b021e046c5434c0b95aa040455246538dde194a604c1a303b9301e01f8338980b16e430047f98b9213623fbc7f70fc618443fc4c03805e01425e8c36506c60d6c2e48bd096db16445b642bb84b20aea224c44910d10ae612c82b88cd319a404986ed0cb9300607d806097a32f4426c46e98dd2156a5ffc035025a021405a4bfd855e25aa5fdc36506c60abc5fcc0ed001e07aa5fbc10113cd142e285837081b702e406d4bf587f62fce35986a88da71b4c37786a88cbf1934377865e97db2fb420c4bf1876a0ebc2664bef807a0cf25f6c3b517d70ebc5e74be98c8218ec15183248cc31bac3304bcf86e2133626684cb0ae51a263448bce97cf1a1c2ec80ea97cb01fc0484be388a60e425f0c57b0bdd2f7e2da82b897bb03a400781e697b7049c03042a185420c925ecc42f07fd1a2634486c7055e19c40754bcf86ca2f3a5ebc6810da12ec622b8bb097ab0d645e9c0d100a5196e34b865a8ceb1b8433a46b38dde1aca5e8c6d70d6e0ffa5e7c2af03d12f3608d83fe979705040304bc9850e15bc246466f828605e22ecc6e10cdd173e2e785d90ae52f1e1aa8342978b13645e1c6d90d710c8619082909783097412d801c8cf319e426c4bbf886610d42158b4a854b00f41db833681b7015402982a501b52ef60ac8290977700cc19c4bb986fa009c02e867909ad1b6636386d8976f0a9406f45038a060dc25dac0bf07812e562c98b948c03164c3004bb3810a0072053c257014e0a6c13b4bb18a820e525d7c38f06712eb61d985728d4b1a941b6464f8dd6193a5b9c59116e516a62c885a897570a7c0284ba98dde1b4a5d3c07f01d12e960748ba396b619425d0c35907212e7e08689628b4b164415385a48b4716442d145378a6e14b42918b4c973b16442d24b9b824227aa132c25504c917f62c985af0bf909ee12b827a973304244f04a4d949a04345374b978b22160414e85a28d1f1bcc3474b958b761802524c11914912e4e2c582788f73043407f8a5a84eb095c13a427984ae09e2331c37d040212fc26c45f18e720f4439845ed8dc2198a139c25704e515762f8855d0bd91ebe3b287af05961ee205dc59701760e641e047178e821cec16a8716972316442be874e856f096415b4b8b8b222e2a5c7c5850bdd1f6e2c887da971b16540de8469091903862ae856b07790366070828301b12e2e153857f0b4d2e2643588990c5222725c3c86d115618344564b85827a0edc20d4b8382822e0601c806096ff0a940f04b7d82721b3e01a80608c97192c3674b7b844e2de601b806296ef0a7c1934b75806a051c0304b73854616a25b8c03906711d662c8875896df00e40314759854e16a23a9c21900c5078e05d80de83bb077414081e28e9f0a9c2d3474d8e9e1d343a983c30eb12db615485a88fb70aa42d347d596da1f6c3f083c30fa92db65b687d7078e1f4a5b6c3cb07a21f423a7c7490e9e0f1c3a5474987960f443a44b6b837e118c2464b638afa16820dcc05500a6030415281b88d031bb43404b5d87fe2d6632b86b78dc21ada0cbc353032d2d561cd85729607160c2b949358c961a22499c4c506e11a0e2a583948cfb1b1c33e453d8a7a131427844df8dde1a0a0cbc4df1606065c00c893316aa0df451e8b630336018a499c4df160611f45b144df832e0064499893507262d645ae8a3d06f62d4c19b8b6308e611e41d784df0ae62da61f4837096bb0e4c5ac8b63003213a40314b59830e065c00c8b5506f22d4c19c8337076a1194240419796c611940cb8187126606ec0c24ae18982079a2d2c57b0b492ab615281da94ff1bcc3744197832e2c0a37ac51909ad1a4625f84d68d1b09f434686f50d21065e5b1819b16b205ec00c8063147a2d7458f819716ce2d845aa419796c6066c00c8063147a065c02a89bf004206740bf8b59003624cc49a805d00d203ec570815902ae0a44556810514fe034c0564b67897e191e32886470d02079a5aec019032e01545ae41d383a601525b2c6810dda19425b1c01906712d7603589be96b32d645aa8b5d147a07cc58f8b618a960e4a5afc47d09e12d760f6801900c52d6e376866896b307b400c820100c628f233cc6d90d8e1962249c6eb0cf1029623884d68137026c052801c837316540dc8290834b065c0d2801c809f0a9405d80dd009e0d0a247c48f115212943f7448f891e124c3f84b57837212320d0c0bb078106560ca81a10039) (q (ReplayFast.packedGroup 6 0xf940744c95810a324e20f869701f1324610d81ac991b0eac64646f982621be2647c07f012532360638092991717841dc841e874b0e942b94c8988fa1d22643c355007a0edc05780b50172321614d80de808710bc1fc401f80862e0400f4c7d844e00dc033457784420192027c6610cd9007e2bb8c7d190a035c027801f006601540db81da803f31f45d2801e809f247c48d8577190a035c641804f003d32162bb8c7d0066014a641c23b1779320622a841c98ff31b40c08c6e98fb0d542bb4c6d899231ae263857298d3162c13d4c65982a15cc264837098a31a6c35f4c25891a307e2b683c0874b021c1d24ba588fa301a05bcc1f04ed02c605b8017016115de51089a30aee2e92366c47308f20cb460a841f09c7138c1b845779652007c010891b123e08e4597815709822a6c1f2857715de07e40be81e70d0a1a1c24985d90d6e31b41ad8a6d0e9200f4595833d06f604341d38c488aef11f401f821b18d20cf2261c3ed0ae50ea62f08c6e86b704145d342b3898a086c632427d926a1992021c04302ce073e0198c248273176c27740d186aa11f45dd404f80660d546128bbb00aa034423981cf091a013a021cc6b003e2dec57789a3027229b401181411656049c54d83e300fe0d6c07d84d11236246448e891f02fa3144338866d16b619f449a86b103ca079c15882b306c20da426084c3002a2cbc0208043047608e45de8b070526070c13e818f03161af42bb86cd075210041fd842f0b9531ee14c858d04ed31e61108b6e98d731ac4d18a2118f22cbc11c8ba498f300842608ba506b603ec00f821b15de05f40ab81e715361a1c34083e50bb21944074805d00fe0dec536813d165531de01f847d067931d62d7860498e716ec3024c7188c61232635c9a314422e945108c6b15de05f400f89a300420d6c07d8c7114da04f401e812516562a6c1bd83e300ba196432b867d0d6e31b419e83a708020fec59485c1088213dc2a48b3098e328846358aef02fa0d6c07d8c710976055c54d81e707ca01fc34385d901d131c60468a2118d62bbc00f89a306b603ec63884f506e2103c0ab815298e305f4010891b123e11cc23c8c6d0926195402e837b165631be60a837098db11bc0e3818e98d7007c4d1891b123e00fc23e833d174a31a611c823702b22ef40e881af171a0d1c633c3990781319629f84f098bb00b4031435b987e0d6a62ac2ab0a922d8a1adca2118ba007c51080fb06b631545978b2b06f600fc00f847d067a0e9c260838302ae2ca454d8c4918c7309c35845b38b660dc2630c3e107f531261f08c488bd716d419182bb025617aa62ac4c503da11f4278853f18c10d6e0f68c5506b5013e027834498c307cc5834c5f8b0a17aa62ec1f915dd315648d891f0992131c0fc8aef007e30ac23e8573075e0cf21adc03f08fa13d420b833c803f007c5108b81003e2884093813918aa0d941b1835b165a0e0c6288b2f0ce21b6449a803916de07b40ac8239160e14a40f384d702f611bc00e833d18b70e740454c5980fe04240744c55803e28845c0815715360f9400f8a21165a05046288b2b06f21764338893518a9315e2df82ba98ab12fc1b6801316de07b40f34c53817a0072628c0fb024e04e454d8ba714d9313e0a08064989b00d402f4c4b82fa079a624c42b07f5311e2c48480988b0cdc02980bb0681310e00981e6834f02bc2c581a7053609d2620c6b107f530fe0f68b6e8dd3181431e401f8dd22cac596837d040230fc1b1836502ae2a6c1c1810d0dd62cbc5368239160e310402e806b003e268c0688c249883055c54d8bdd8cb2194449a8b5b17b930fe59682010dd22cac1be891b123e055c54d810d187e1944375805d14da007c010802913462bbc0688051036e07545de4c3f8dd22cac0868b2d06fa12fc6134c3d82fe007261dc3e301d530e608f802700b911fe23b847f0ae530de2be8463090130b601d8c2c985f00cc6174c2796b60f8c61380e8986b0e9c1fd4c3196b60f8c0768c2780221922376c07f01d91ba63768b2d06fa1ba40ab8a9b07061bac5978a6d04722c1c0358c2713452f7e0b780ae8e9300f41db833c8ddb2cb43a486ed08aa149459846ed8e921bb4596891b123e2f7c583852d0a3201ac5988b2f1346056411d8bbd0642035c0bc4bdf8e921bb4596837d1236247c0ab8a9b0a262cbc100823b0dd62ef4536831d0f7205e25d2c06b160d1ee606680d305211d263768b2d06fa016448d891f0dd230c411f815715361bac536806b1346034460181b7177a075414f82a7046a05e422a8b29166215642ce88288df3021405746f387ce0fa423b85728de30df4377c2010dd51bb6596837d027a29b4100812b15361bae1f286e08dd3080459646e1804e2e922fdc1050f71163e1eb874884c7163c2fd425584aa098a34bc25917bd1a2e34b868a8cff1a5c33f46738d2e19ca333c6970ccd1a6e377869a8d9b1bcc37446bd8de61bc2357c6e10df1005637580148d471bac36646a18dd61aba324c6ed0c911a7e37686bc86db1a841b6469d8d3e0db234dc69d06d91a4e351836c8c931a6c1b6427d8d2609f200ac64900292ed61d08bb497930a9c2d14b638b222d8a3a7c5910e9d2dae2ca8b6a857b096415e46058b2618122ffc5930bfd169e2c885a68b4316442d046038b26180a045c25d011509de12b827696af) (ReplayFast.packedGroup 6 0x2c3c2a8820d00de01ac56889ad02ae114c0188aa116720f843708bd514e5074e28984bd06fa074c4d6806915a208046b086d109ae11bc1a98c069ac31a040f3801306a62f8c59c8d5f87c2327a0e9c35903a533fe59e8513097a0df4109847109ae1b443408cfe9abb12f428984d69ab72484491802d1836014c0b380d485d70bac34b4d0f885a339c3588d0e9ab30a5c6abc58704e918de31b82a3173935562bd85a081db1a045ad81e903ca0dac00780ec8b03177c20e429d8b020a742d34d53853a160413a4d5182fa062a6a7c5490bba13ca6a6c5e509e5352e1008ce186fa017206ac05300aa338465580d5036e0a426a4c57f0fb5351e1f182af1a4e303469c4d45851608f2317c3090b8e18ba6a1c14b1a752b860be8ae09a831f6c0bc4d3b806e34ea69fc0370446018a69ec3e31a1b0abc6864d3b8446019a69cc4c103d134de1a083bf084934760c2801c89f71ab468e86c706d613ea671c37319c530c615784c1186134d65f983fe9a67083c02e491d923a0e32698cb8d068534be27e86e58d161b9232fc04d0cbe0242696c6c3084d19be18b866e86cf0d9c00883691a4e0abc695c671126a07aa694c13f043a017a693c2af021e03b2692c29904e5348e09f805e9a4309bc0d54d1f82760c6c1804d1d8d4e1a7c213433b80660cea68dc5c9097a19e2055c29b0156037268cc17f1859345e179855c86db12fc0ff82af06da1a4c2ec893501da003c6674d1584520192689c3e3020603a2688c11b0862343e1f083790d1134365ad80ea9a171b4c26b4d0981820f042b68ccc9a0f0d4c1c94d0588e611e460a84189a070e64680c0c1078133fe0be8cb299fb0d4c19b47a386a21e8a67dc5dd09ed33e618881d104a533de130883e8f030abc3c04cf580720cf2679c01b003202ca194c15d05060ca2389c2610e2533c600d81b099df133c1b84ced80660cf2675c14901611ff60a580668ee311fc3b7c03f06790b3e16c82df059e20d23b6c76f0f921db416087708f931dbc16282cb0ff912b625687cd092a1f22401c07f004e03b45d1805c8ff70f041a3476f8ede1fec16a880299d323c413089069013050c17e480199d2204440082c1101133a66748803059a1ff2674c2c705ae1fea26ec01900c1135626a836109b92bbe09e83b7007a02d2448c5070685223e0a185df0841222e1a587c69113176435548818a76180237bc4930cd9173632c805c8b5702fc00e42638b56098c2e686bd0ded21f613f85a68fdf12241a347c786fe2bba251c4a30f8d12b625784991101125e24b84ad09621fba43dc5950b26143a3a6c03b0159163e04180ac89571d34255858f079a0f24447458f91160f4c44844ab87aa163c1e7888884cb00ec05880af04ae0992251c87b095612c425187ea895721ec3f884ab114921ee25684b3094e1fa23e3c7c710fa21ec254888290fb1294257887c8f8f1f2c3e684a10f8d339e25e83810c91339608683e301d1338e1f0837f0d35338605c805299bf052c10e80648cf30df433c805c819f033c06b86e2988b00cc6224c5987c6316266ec3ab1891336e33986ba99b30abc352868b03d1335e328805c99ab034c18e817899a70a0406e4cd184d202b2667c4bf03d533362838ccb837e12320ddc01d178206ec14845b38b6216ca664cb9117160cea229c4530729098e2d58262861f0c0c1874cc781e60aea300c4c509e516be2d7860097b30f845ec4cc5885a0e32661c5c10831330601b8bca8837106c21083df0b82192436884d8997f13142774ca982560fac20d4c9186de106a635c4c9098e300e1dd8bac828305042bb4b2d821a0f8c1fd4b2b86da1adc1fc4b0789ee13c42d88c6a95df10cc1c64acb8ada133a54dc4191443132426383b5075e15ca4d1c0c90125247e1918252923b1924353491b83f60dd429384bf08e2135c158867f8cfe1b6a48cc07112f51a362ed84188af311f464842b182fa063a149c06d003d06e62318342803f007c07d81b8834f00e40d341cd83aa07340ca826581060a420e0c0b9180506e65c08a20803f288400f8b8081033144212401f944206e401a801f188a268a00fc1c1165a28840dc814716560de400f8acb006a10c4040828b017a03041a3801d08d2061403a8ca88383288400f8acb00ea2dbc1108b06810328845b781ed0372051c595812d15360f8c01a808d003e2b2c48d8919123a247c25f8075160e1d4c3718aef05260094238817d03ce1a1434384930bb21adc0c8818f01d203ac1fd857904ca070404082b10d1932f636c8692997712fc32441a7810a2ffc0d3805e997312fc34d4cb7825a2e0265ac4bf03ea079a659c4bf03cd32c60a78060995f00b4656c13500c11c662fa871899531d4c5834c4586aa3112597c22100c52ca61f783ed14db11cc23c85728373288401c891b037229b44d1801f01b22b2c59480c71952288401c875300c62bbc1108239049209340e38b2d165e144c3944cab81b6014a654c075160d329e09a8b80994b00e43a94ca386aa0a92510ca21123600cc0dcc3550371328614880d518051bd625e86f498830f8c64b843116b631022c1c5830901327e1c1864883730d040dc83428ccf199c35d4c9d876231b20e9c03103a531862188c60993701fc64b4c998262021407c4a219442007c56580691345321605a815b190906760ce801c992f))) (q (ReplayFast.packedGroup 6 0x38ac4a84e3383fa25ea5cfc3b1010e02ba441cb9f023203fc4b7487f892e220c43f849d0f9535de6bb8969020a255a718c1fd03f22bca0e5c1d103960a42717c20f003d01260c5800900920242712c1fd1c4938ae70d811d12f5322e0fe801e874b0f541e9882286cb322c20f85d107490d8e1b1836517f136160918d851c5538b609d831702f138ae2e38bd89c53176c22a864099f7087c67d4e2786de107a712c1f913110b9e17380b49c4701f46724e218bca13d25cfcb9f1301387e088805c9c3b0c641294e1b8222045c4ab4e19823204444ae4e17838e0ac270acb9d0b4615fc20f4e13855e333c00780e68c6b18d45cb4e11967a0ac2707c12302162a9266bc3f106e130b664f812319ad04960928c2c9a8f085c6a34e0d88720e32705c14305f5360e2228d829c1309a414840198036006405a4c2d810a30b2703c11d00b9381605c81789a9310846a486449aff085c6bf4e03897a145c26c4e01897a145c26b4d1b8246346a6ffc2af021603b466b4dfd87d604dc20e474d84de1d326fdc13107d632526cac1311b2937e6036899e9bb337641e04df7820a192466b4df5855e03b26f9c6a90f8d37c603489969b73020c6dc4def827a10826f6c5c30cf130460378c109bd701ac4d94de9830200723c8c4a90f2137761c08ddc9bcf01b403889789a4700dc6914de58686378e0df823c9bc309a40584649870619226efc0c90212024a69cc2af1a71377625e84fc9bb72f0c26a4dd9873202ba6ebc3bf1935375613580b09ba71b4c1c64d238446348a6e8c20b0b92135234dc3e50d361b72662c37f1989373e11783009b9b2ed41a34be5820203141308be49b9712f46af4dc986122b6a6e3cc6703c5371606580c514e9370e0878d3c963711342238b1a857716f415d4dc187ca109a6dfc48b068d36f60808d6d855e35b26ddc1070dd936e6042815c83c72ed405a80af0536078a6dbc18108d936d625f81f509b1026e0cd809a99330a2c0bf8c9898a30f946288d8c99cf339c1c64db38d4e1f1a6d8cc0f01cd36be14181da9b5b052c116405f828a017a689c66b1a2536ae09780f89b5302e41484da7897e07ec625436d87c6043c1b64da586fe10ec1c64da3898213f26d0c20b0ff1367e5da801c9b3b07d43484ba781fa2e9a6ccc3e31b31366e25f82b10cfe136a04bc1b304be025a6ccc10307f5339e67386a69b2f04d46cac3eb083d363e6c789b28cd3031459a80fd00fe19a26c9c1f102020abc69c8d91981a35b26c7c07515ad36361f28424978b34442e48bc49b1717d4438474d810a04bc3a6408187c210c40404d8980f6260a64cc15d01e20072544cb3513cd29261f58c988bf700c45e041a98bf606a4088811f151106a62fd8a4914a106760d4819c9b0f045c0918ad49b0b2d6402e4d8387c604341ff4d8195f62b845a44d7f84de04ec6bec317060135ee1b784f29af300ec6bc81ad0366072c0e8825b177935e612b826b159b05643714a5b8b2a165c1a34a5794b6048c08f8a5694b72b3408e8a5a9aef042c08e894e95eb07e40fe8af49aeb087c6a64d7389de0dbc20c4d71870214741c64d6f92b22cd44b5464987ca1922127c24f0359327e1f084c1193d351e0e88d469adb0f940754d6b84ae096417f4d6984ba096407c4d6782b61b8a6b2c085025e00ec13780b49ac70fbc2614d6186de13d26a3c267035909d62c5827482530be409482bc9a4f2cf40c54c21870630822e6c9350b9930c60878c309a37085468d4c87990e0a923e4c1f11a8d0b3e16787c8900704144014ce786ea339a0d3c1a719e931060818c408bd70c5c2f544ad87c6349a1b3c01306cd125e24b84ac9ab3153453f4bd388d62f4a447c455111d30e61bd8c3885df0bbc6ac4d5b80720cda5dac59717692f262be8bc89a4313040f540b7816e06b267fc3eb06e133461f5812b083932ae2f2892087eb0fd42694c9b87c210925e9c5bd099d2c3e01d8b0e96af118c5ab4ba18f723342598c03b1a412c3e1378c3d0f721d32568c03900bd28ae1aa8bba935b0d645dd492387d229b2490c3eb026e107a0e9c22900c5033e491892103a626b40678b3108ba2e82491c0cf1662074c02989ac9243033c59881d3135a0d645f180cf1662074c4d68359054a00cc65541d788520e42017c02f17a5033e0e989ad193628ac0398b0f19fe2b44491892103ae074c4d6803312462484067805099ff326c0388a2a9937326c0e983551359326e0e98d5b1359323e1d583fa97ab049c5c04b3d89261a1204ec09d00392cee203837096730efc1ed4b3581fa326a550c22709e929ce07e8c8e9237009448d47a38afe16823a9c3af080a2f3a0e9c7530f462cec25f835307220e4c214851103a628ac01c8b6f17022dc467e81ed01f611bc1d3841316720de426b86d70d6e29cc55083fa83a701ac587854503a52a861f18aa095ef00846a54a7381f61e8c59d8379025a29cc66e8b348ea71e8c59d801f00da01dc03c8a2b15a22c3c01c8b7d0ea629cc57b80231237071c48d47a38f46007c59e8a2b00f22dbc1108b0e967b0a4c3d1c35307260d4c5d28af70a962c3c0f78b3d0a962c3c1a98ba515ee070c02281dd0f452cf61a98b61161e341c2748b7100d628aa3d1c7a3166915460198355066d03de07b8c5680a700cc1ac839102de014a0e9cb3d09a20df467f8af703a6) (q (ReplayFast.packedGroup 6 0x231415783e5100519ee45588cb1872194432b8b5b0d6e19ec34ec157117119ee46583771156096412b80e300fe12b44628317043e0be434e85c1119d011e7268c2d008e201c324c8db00f222ca023cc79008e192401f88d8808f22ac63c88b3004609fc143825904ae061c47381e305fe234c46f8261055e19ec02381df0f5919ee17f88df04c2096412b81e311a60abc382867b1a4208e447648e79156055c47383731156096412b88d307c604246288317043e0be434e82390b8223bc47684450702130463183fe98a3239c4698109011a096412b88df02a6394a616c80711d5233e46588b91b06233a60bc25904ae0c5c10f82f685ff087c17f425b84b6095c01d81b097ef071c0e288c097a704fc68a47b784c21eda0f1c12b03c51b2e0938c1a8c9331e436588d880930a1c13f86490092086c0f0469d84b2095c10f869c8093096c12b847d0361002e005804885ff096412b85e502860bfa5e2c6050c752cd601f82250c9120e616b82c71071235601c82270c9122f61b584009157311440388ab117a01c445948ab80ee01b446a480780722f0237cc17d0056390237bc21d029d1b2e10d86488d3b177417c464984b6095c23e81b2896b04d40f1444f8f120b343bf41e387d635a20cecb5b09590596057829b0169030e0fe8c2c81372c1c2f084f6810302041ba85170702059425e84f9188a01c401e843b078a0d2404d838d128a1aa435386b3033a116c4a38d111282030c25a893881870f8401e83c506923114042844f025e00740618b8d015e0d1c1d381e318c1067627c803d076e067437c89411272040432444b5820619220f1c0fb007a31140f183b31a010f161a08d311b3d026e03b808182ca311404d89430d3a0df425e84f9188a0e0c01e8513033a26c408c83e1086226bc22d808112d6192460b86b10d960efc1fd8347078e0f142418b8d096a2cd4238898a810310c4042812f003a1bfc5c68347077e020234ec01f042a045c1be84bd188a00f434e89b1076e1d2423786f912d6144c3248e608d3b085408b837d097a344435886bb1abe196c003805c813701a40b28a2d06a2026c065803d097a13e46228383086e0674517845b06f20f8422789e7182e0efc1a38b8d1b720072227c085025e00745c68347077e078c1d380bb07b21bec350869c833b00f41db87490292078c5b58346813701a40b284f9003e144c04d8a2f06f212f40ff8bc48137007c3a48c45007a0edc37c8bf7089e279c2378a2d0196026c5038211004a385c37b8d6c81371d241db801f007a238452d84d1185611dc60a8371033a16c40ff809a833b11dc267409b988a1be400f8419083e026c31c8c9918e20d1c5da801d033a066c5e988008137279c00f82af05761cfc04d8806889f28b42688a350a9e2d8c22785c50b3a22ac44a84150f2919265ad86490022325a5fdcb5b06f207fc5fd8c30982f10c46288d8d0022344c35f42b5810a0ad46d54b398236396a59ac21704de2cc45ab81b295130a7417c4165951205941ba84bd188a03640388937087625140638b35128e116c08a8e5e966b05945448c4500e2251449b851709a213e41a58da50d521ab433586c7166a377449c848307d6056c1a3837115970f042b58aca951301dc0b246758906127459c834682cb31140b289d500d225620b2cc451512250c62281111c6e262c28984bd188a39e43288b5b1ade26bc06384371cf2195c33a8659126a04440138c45118e23240b28201046e19e45dc81e9058e11bc60b801e951303145448069145e0de408a84bd188a10c406c8a2d08b6397e66e86fb1cbd2a260348a889d03319c20f4a898706144c25e84f91d020d1c241823709fa119c36e83710cd60fac5444e8189a213e40608e7f878215ac2b6839f19dd119e233848c9cfb33744d74e7b88622d2a73cc111004e352a642c43f07191be60428131190a1be273bc1f7189535ae0a485e51ad639d60a48e73854a39c6366874880bf00d402f498398f2260a671c37319c61aa46624e6f86f22f12690c17d1a41330e6af8650982f351c60b44d3985600fc19e846f08ee134c60a8cc29cdb176c6b94e6b8096062a491c3e71245393e1bd8e4e9c772cd41f28e3a9cd301c44c14e6780e22542690c07f055e00543428d209cc707dc73140e780fe0abc69086870bb2039a732c0851b55398e1578d209cc31b4426b4e5f9abe1ac272ec1211cb717242014e1f98da3882325c0271c3d12e632584b89cb30d2469b4e5186ea39421acc05306b1395e15780ed0d4d395633f84d69ca7098415787769ca307ec6854e4f823e30e45ac8cdc9a1712fc23885271a160e32726c0331781392e0858d33805234ca724cc0d0dd938a62a48e2891131f1c1f2888906b5391e2ee8458983f2e340c28c1f068d391603f8e429b4b0dd46d246c98ce61b22697c4c11a5e2b821acc03306b2035271bc4711c6d390e015811304c20242690c17d1a4134ae1f28107055e05f426081f71a561bb2720c2610321017e10e805e9c7f07ec1584e3d83fe384a71dc66b0d7e109a33dc1f711bd17b62f6867a948f14c45234a9d820a2a72650c5311c1915c62b885670ff52946191845502f12936526810b024629420e0c1c11941387610f85491c3938e62f28dfc9c6f084c25e8513177138d608c8a769c6308047184e2b827609bc17b4e1b9c36) (ReplayFast.packedGroup 6 0x2c2c07d812714c22a44011807f161203241d58093110f19745ad8c58852731144ca8a1305262f6c55f888718c22c2a574cccb068d221e509837b188a26540108bdb157e2c244438a61023e03241d58cdd0d6a1984049807f02ae2a42443ca13188a26541498b09188a26545ed8abf110e0d441a98391174a115c57481dd019e32040e3859d0f99221e5848c45132a2f6c55f835106a626a41f9839108ae033c2ae8c810b86221a66bc03700c131361df86c8910f16744434bdb97b6007c448c353112237925edc077188a2652592c5c317b12c7e2ed845e8af716845b1857b09dd2c6626f8cb9002632d24d5cbcf0a9d1196232801c8bff16dc2ff418d84c206324c4c98918f226a24c4c393003e08e44d5851706ea12fc5b78ca5163207b44c486810da202921c9c35307252c665b78ca503da312c4c4419388aa176c210418d832600140c64ac995922bb40e4898e959307140e3899a953319ac26f8e128a9b15346834a6b96ea2df46844a1f88e22aca4d0c3bb19e922862328184909b213416088688fcf15b42b483f0893b009470b449993520abc545446b830a15b42b4846b19ad125624c87ea8923125424e87e909221fb224ec4a9093a228224ac4af092a12843f34469837a11a40c24917828a313248ac1e30db523c671f867f1b391d1e0f186ba89c30ecc1dd8b06873713841b8405380a62c643a38a1f188a0e6c4d047479b06014c0368b1880a7014c535874586a600f419b8d0306811a960f186a48e430a943a481470d990e6e03b8ac900a62df45354359827a39c2029c39b06aa014c592839b00660cdc1da83af1776245448b81b9182a2f3c02a405380a62a640ab835880a72c7c0298a1f06f60e6c6908d3c80a70e6c1ac805316321b2c54c807f183a2c941f18b81027e033c07d8b1f11be323a029c39b00a60d621cdc745164a0d641cd872117c50e6e4d08b19073635b23a2c9a106b22c7c3a28b1900da287c01c8bd500c22a6407d8500873726841cd8b1e87270e4c5b847458e4223c2364cc590d92326a390c9a106b20d4c58c806d143e2e0c5c08bd5164a03ec54c8b1f0a0301fc1f180231ad10e6e011835900722e0c5c08bdb164a04fc54c83ab019e01fc6ef819d833a19721acc39b143e2b2448a891700e201a458c835913410e6e6c68d071b1a00e467e8dab13422b2401c83a7073632b43348a98873702346c68b6f01c214041a98b710b1213a41de856d073633ba280cb1f159236ac4d0808d01b2031c6c68b6f0f460d44280835316e11406196858918121d1c1de8721073612741b885010e8936ae6c68915122e0d626c6cb19159201dc6c1cc45134135b60368a1e9aaf031c5394d218212045408f8a9915921b2c50f4c4d845231320f2cc0d03c92efe5c08b6f027e08b214cc2991aad2e1e2868b6a906b185c44f42e185c20b4441a46338c66180a5abc6130c2e1fc2339cbbf0ce520ee16182db05a620ea47bc873170e23dc438434585020a2c06f405586aa00cc0e7805501762d5c1a24d0f88e6319202bc03306aa015a537c119022229ba439c5f310e5012601f804899f70dd47004cf986ea380a608c073182133160398de698670dcc6624669804619a259bc21719f12b3652d8acc834f04b40d34b3383de2b82587c4751a412c36726835895e7152467d49039156240a495c04712552b3e1c18c32953f0dcc6874a7182762c3a27dc38309f5197e011865e87270d0c60b8392944f0ef41cc8340935326a4669801e935331144d4807700f201b45678b0d144e2e0c5ea8ca517022cdc54f8af316fa03ec1f1802514e201fc5998d698756323c3338dde991f0dcc21f8c8e9a7b33741f1807f0d6234ce5ad80e89a43060424483a09a2715242ed8d7b11cd32f625e8cbd0de930162b684808a1f3014287430d861a033a684c3531a0e0e442a6845c99a70d4c4784c9988fa35e2640cb630f462fba630c35317c531461db8c2d807a33f260bc50716d52fe612b829917792d7608f8b5d18712d4e0918d3295df23dc5c38a4991ee2bba439c873170e23dc52448738c1e185c305887295df188c45848f78c52184c47b4a498c1e182443748f78c3e22ba478c341068634241c948ef8a1206fc23342b587de0ad2476c085190d0b9e173892091d704d42bb48e78bb6320246fc19d0d6123662378cf491a729b45b848d1842a04745dc48cf84521ff2466ca2106e11b3e0a286ce919712f41bc85191b41231618c8640917f151468348b7805a074a448c891072522065158c470aa11eb60998d3a8eff0abc076876d8d2a0b8a173c149010a0b9c52447058b4216a42af828109190b3e3b682cf0e0a1ddc16187788e0b0b4c164877e8d3b1a7438288670c2e2272382c6150c5a21d234ec6290c4e183c435468b807609bc0d9467b944a274c08489e48ce719cc5a9842d168919ce2178439167d0e86263846c85ff0a2c66940a1817a03c40508c5a84bb176c44040bf874202fc04541e38ce61a2c5fc40479156393402381e304ba01e417f88eb16fa23da17fc2ff11a231e447842ff807a2f0212ec8b316fa22da0f1c0471c9a22ac12b825d06ee01cc03688cd118222dc577803d1196078c4628123009222fc69986511a7a1a720f1c13b182d011e726804700e601b446688c103c607f40fc88c5166a22fa0f1c377115619ec0f182ff1172)))) (q (q (ReplayFast.packedGroup 6 0x12fc0be81eb03220ab412f82fa8cc7149c1bb8690884f0ddc1c285d5129e03ec33189710a4e1d24152846f06920dfc3b889751c1a1aa45d4886709aa1714213486792e203ec10a8427884e25a23b8c2a506921d2423783b70a4e0ddc22a888f1bde25a42e0821509aa1b6435687c712d9198e45d88b91ce517562ea810519a631140468d7710fa04440a780fb084e17943318317043e0c044048d13102a2e5c5ca897512e617d402d87f88cc7112c4b5442792d6109c225c07312cd109e4b5897112da0d2c2938377062e112c1da866307be0fa420584050f8e1a9c34f842712ea29446a487db0a86181431f442788660dfc303859d0f46219c44d860d084d198e4b5844b076a0ebc2c0866312e9160622a85808cc725ac4b8852712da0d2c219837f117622e4303859d0f46198c4b28217040226ac414466386ee2362225c97112da0d2c2938377111e25d42258771083e17043e386a91752198a3b8c34b06ee22ec45c83e707d21dc41bf896511b3084c68548c18afe350245fc551075e0ed4515835500660fa419f8bc1037215ca440cb630f460cf243ec11f020a1754622896e90670aa431f45979ac2107219fc5970b2a0cfa417c9231ac117560888105029e01b4419806b1526047400f831704ae20bc01380fb159a08e455484c110fa2a3c0fc81c702fa312c3428493031e062c238825f154e087c2ea487d862e085c13385d4906720bc088810518c2053a2eac2f71afa175415e482f823e01b40828cd31549205629f8600902712246db4811982a2faa407c8131022182440748138c26183441747f99066204c30f88308fd7179455f42e7807a0edc1734145828a34ea3f4c4bf03f6135a3e7c2250d15010e1f085c300851f362c382768f9707bc69740678442019a1eec0c707b91f0e3de86610d6a33723dec07f13291eee0ae80c10f6b0d4c1a047b188a60934627476599a6007c10c8c45134908660368a2300f22dbc1498c79043226a448d8af08ea7288409c462991522c2450a8077127d0066137803d003202d45988083039515d60708cf4876307cc61f89fe8727021c01d814904de0ec405a414f829e2a141c989e10aea2a1c47c8b0d0c511c461d78d0e872715d41c98a868917122c1a146f786e62fd41c645758aea053c03c8a848c5301ac4b1414f8aea18a44f08ca5029d1b9e25f81ff0ff1053e541862913c200e40a78b2f1515053e0a7891b150d1af6209840d17d918a60a7806d150d172e262853f1ae916b65b786f7170115d6622896286af0ed43a9414f86ae278453583530722356c5b78b81043a104c0a743578b5a258c1ab85ad12c614e42ba8343135a118c44045ad8a722a2c1be8d070a8a2a3425e8575150611c4288821309ae1b54249849c8aeb15d445f8a8c8aeb13e42b7c353180e2dac5cc400981260024026453986a62d82123c1c715750916123824504861e1a123c769048e1d92025c76300961c42151c2a30b4503ce07982b6896317fc2fe84f2894731f423e8c771442105c55042f3874e2362165cb6f1b5a2e02144c14b1a29096625f84830702145c27e425783b208e414441d983b2331448341d99c9a0762114c87315de21da0ecc187096215bc2b18bf70452120427684d1008e24341a985630ade12042688047050e09fc0ec88c10ae2096412b82cb092a159c27c891106a21ec43dd87cb0f9e1f342ba85ad059a186c29c85cb0d7a1b9a165c56310f908a6143818704fe07642b88563045211c4023890d06a6169c2514229902a244c5fb8571050e061c13f81d9118212c40f6849d0cee1a04114822b059613bc25d8c4a859715c43f4856304fe177417985a300a61f0c31487ea8453095c3da82590f7a12c40c3822912160abc67482cb11f604b43b34815830e12c42688807045d12c60c3856f0ac60a1c13f81db1736244c240847109622fdc0fd87a689632e6c4898471030e158c2b7848104fe0a1c0ed857119ce317446d821306ae209c3d384b11029339e5cd891308e2061c2b1856f090215c4486852703f6209a5cdc4d1008e2e6a585cc270da115c65858289851215c2662c03f178123c623888f097330d4c1a14b0b9c9a2c2c2a18541100e1922585cb0b047e201c5cc4bdb847e2242585cb0b04722e6e448890c973322443244b0b808e13441c282390ab1192632488db121a01b44604649961601cc3244b0b91c201ac4634901827e2e0246bc90111ad22964528ac4957f389c6a649cb8c161e720d4c1a9139627ac4ec80fd13f9240655f890100e624124e5c9cb173227324e5c1150206272a584c059198a22a46088df095bb01b450c44c39cca0ad42614abf80de01c44874a9d87d60f9c0454a91873e3a0246bc8d711ba01ec47146e3851a1b8a530ce3514b1293649f81c7140927d64ec8a7700e6299a454c8a91822331456048a993ea24ec03c89f8914b10c42168ac091470fac20c487f887610cc56e47ed830215ca3cdc1fd1bfd19ee24b861b0c121e62248c4910cf6293408f8a9c8cf7124433d449b8b22164c31d44978f2e1e6c307879e892b125443f8497093612cc3f6449590fe125c454849f0fe1124624884951396043c4ec4495820e2e6a248c11d1499123e30487e48153124424788a5092a228a04ec0a90139284e1ba8ce6932b008c1d58dde85272f6c55f8c45132a0a4c5c18b8116fa) (q (ReplayFast.packedGroup 6 0xec6f481b1013a027c05182648ecf1da43b384a10ed52f5e5eb8997038a262a5f2c46b003a0e8c0454bd78392071c5754bcd8b3e13525d7c4c5044a2d7a5d6c085047e095c01f8de905692e6e23e80429733043400c42b5856a300c6b2419198ee0eec1d98c6d08fa0642021c5e500850ee61dc8c9c884f0edc12f8426972b08947104abf8a762afa2cfc3af18ed005e00b8cf08b37130427f43dd87560f722adc59f0b36156a5c2c51d0a6a28725b0cc4512952d766228990967317942a4831911aa1fac2c98a20966320bc20f4b2b988a263a593c82f06e11dce11584f0846b08d43b949bf887226fa45ec58d0779220e5d486b30b92220c09088bc953307fc07e8a990d5102964c384bf03f60292592c4bb11052bc6293851d164d2bbe2c58cf495cf00b40e98cb0802b041c03f817d055e005433686ec80cf051c01a806711861c82572c32d034d0fd65d483f495bf1ee4132cdd504c90fd625f83f519712b162e480ce863f0e6418f4abf898a04e255dc4cb0b050c36186805306160a4a550c281037522e625f81ff0b9200e46ad8339074e11bc60988b8953f04cc5c04a8d8b922f32431ccf513422eb234ac8630d292a2e13083ab018e000a543c02b1aad0c36183830c8ea70cb43a94a85843631dc23e83af144213d42e8831e9507041c0a74191844a064427a4a7d8b660fc2537ca6d0271295e086814e949312fc6d38bd7014928964d286d38da61b9a1b4c42d15c902961ba85270149022609a80891925063e00983691caa063a0e6c2af144507060e681c0944701fc6d84a1f87c210b41ff4a138b92287a1b6c36706d926961b98c8481db00ac13080ec910b1b746d148638d0207aa42dc91b13e5210e6158339066e11dc40847fd98f22b9a37cc21d0ff91a260fb86f88c7711f427b45bb82461a221c3c5c906ea13645e88dd2863f06bc0d681810b1a15ca10cc085007a007204cc4290a92176c24d84d1008e11f42398479182a10641db83af065a28845368d7504f60e2c1c38843013210cc3b24099910a0b5c166886310b60c7c2dd85a70c75025610c89a480070264001809493c337ec2f28d94837b06f400e49ad83b22ef431449ab804e175402e425984b20d1a4cac31b0c890c96141832493132b7c0628a7c92eb302c00f4963846206ca491c2af15250ec610583b092270a3411e491195ea07dc507490d958a01dc4cd45938b22164c31e490b85060a2c0f048f9821e23e246dc1f11a7116060a185808dcf0de437348d5843e353a251c8d5094519d6622898885c30de459242db85b60b8230bc61711b514060848500893f0e7c680400b893e19d2000c0010015039e07e80e6920f009c6fb48fb87c22a7a47cc68117f5030e1bd80c291b7144452448d986f62d7245dc115191922e61bc8b388103057c040488386f2368243ec02517c90e3e1c7846090cf0a04193456384fe158c2d148318cd6137c71e477f8b1a09ea076c2af02fa1dfc121818b01da19da412c1fb1b35208e21d8431167d203e4f389d5021228ba227c44f05820b5c3c147f987d624ca3f6c3e30212323a3e7ccdb06b51dc61bf8ca08be3270c11c899a8b2b14c402941bf8b2a06fc5de81710555174e2f885d3022e046c08989d88e0701ac58946f38b2a164424a46918d221bcc412860f10451bce30a862710611a46414882d0c222082345c3791ab62dc41d3846f1bb610022f8ca570ba6273409089fc87af17c41e983d71039198e1008ad68ba7198c53785d31449198e52b89f685d30e0450942a185d203ca0b9c17305410a7e14f8251064915fe2bf82a285db0a5c17683268bcf16540df82908ba7045408d89d28a8f384459944e9901e1fe222bcc151265112e034814e8087089427b4019803225ac68385d5129e00644b5896d007a31444b7812312d2010c2a5854712ce25d464084410b3a112c4b281dd040a07143d587e109d22eba225c96d0a8e25d42ce8c810a96259c5d28225071e07cc41140438baa253c225801912d631444b789710402144401e837b0ba60e9c2f38457071e25d419c85c3008611bc6ed45e78baa253c2e9801912d600f42f383530671179e19683908ba717544a78019185a25aa2dac749170a30ac379444b803225ac2ea844b110513561128e1e889731444a744278e920e4c23f425f87d216cc20f4019803201c40a74019884e25bc09189690032097c10f844a84bf0064213896f024625a42ea894f01f6097c45d88b9007a13542e98a6d0766179a26ac25f007a22e42da84d50bcf021c05a8269159a112a2dac25f0766135645d8479117231b453683710b7e0bf418b844a84bf22ec45c825f1ac20dc46358bee84bf2fbc22585dd0ba6170418b823904be259415e8e2a84bf25cc260897507020e9c222837703f2180c1f08b2b0bea1c0a0c8c5d30bc631dc23e83b30fda1f3a00cc0fb0baa253c213896f024625a44b882010322097c26a8965089622ec45c8317042e35fc71580190b6a0eec2f344d58a4e135212fc5270402097c4b284d588e2135436886811b4d097e12f82170895097e225826f1a3e0c6c71585b5117622e400c83b30b9e11fc0c0868a8323109c4b7812312d217544a780fb0b82170c4ba819103da084c68f826f12c906462e189750b82064423889651afe112a0c8c6630da21b54340849308960c6c6bf89650052) (ReplayFast.packedGroup 6 0x6b21d2c735074a206a122c2450872185a2e5c8950b96225a122c2451cf62b6a30bc43d085e2b5230ac26705ed18365e482528c032c6c45245f19132225c306886482530c5c09445e3859e007a2ebc47d0151143e054847d0a1d172e30488988a1f02a4068850f0b0b1f64499453f82ae30b2287c50f197d14ee40287ff0582202a287c5b3098a0dc40548b0f10f62ebc2eb804916aa31da26ec62d0c2a21da257c60b0c4221aa227c60b0c42213a163c44f0eee1df41638778891f1fdc24787e087df014c0f880ce85af31ac00f41259a0602c200dc01b1a3100ee01d8085187a0492166c2cd109a2172166c3ef05ae0b3442b43ef906e0b1c41e425b850e096a1f6c83910a60b0442f425b84fe078412d43a38746007a1dec3bd145e04844ea43bd8246047453b43a39c1e301c517439f8d3a2e2444a861310c90da63b38369095e1e421b4c795094a1e4a16dc36910020b6c42082c910b108a6439822911ee185c30d887486d30c1441d880084bb10ec4c0424588760da2054c0a9048a0a240548039077a007c622824504ba2f5c0ee893307ce0fa42628cff14b62e0c5e0872114da315c55f8cf5013e0cac35e83b504f61eba12ec23f04ae0972122c5cb04890e3e2ba8c1919e909161c78245077a31145eb81dd0152201c01c858512660ef41cf845b0b7216cc26e850e871f02a449983ed07de0ef4622824517ae077452d8bd5100e0e8c469853b071e143e04f832b0ce61f021dec0a9077a1344023893307ce0fa452d803914da2e0435e833c84bb24cc262853f0442205443d825d07521224287458597aa16122e5cc510151162e149807b12f50ef6054893309a2011c24f83470a0e00e41d183bd0b0b296c4998b7d190608ec5f244dd8a762fa2000c67d0cc2000225cc5f10f8111b6216887e877b08ec0ae846b18a50e8e262887b12660fb401c876b067a13bc2c283bd025a21ec6b1848909ba11b2122cc790151080e1b98a1e81530e8c0548a07188a262c11c806b15d502a61d182030152238c470893304720fa41f38a6d0fb212e2101c0a90406172c3fc8c4514b62c24324858a84070e8c00f820f0152311411c8bd7188a08e40ee89330746007c3fc80f7045631f43d0806b17f902a611c83a3188a2f5c0ee85e3040628544a184c5126602a4616823b0fb223844718bbd06261f9c4f38a2f048a03ec40786010f7209a424f80b1065a0d02122c2450276275462c866d0cc21ef451647d98a0e2ab23b9cc5302b917c63f1860d0fc902a64998a2f11c20fb4054853b0a0e28d41a3842f08b20f0464982830b521f82101c3a3142a311400f8203185a055c2f889e68c032fd427745e38052311411c83a314b624cc1ef81f90bc6231c4d8899706f618044b5810d00ba19445ad8773182208ec5de86e119ca256403e803d02762e823b9c37b00520e8c622896b021a01743288dc3003d180662283a3047207e42f1899702ae30422f1c23907461c0c49983df14b600a411c83a3188a0dec2f1806b0c52192411d8bbd15260434370879b00ba298c00f8651007a04ec3dc82691961178e11c8c4500d6055c31440a9898a296c3b5893309de178c2ee8d630af6122405445f1855e08ac15b87a08973131425c43a3988a18042f883a304721fe445a84d1008e162c61646018746311426880470472296c3fc80730c52162e11d858b177917c61d187f909a2011c6228a5b126608e41f483e700f218a411d81590c022ef225cc4ef0bca13143b943a3988a0e8c25c893d0472237a25cc3a300da08e403c8a04874731141d187d9097213e403985f08fb30e8c014837709a2011c6228a5b085a0f8425c823900e618a411d8bbd02ae259c0fc810d0dc21e6c02e89d118d6195c069813b04d21adc61a80b0897301b41d1cc450746251c11c80791431108e1df8422874712e462284c5047608e403c80771152296c4d6815706e21f9c03c89e314b613440238a17093e14041a0834713a2333401e87b9074616cc27984ef04560cb409d8de08973311411c8c2d085a0dfc49f84c5038a14d40ee8371097225342628945093e33142838346897314ec3ef8945093e05bc1a589a5068e1f6439486ad09060f3c25c4cc58b3a15ec22c889499730e9c5f7458b92660fa424f82bd0b1532c65ad8e23015932861bf8c9d885a1b22300c2bd0782162e49983e7098a1fbc1a38c650752333427786010b1608ac1898e0a992728b42ce8a34991f11a41a343f19c3a2e4431e439f87460fc41cf8dbe8b2b14d42ca4aad893e0d1a3f6c3c11b5e015a245c355039e30bc2458aac8b1f01fc3f640cd807609bc09d80cd0b1d32361f081210ded03b608380ec990b323464288c2991b01e403988b4990b01b446e4c7d803e08ac50a8aeb152607e415787a097cb0a0c5f24c6b852601e4039894091bf01cc4c34129825235f23f6c8df0fd91c0e3818a2e98a300e40e94c2d961222a4314807500f6250a4e8c9d100f201cc49b49d192aa01b44e840ed83de03b2609c9b1135e0dec1f0842b07fd302e014802714bd301e08789e697f717540858a4e8ae723d4479857297ef249c492857297eb2fbc2d98c02904710dc4114bed827e007a5f5c08b03750e8e1f8846b074600725d7cbaf18be31da594c7e706e11dae594837083833174367823b038208b204fc01f061a3724560409d8302))) (q (ReplayFast.packedGroup 6 0x7cc410812989ce33145a140d18152181c1fb85f0802b023c30380a918f2005406885f5025217f42f285e1053210f421a820f043613b43a4827b0a3621544538af903121fd42d28251073d083e14c85e5003e178405486070bfa0b6431b869101360bbc28d885505be0b2430688610bd62b4a04dc23f04ae026a094c0d10bea31e400a86070152083c301860705ae18841d48627025222c2107c0a90a3614c2068cc79002a023c30380a901a217f431685e5003e17840548607041e086c2768aff0e9229ec13d8261108e212425084a5109616943d9420f815231e4519823f04ae0b64182820e81a3023c054893118f2005411f82570c0e090406883b5076e288400f87a3168629ec27784350b3a11f4298889b15fe09ec3018261089d00563038673002a17d414cc0a90a36186200ac08f0c0e02a45198b490bae0b4c258829905b218dc34880150b9a2b6200ac0a91262005457f83171c5d0b6630386e3073d005611f82570c0e00542d842d386f602a410f821b003e0b4c57f420f815224c42f2801f0bc20b1457f820f0d2218dc40542c588fa167c583429989ee11e430384b105320f5c15185ca853313dc23c860709620b1417482a305310b5e30388af0c4a1874438812911590b1630384b109ee0ba444f84790c360a8c44e42419a0a35ca068c23f04ae087c6ba8d7b1535023e303862308be188c0548607011e17f429080d10c2217d416280330c561bb420a84110f3233b4276863b04820c9c438424184820b6414942c581a2148404786230c2217d430385ff015217f437285e5058a0b5a372c60708b2188a308c6070bfe02a4308462b8bca1162311c0a90c0e023c2fe80d10c4600e45b78b8103a613b419e841718be1e8c1cf832b16fa15d2311c0a90872148430c85f501a21846176860f945601542a845ff8bfe13b45b745ff80720cf42088458811f148421c808f0bea02a430c860708be02a43ac8618811f148406884390c0e02a404785ff0656117c1eb45ff88720344290808f0c0e02a42ff8b8308b217c22ffc60701520bb401985f10dda188c390832782ee2eac19345a3845613da047c08f18a215ee6228c2c811f181c054857b011d15fe2778a2106790bb617680730c550bb66fc8a1c811f2f4c30380a90c320f5c29885f30626172c2ff85a305da15fc178847917de023a298c607112e18641eb860902522252290c0d10c0e02a41fb40d181a210e430380a90a621b9406880a918f213ea14cc60b0c1e226a094c57f054611e46b940d181a214842fa8129087213440238607015218643ac85fd0ece026c0b886071aaa22b430882990b3a1d923b3c0d10bea148405486070872116430c47598c0e02a42bdc6030af605c4114427588fa09d22bdc607015215ec2d485a105060a042b083c108ce0d1a308c4e7167512a6012800081a314c409484390c0e02a406886110bfa139c2548b3b0dd912a627384ed0c0e224c2bd8895073e094425487de8c2310e42988607015217c4308862302e21c8630380a90c0608a2311c7a30af605ac7134611815210e429886ed0be3181c1eb860316e6172a1ebc6070be1034663c84d1008e181c05480d107ae188c37685e10b42115c0b886108ddb181c22c46238c0e134402380a918f203441eb845710410f5e04d85b081a3181c27b847d08f2034422b882907ae18ea2f8c6030be1115e22b8af514510ba6174883510d104a621c8607015214c409486230dcb17d422f86188c4704a410f80a916de13ee27d807100da31144c244fb89f628022ffc2a3173a11e427b4129862e087c12980a90bfe181c25886230251184630386110c751b8e2d282528d3b117c71c467b9b7a303473146198c0e18622e6c069188a26d227dc07716c1108e0be81f90b9a079a175c23f0c0621c4433823f04790b762908439070617d435686a709f61b1c34f848318420d1c1b58422858b05ac3cc817110e20b6416e82c5105a22bc17588608c7712c4416462d886a2d0a315c0791295005611b8b371779000613081f707ca005415781070dda19c4000866c8c4716942dd44ff898213fc59946198c0622622ffc6070bca35d40a1821f062e35f42ff8b97045113fe37284fe853320b4129829910e10b4e014820f1b090a66169829910a9143e3e28b570fe90fde2ca850e8253087c18b84b109e608a42648b9702510f5e304882a811f225c424878d111a0fdc04789f4874b0f5c1d245b198ee2d7c2d88c5e8c27104463b46119052184c406439f8d3a0e7c308862b0c3222b2308c39f0d3a21c4308886c8c2f0bfc5bf409b843611f463b83af14b6026a306c7950c221e622ebc42f169116ee3398459073d166620c8175083d158e10d863a8a1f146c2998b1681ef03dc1b844dd8f4631da1eec44307b913161bc8a8c895f0de42dd436d86f20db2044c3e70111115e15f8910881f2d8c30b43a98c421372174c623095d064659a8190850f07ec524425b850e096a0dfc649037d0ace28b82e881cf07dc073425b85161b8a051c5990cf5005e00b80a311790346151860c815302a406880a90bae0ea4113850f05662afc2628b950ff2134422b827f050e15c402388e104b6158c0f084ef003e2fec499840f06d1115e054850f14b630ac05484570a1d0ea6054850f098a296c58784f109ea15c41d44457961e115a30bcb970eb2) (q (ReplayFast.packedGroup 6 0x1d241db8def0b6a11942c142d7804e381a15ac2b5052602b450c8527188a24fc1a786d318650b561d58c8c815b0dfc149806d188a266c1f0842d0a4e12bc05686b106921a7c69b42b5942a08041498b13024617241f081b1188a265c010805d0cae1adc1ff842b162102b62e4812301590a561a48c32834b10941df825883132ed46ec4009834a01540d28295031200245c182b4858b33fc26583eb1a8630ac5e7881101110a560c48009052a0ad603c8d888533032452e4295801206240d28295002f005c5df429580f22722121c23d1bc6373461e41a5988a00240c4807300f225220c4c18900aa06920cacb7119ea0e9c1a486f6831306540d28189059506560d2818900122efc29781dd039e0d24236845b0e161f7c14a8ac88313069401c800906ea14bc0ca81891a8601ec03c8b81195a162c4bf80fb029e0d2c4188df2831306540d280090a5e0dfc03d80791a7e162c4c0818912fe0d245124195834a00242978bd516fa2e0c5c08b6f02d605a40ac8079037a219412187df032a316c1774295897e338a0d2cc45034a30b212ec349054a0d2c4ad4203885a09720dec433085a26e20d2c00906ea14bc1bf807300f225141a581570f8e24e435483e51631067e1188820828b119c5948cca815b30cc5f98202801302b402a80091b1e02b45df8009015a2d3c5c18016817711540a1831b060a230444740ad801231146f58a30801314a40044057836a0db2004c14500122e0c05d81450012348c00f8057015a26c40cf86d70d6e06945be8958834b0de40908e7c833f007c37389b0815b02ec0a280091a46007c16c8017169615742e481c90fe620ac0cf8b7710a621bc16a83ed0f2e049c15b40179a4600fc5ea8b7d17022dbc0b5816902b2005c0cd801d176a022c1a3856b170e2f8200bc575071e2f8428586048013002405d8057028a005c00f820b015a238451a88e3128628b40e484550b6a275406482310f52185c39b40ad828a015c05d8009002e007c105837d00d626dc46488c708aa16d44ac801f023a08c43ba812b05ae25aa00bc01700d626dc46488c70251005e4708a3511c604a2004c0bb00ae051400b801f0012250c4d881230b92304c01dc6b90db21b9a004c14500ae02ec00b806b003e28bc1f088e311c207241058a2d06a210ac00482310f522084485816b00760e8c3ba4009945a28bc2e481b1077a275414c83ff0192008c44186b50c9a19840044017837a1c0c1f081bd036200fc52d8bc1052a09bc09d80ad06820d1c241806b146a0c6c0d28a330fde36fc2868a710f72021c04180b10b9e179c1968017054e18f214ac06b145a27540ab89e704ab221c3de41bd857e06c401f818702be26dc4a188c9118e26c418d820d07c226bc727895904de04ec0568347090606944da8489056a25ac086877b0f0e0a5428682550f321a3c34c830e834b0e0c58c8884815b2ed405680b4817714a405d41a186360c142ef8143053a373a05dc05703ba2f5c0a280bb05b21ea4480822c8177015c5eb81dd058a08bc3d440578a5206841aa803303ea069419d8341176a02ec02b8cc9032a205c41384a7105106961aa8341176a069461741a186aa00cc1a08bc7176a06f40d0839905a60cea0d0c1a10fd90c1622a85df13290b4e2b08c04853328bc4ea83ab145906c61be8379145d0516294857b060a0b4c4be8ad30392051414c83af076a0edc06c8a5901921ca40ee890b0e9e350c1e0875d003e1d441e581f50eae1cdc20981b0853325f40e48ad316de2dd417780d914b20324394414592fa0724569845b15aa0a6422787df12162edc3ab80c914b2051400f820b0b92208444b82ef07f316cc5c742d38af60c141fc8039170232b45ba814b01b20b4c00f83070e820c940ae43f98af60c1422d8823089e2dbc69f81ed07f1113e0ee8bd70fbd0fe600f8075136212fc73743058af601562a88a2b16de30bc182805487af0dc41d4c8ef068d0c9e2a883af06aa2eec2c488bf1c9a296c5e7860e860b068c24542ef83ba30243b740d591ae0352175c2f70bc50ba61f08379085617241fc42df82261c4a16cc1ed04162fb456840ad817602b206ec45502860c6c2ef8e0502f2191415480dc85af0f945fe880285a737144ac82c9818e37144d742c5840e08345034299904610ac5694251875e2044107c4cd1025073e5b88d5b03730d0c2318c468363067c14f87168313296c01c88ab16e2356c1a08343037216245da8d9f07320f0424081a5171a0a0c42185a708b611b444a887909661f7a0c0c19b0ee5036e0198355039e328c06d41298bbe30ac01f831b0b02223c22a83e907ce3054322847f03020a745c581b081a300fc2d985ef171e30a2047c23f04ae086c61582c4802b023c30380a9002a0fdc06881290bea186421a81890bfa17942e885e1003e0b24107829918ba0942164c1890bca007c2f080a90c0e17f41fb84ed0e920b2413d885515f2098453a42c98312179405486070bfa0fdc26e839f16220c141754299905a2c441048a2c84a307745eb87f4841f167c5af84c717ed0626054860707ee186430182d6825303440548015011e18b40548b170c0e0fdc29885e5003e0c244328637112a16745a140d18152181c00a83f701a217d4339861881a302a4303801507ee023c58b85d701a20624519812916dd062605485d70c0e) (ReplayFast.packedGroup 6 0xd1214dc4f907e62b340ab828309ee0f0424f856b0ada33bc566828307e613e40ab84f707820e642b68bb5077e0a041c28c77069e332c60f8343003a0cc4579867305361a9c161c69f09650a6e1b98d7083970bdc14d817882a70a041418a5b0a15012e03680770702072c28b804b13ee0f744fd404b8a2e134411b8a5b07020fcc566815702b20c7415b843f077e0f042b0856b0bde061424881530aa2172416387970f121e0c5fc829b049a0b0c02541858f72061221fc51704b20d0436383490d5a30ca0e5c3f3070a11ac4fb89ff13f60d3421f81cb0ba6055406c89cd0192148622d87148397130452d838106e635c435486a709be30c473b814f13e6056c6b381cb04d615e2235c237070213e41f98acd02ae056418e82b70a4211ac27b83f302a612441df83c1093e15442b083990aad11ae2358a388aaf0dc463b827b0a6115464e98c9d13c914c616784e7058d14860ac8a5b09f20fcc285c7b909ff13dc0c2c03d176a0f0400e856d076606141358cf289ef0d1c270cccb11de2ca21a2c219068a0ae65c68346851701dc4ff4145851603040a240f7857216f407b4345807a371a059c03d17de228413a8345016513761418281183d131611b815b183d130e3338d98895b170c562446b93da14044ed43dd869a289203ec07d04720f74036807708af2804652891b15790f760368077017d07961a18039194a356c030846907b902fe3fe8a0080fb0fcc12b823900da01f456681e5014308dc0ab8039194a2df45c0846b003a02fc050834718e233d20f2c37f046e055c1f989ef098612244ee8a2901a609a409d80b11a0605160a2834680fb01b40ab8acd00fa32940e88a4313de15e4261826b13b901f60ab807d16de240463c8b7d03da26a45578b0515020d9c254407d846e055c5668a5b07e60e145078a4313de05f423584c313ba00f4262801d1452115c03e82af03ca12b2262c21f0f7204ec1348e2d1c8e35f2261c501147512ce1bf842d1935122e24584c4896331dc23e84e0894f36643338a72852b10b462c86c90bb20efc3558295068112961f184c11cc607dc49a83670d25122e1578746891307fc1b643058a4e0c12232c21b159a35e418e81d101a609ac62a8252889f055c15e43ff8bea2b3a14fc5bf06e105ce14f817300a10826104820b14610fe60e284710056312c59e8e3e87eb32ec1f6c6511a950b6608388db07ca0b620cac42d07c206521eec0a100390f2e2e4843f06090ef62e285c716410e261af8e4885cb0d2c1724321864218fa19dcdbf176a30f2193c5f509fd0c3e2ac80a90aad0c161ba838717a20dac69a838c85df071447842e5887e0eac1f181090ded0a46189829085b30abc72442d5869610fc16a42b580fe1f22159c2410ea621e2138c3550aa228ac23c8a26840b00a4102805c839f2ed4232402f805e002405c8b15039e2b1c02a80771339073e5c18b151642073c01c899d00c22df40938a69152e140458e41cf962a2c845be86cb120229a454b8b1d0b1e0a4a05cc02f0012286c58a806d188a2672017c00904ae00bc159803917022dbc05c8cad14b605740608c53068e378c23486bd025b066c67a40b981720dd41bf802f170203ec15980090c02116c02a890d07c2073c03b89990a4e0d2c0968da4839f0f841ba837f158625e41a68527071a04b638581950dee1aa423783f4817300bc5b78b8100720acc0048ac1017232b45ba814b1526298c14983e5174e01fc3368661188a0b244cb8e430cd22bac1d3815d19ea066c62940b985660024560802f170203ec58983790862116c5888c45132e032c1a880b914c603641d58cdd0e861d5c3a586b5065a1a843aa84a107b902e65c08b6f05423114560812d0d9e057414980b912461cf2096c90f0072095c096808515a2073c67a81a717fe119417282710985073e58982b50f5a2bac0e781dd17ae11c419687dc856b0a4c2e4811b07f21e3a159c02f0012014c5c1801682530d241c4868a81b71c2c48e404f88663942017c02f009e30b206ac0cb0469013e017800904ae00cc1aa80d4805f00bc1ba837f01b6002412b80530636311402788dd127e285c219834d0252149c50c838d07c21ab435386c70d3e05640ab842513c60efc280834704b227442f38a1d027609a406987ef01620ecc1dd8c030b9e2f3c0d0c5bf05f5013e06d800904ae014c02781298bbe0c6c2c981290341013e622802f06ea0dfc06d800904ae01b44cd81bd1332055c1f08967021a013c4e880dd8f9e3372027c527027600f4027813b190a1e3438086f702de0acc1d380b105da09a4641404f86920e241a0878d176a340c5ef402f8af6002406d8053005e013c589888f076e0372027cb1107c2265c50a81571526043415a8a630f7a013c1ad42b582ae2a4c50a89970042243c12b813b056a29c403e8d4b1746325a15aca1515d62f5c0ee8213045e1d8a017c009142a036c029802f01762c4a017cb1106aa00bc531819f8402393a06dc00900a60ad40cf80db185908d65618999018a29920cfc2d9056a0a4c177823503fe149c22a819f142d08d60ab8c8508aa0dd41498257040201b44b3810b13321bac21989d1027a16d411a42ef864e0ad20cfc433033d0b6615a857b142a0804487829304ae115462289970042055c54983e5021633843288b5b06b6325c531807d007a))))) (q (q (q (ReplayFast.packedGroup 6 0x28444ef89f1019e00360e380c90019036e10f85e502862cc2006c02501b60034000408b875e022c1e0801d065e0d02145c5db0a9211541594275807e074454241a5807a0edc3a4813d01a62e7c12f8a6c814b095c1458a430a3a0dfc5668157009e0a0c140831d13da283473f84c107ca02941a38acf090612342fa8d2f0ad229140f681f7089e11544d4814303950136020825700da1344026804f09f61344027834f06ea0e14040851713f602763e386ad0d8e096401f8c2b14b62ed46f48c1506e2133c2b58d00809f00fc52d8acd05060a040e88e7f068e2e344778ccb16d600741b8809d153901361c2804d10b6020448d8a0e809b0dfc5668283069e013451d804f141d013628b837509a20d3c73f82590dba1b1c26f86ad0f8e369c504404184ae06940368a3f0082282c192804b88fa31dc10d803f14b62b340ab846503a213dc070831e80830c9417a8a4109822b340ab828313d60f9413a89d909ee0efc0e38025069e0e0447288e9146e012c56785f90bee03241e08425072e1b1436086c70c9e1a8427e804d07b6121c24280410ab50c9603b89fc834b01b41c28a41010227f40ab89eb07ca0d3c28b838106ea28dc02587c70d5a1a9c363869f034902ae0558d7c8623147452342f58a3a29020cac5e5043e2ce422f81950b2d0b4663986030bba0bf204cc4290bb6152404c81390936288473642cd876e278214ac4f514b631b211ac41f14b63052116c82f0831065620e8421105e0cb419f40db80fe041c130865e815b10ec21c8a02814b10cc51c404b886628da00bc04b002e065405680a512ce10b41c280a9133a0bdc1f982cd02d205744aa80c101b60d1a052c3850152267417b8bd512f20f84216837f014a1aa435f8e591b4902963598ba91a220a4c3d680a4815b012c1c281950152005c4ce82f71186095c6168c83050608ec1168967127e0fcc0b480ad12aa0616189818502761ee422241958096005c4cf823505a2259c1b9838100720a544ce8517097a2e0407d8b6f03da06542378b0b19f50a560e9829505250b465c08039118603c611e815b01e22a82166cb7d02d2255214acb7b094a261a11ac04b002e267c1c0822d12ce10b41c28c2d07e60d344e88c4d09ed08b61c2853e8333040c1f181ff0915005e025801682d30dfc14a412d8e7e0b4439b40db870a02a4283850d005e181c640859505e9005e00b838507e6116c06d8039046a0c441a780a904ae018407d812d00ee2b0c5638a5507560dfc1f082f70ded04b601c806116de0a8452d8cb71b721b3c0ae801d052608b406087ef064a066c0cc82cd0b66218a06dc3cb002f0c441c280a914b60fcc12b80db00722df45ea8bbf19062dbc030828302d204b41a385090a0e14341b88017005e0e3c5b185ba825b00e45da83c1003a0e6409640db81b6055c1b644458fde068206dc31104760d3c1c280a914b60dcc1f98257190605640c287ef068e33340178607088a11640368a1b0b2a0dfc1f084bf01b5068613480b107660eec6018bcf0b660682235c2dd1439111e08d810f029d0bd6017860708b616ec2e5832b1a2e0bd456842d185a21d7a11ac3f3070a111c45240d581aa08d40648a5486230c4421fc03906090f764778dcc860b351452d830486230c441e5c38518590c461e5803906210f2e0ab834d06db01b44e88a170a02278a0c4c03d03110d3601e831194b60564182c23d1bc60a041a38bb503750bde1c285110a5600ba172c941127212244a4401992ca00644b88e37129d0a6e014821319c10516014879a81e704341f1829a8097012c0a28b6f007232940f28c79047207b410e8061069219d407d842d02c203cc2e4830481e70dcc4e3838101e5058601c8061047232941a641458472012c12b816102890b561c08939128a24dc28e82e485872524040893a828b0b0c1f9814482c3095c02582d504ae0b0c27d82c305ee05841c283cb010224ec4a8819f12fd058616182f706da0f740ad8a5b1ace08dc188816101ea0dc4233834707820e6463b807112a225fc4bb81f91c9d0f761f98e19023e25420b0c38507e6116c06c8381085a1e1438a816112a225fc1f0851d07560d2c37b436d870210b44a2893712760f8428e83ab0696045437b42d5858613ec161836d05aa24644a042d585aa01c44bf89511c66393a16ac381128a24dc28e82d486db0b0c1c2836d0a2e02044bd893b0246346c00388fa86db0b0c1b683cb9cd225221b6c21914b6359c1a2ca5b09ba086c23e84b104d6093a161c3f302ae054c27b83bf05862584650897285870fcc0ab84f7077e0dcc1a28343069210b416186a71ae1054e0ab8153159909d60698274853713040fe82af06ce1a9213ac281050613fa04ac0950a4e0d2c1e5896905ca255a04ac9bb012a0db44b640f3935225c42528990816b296c0c8407d807a2fbc0b282750169012e1f9807d09f2012c5b78039194a028463c81ed043a0184126824901f603cc14d834d81e2131400e429b87020dcc14d84bd00ee053c61386d119f6284c67c429b8a3a01dc12384990f7d012e03e82570536012a14fc5bd053d0d160ab84e085370e1412b829b07e6116c236838109f20dcc0368077057227ec4e680d9069a032426083e10df6147448e4145828a057214cc98901960a6215cc03d1b72007417b815d01820ae217bc12f02b6) (q (ReplayFast.packedGroup 6 0x37d46d9409d80020e1402780a9002e2c8400c809d097e24345b78b811a7e2df45ea81ed01f60a4c53381cd152902760008385009e02a400b8019177e2432027c019007200041c2804f179601dc5ba8b6f170232b40a5814f0526035406c82a1013a2dec2a98af1049d027606c80d50526295455880bf04c207740e3871a811b154c01786071102180c22f832b073d013e00c8001002e2c8c486804f00db00e4121404f95da2f5454a890105262df46958a668033000400c83850152095c52d8c2d00da320c0ab8a1b0a4e0d3c4f18375123612fc1bf83e5140a285c3e384330d52247433584df002600440778cb3192e0ab415781ed01f60a4c1898614808330ac25f874908de11dc26b8c1503fe2f3c1c982928033013c00c800104ae022c03680411435022e52d8c2b007e322463b859f144231941b88de9017a2a72038c70d1239013e00c800100820e1412b8a5b185a01b417681571436278c0ac83e503ba29341a78a17170a10cc02589d1019201fc0278d7106c22b3c2f985f500a6176c22a872705fe05b44198da8809f095c52d804b142e10cc4f183e506fe1aa4353846b0cd61a7c0298c97084a176c22a80fb077e10841a38b8d01150136698808b0259012e1ac82a4808301b41c2837509a2154c05c834f08d61dc200cc001002e2b72006c43907fd002e0208e4a800308e400580170002003400c8ca500721be4025804d18f232b433a89c71322257c0738970809b012c01c86f9017e2e0c06c8b6f170219d40f28349049a092c150804d009e0a1c4c9404f8702147402780c702c639444c6404f8e761d04160873e809b0a1c4a9404b80721be45c1898512a225dc4bd898306ea08442388d5d0daa124c34440198016005c0008b75001b08e465289c3131e02844c08381137211340f28c79069239444e0400b8472095c00b800100960064026800b09f6296c059800d070a013c10f85e5032a04dc41783711442069422f854915e60c6423c827905060572027c385001a02b4733802706ee389402e86530d520ddc038897f0a3a222a026c01900160ddc0068a5b02ae2b3405984dd05060134045834901b6389402789ab0ca61aa40468d710dd625ca027c953129e05144ab40198016006473480190016013c0388984809f149c1bb8385010225fc1a58287013a25da00cc00b06ee003400c895f02ae25c402786eb03f22d7200cc00b06ee003400c896102ae1bbc4b9401986ee055c566804f05060c7473f801904b20d1c36e8ccb11de2ea42b48371089e0f7c05286e119f611c44a94131842a0b5a005c94b026225240a9893b116a1474059893d0702003449b8385128a1134063800b1282087c2f28195026e20bc0ae837101820ea2005c02b02fa13040fb82611cee34bc34284930d42002c0c54153898222d428e8157127225141f2834b08660a2c56785f5129904c64a5838509a20b0c0278287127902b607d81951c350266615847d1799023604c8433137d0036056808d02620034734413192920036644800c811b02b4046825d0e920a9409e815306ee04c452d86cc826304f44e389bb0a3a2b343e380d305ba29444e440ad811a09741c284d106ea090409882470a4e01c415c80ad12fe053c4bd87c7040203ec72b42478586252a120c4d10e922b341418b6b1cfe0d1a0a9c13d0e920edc45a894901b611e403ec47300fa30545da8364826304c4476404b8472251c1bb82411382054c4ae80711302055c4b786eb03f2012c4c74153928e054c03889808483270c4a38377070a09044ae80811302055c377896e8483270c1c2808102a62602000c239000108b643e827d1cc502fe13d83b515dd0246130817d00fe0abc66786850cc2124c73580908003000400b80be843b0b743e340bf80b22dbc6528c791702058410e82a1049a09241168b8316ea0364120829900ee02fc123851d0e51090603b8457029e145c120827512362aca13ac91b156e0324127c2af0e7d090648d8a52845b31e465280a1045a01dc571422d80ee246c55c4001847200020e5c3b707d604c41738c94809b2b341a1834105060a04612404196ca398a000c017008201340368000834b087c2f2822c825b0d0c5b58334815b36e464340a583da38c40a18809080e072a000c25714b6029400080ad016730ac644859f011e086c23e8275049e135413b40ad94b602b400680d9025a13ea056c429015a176c2a480b3048104b6096807713f504b652d838505660fac1b88a21025a117c18888a3073635543ab888d07aa2252096c2b314b60fac1b88a21195613242ed8549034a147403b89f313ee273466381c7019204b4124872885670d3c52d83850566087c2f2882f06e21324510841908be152418c8605057a2a2431e42798b4e09e431e8c7305f10ace52d814d056606962ed85490166107c12f8e2707ce29ba059c3b5075e288463284730271003652d803d076e1d2473a847908e63194043801d068a02ca000ca5b04ae2b340ab8283069e069413a84dd0116036c00089dd145228ec507800d13dd00060ab825714b62b3414181a504ea137404580db056e0bd41c5843313ae27a450487650872008c00082af147a152438442f594b6055c5668283034a09d426e808b01b60d3c28e828b056627a451e85f509820f9456742b38a3a0acc16e85f51ae20d7c1b08ace8567) (ReplayFast.packedGroup 6 0xbc40b942c5896a0b12242c02313450d760908a8a80ef0de403b40f386f603ca050cb830141063e1ae818e888f2db42234009847e002212dc28104b5065e0cb824a88db14e4054446b8a7a02a20dfcc45037d11961da881088af00fc42141b38f462d8c3b741af835e31ec0d9419f833e0ae2049ccdd0d621ad464f86610022024a0c7c007031d113e23c83bb17dd0ce63218c750c8906e61a98cfd03720ce2201c37b16a50ff6201835f07f9113602d879c888f2e5c3d180b0841314542fa820882630df409843cb842a338216fc135003e0b7c13d85870b1a365a164c3cb05920ae2104c6030ec100060008208836300040d842eb80020baa164c00105910e8e00083a2888b0004491443b80022f5a21cc0011815027e000809e88670004649442d80022ff2213c0010ae510860008974883b000433143ff8002203a1f8c00114c10f6e0008c8a879700046e243bd800236021cdc0011b0d0e660008d6e872f0004463439380022d321c7c00111910e3600088fe871700044964387800224a200fc001003d0e1600088e087030004519437f800228c21bbc00114590dd60008aa286e7000456c436d800223ca1b2c001125d0d8e000892486b300044a1434f800227e21a5c00113cd0d160008a34867f0004493433b8002241219ac00113650c960008afc863f00045a7431180022b5a17fc00114f10bde0008b1485eb00045a042ed80022c5a173c00116210b960008b1285c3000448742dd800228ba16bc001168d0b560008b3e859b00045a542c3800229ea160c00114ed0ae60008958856700044ea42a1800223d214cc00114b10a2e0008a62850f000453a427d80022d0a13cc001136909de0008b4884eb00045a8425d80022b0212cc00115b509460008ad4849f0004569424b80022d12123c001149d09060008aa6843b0004554420380022a3a0f2c00111f906f60008aa4836b000455541a5800225aa0d0c001152506660008af8832b00044d84189800226da0b6c00112f905a600089ae82c700044cb415380022baa0a5c00116010526000898a828b000455a413980022bea096c00114bd04a60008a06824b000448440ef80022852076c00111c5039e21a85f50c31035660e8bcb006e2642048c023012102fe2ce85f50f390256013879a80c3052c030407b85260ef4029407985c2033a03bc3ab1cb901ce0a4842680e319fc3f440478bb6115420c40418a9204e200dcc6904f60ed4676400d82962e02000cc45000201cc03b8047000214bc11f837509a20e1452d8041185a22cc0ab837f12720f9400684bf050e24f401f801b128e210c0528349005e251430384390b3a2204038401b808201dc0068047050e24f41c28001047e30b452d88b3190608ec0ab893906fe056429784d105ca05a414889370f7204ec00d400d80ee01041c28001047e30b40ab893907ca011c29784d1129612f42a9800d005d0106000807b14b600e44038b6f00f2035402082c51706060405f4041800201ec5b78b8101f6035469f82a101ce2df45ea816b008201dc0de4041808e12fc0f6807706ea02544d3896f06fe01041578706812b07b403b804709a20dfc04a40e7970203ec5b781ed000201ec03b80470a5e2604101897b097e0f842e48129070d035603b8001047e011c2688bbf050e25da05fcc2b100e296c1288cf4803700fc19d8bc114b6062400d826504d60d043f7832d0342258a05cc14f088e30ea056c23f177d02364778370808f01dc0008047011a02b45c18d88815b023403b80011b12023403b8001008e14d44e08b7d17aa257c0b48970811b011c1c280a900f3000411f843e808f01dc023800100f201cc4a44079811a000411f8385015a02e4616807313a2055c03c893d128203b449c40798bca050c0548d4500f20d1c54883c08173296c01e82cd0096005a056c3850152000411f8c2d00e6055c1a6894b05aa251a052c03f1856296c2838505068e0dc45da8de9182902761db813d15bd02361c28001047e02a4045c03f048501e60548de280ef01e40004067843e0b442ee854907e22bca027c13b01a609a4092404d855e07fc1b1404187ca336200cc4bf0331005e0ae80c1191e314a000c0010082005c00c899b009a350c1498b7b133a013c0ff803904ae230c293884306920dd45c18979058a26644b3844d02022dd44aa8a99036a0e32027c0190002005c4cd8041009a2dec6a18b8300720e14046404d8082000400c801713360e14026899f01520b2a026c0010032261c00b899b00822e0c4bc803904ae01344ce8067119e25541498cad01ce259a026c001002e00644cd804109a20b2a020c0010032230c027803f002e266c026838504ae210c1a48c2d02ae259c054899d05ee24fc1bb899904021f1c37586a912aa2ea4020404f800200644c3801900020e1402680a9050e2672026c0010032005c4cd8257009a013c045899c809f000400c893f133e145c268804d007e0ddc1c28553078a26640178349043901360008019002e266c49f8377070a30b44cf804f133a230c12b815700960564026899912ce274428e83491111013e0008019002e266c49f8377070a30b44c3821309a2055c0ac89670dd625543a482d316d61fea00cc0010032013c04e803917960e14054834f00ee2dbc5c08cad158e2b0c0a781ed01f6052c1ba85270526))) (q (ReplayFast.packedGroup 6 0x54c33d81a0800702e4138800281e3296c07840038172007c0018c2d00ea2dec15c8279029206ac1ae40b98006311403a801f185a09e465b8d930349000e030834f06e60cec05c8b7b000604860168ae701e2306a001c01f053205141308121075605b406480030357074433240b980c20d3c1b9801f196e053c46d82af0d0e176405c406d86e6232c188406180c213d46228c1080c30114584402580c20094036890105b90096030801b004a0d340d58c4512020d620d5c90102ae0acc04bc255069500960128061188a006c04b81ab066a058c15c820d1c9d06ae1bd802100d6092c176409782ae311404b816302762e640d740978356055c03582f70402008404b81a0835f00242a9802f0c0e110422c878c812f12f41bd810d19c21944045c383184d00a61bd8b2c804b0184622801b17a600a401282b3011609541ac4025804a2f4c0768190804b2f4c0778c4506b20e04094802505662ccc34286610f7a022a012cbd3188a0d6407781290386009407683850702113c59981ef0d0a124c158846f17de0ecc636815702460dc2014cc45035e0dec030801b0052025c27a802104960b840c84097844a311405a847d18ee00fc1d3806b0572047c01384c103e630e432c8655126a19840f3800f02f6025a014c2070051092e145814181920eac08f8092805305040a9802906f604342608422840f0dec622806b040e085e0ab8b98840f0524102865903a324d4599406d85ca3114036408b82ae0d2a030c08b00c106be13c81ab80d60bb20cec0c9012506660ab81a480c3007c622801b00c209e4176827700d60e045ea8b7d043a0b0c03f819d0f790186030801f033204e4094815317aa2df410182b50259066600f8c4503320d645ea8b7d034a34ac15c4199803e066421f817d03ee009407782b303862ccc1308d26833300f418241238fce127c5744061803e3114030812308060dec32c800b126a2ccc0a0c15703410186622806082470b94036c06b032901860a9806b0291006e13e801b188a05a4030805b05ea01b41278081194a337c5ba8199003e141c0a0406d80da007c66f837706fa080466f837706c62b340ab83750dd60a1c13480d3076e33aa036c06d033232941bb837d188a05a401081570a1501b60368b8306ed01b61be806c80b7018400d827d00b606ac6228ca506ee048c12741ab8356074466f8376835706641278c4502d2007c0d583770a0e2dd40a0c375045a0a1a02dc06100360d8c02d821b02820c5c2f281430602099c566414184360d8c19f803f009611f463b859f185601f663f81ae80b7018400d814106ee09f40cc807d062e087c2f281430602344c168829d049613a42fa805b0f3e1e2c30f879c80fb006c030827d003e0d8c19f815706ea34ac03e828680c3081c0cc801b00c232941bb406180c2074612781ab988a048e034816880c3081c0cc827d00c20ddc5bd848b05e9018600d820703320b5413e851d05ea018400f8217007e0804622816900420d8c566815703a2099c1ba81ab02f61432030cc4502d200840918d4b0ca223e4030451d8036081c0cc83630a3a07f4293451d8036081c0cc82d506c61474293c01f08fa351c566451d86f631140b480210246017432881571b860dd2103c01b188a05a41038c7905ea145e6d38685092607ea245c2d509162f541ba821387061222103c01b188a05a401282d504fa0ddc10382f50102084c127817d00c214360868b671a95081e6228169040e01a4127420785aa006c6228169004a09f4260817d03f2081c00f850d050e191c61c450d843e04ec03084c106f6043402e86fd1985081e1bd806d801601860ab8374803709f4173850d06ee01b45c1824f0036350c00f8527195e364c1ba401b80da14341bb803900c20b9c28b82f5033214341bb806d1706093c01c827d0a32007c183820718ba2dd460d8287003605cc2a98cf680db01b416a42078a3a093a036c2070a1a01b41bb42078a2e0bd41bc82e704fa06641038b330d021b4423886f48a2f14341bb8b7b0a2e14341bb82e704fa0664297824f00ea05a45ba88b7195e14aa297cbd317aa2df4295c01f06ea34ac1434517988a14341bb827d0a2e149e12782e70a3b01d40b4451785aa0b9c5e98bd516fa007c1ba82b5050d14361738c4500d605a2285c79b06e9141e0cc824f16ea0a1c06c82c905bd121e24381a48a0302a417a44498232295a186c55d0656014c1868448809b0134244411382262a0a27fccad029d01f622783b70e9204f406d807c837300e42b781b889fb0df44d54487890e080a27dc3ab05d112be288852d005d121e0de85c9090d0b362e285c9059908562e48215079619e432b836b0d6e12ba27acc4502c5138635c86d91b690fb661383ec89bb2fc467f44cf96b212ba265ca7d06e10ee61f583710772278225ac5290a66272224ec529063d0e46683835307210fe60fa83f881130fac1b884cb08ca022426641fb88e207ec24e44b3818e032c49b44b1804a008c4e7445d803206921c8c3910a821172252c17b1765126607f81111495124601e835319fa1ed469885ab18cd040e081811906950a3e1f9837b03620dfa06fcbad0e9a0a3c14280de807700ec03b40e789f2039a004c5110a6e0022246c1210909122e480801e890f11c401281c710490bc609687bd040502962b880a482e7) (q (ReplayFast.packedGroup 6 0x2a419a838f072e05640ab81a51732320c11d818500ae007a042c75f0c121d72009cc450025020e21a89c480270654041899b002614e44e040138106266c260838301161b74363865309be369c5958ca5128e0df410081e703d2001400982ad1a961a4c07d80e507be25bc0ab80f91302021470c408b8106266c0ca80190a9a2712041c08317b60652041c4f9000213e4586823f122501ee108818c80ef15b42af847509a9019e03d830c80bf3494139829704a5013e2918d8a803312f400c4029815e02c40418e08804b154c01740198a2a3082007cc4504f1000600d8001001e00640b08019004a16b40508018804b06f413b84c1188a065402f8035003e2cbc15782d703fe07a43428493194a07ec09c4019804a006416e4025804a0b0416e81bd00521bc416b402985ba00940de82c10baa01fc6228195192e19c433689350cc212141d38c77027207e41de402585ba009400ccc45032a055c00c402585ba31140ca8019037a0b7413b823f04ae013c00f83a307ca0abc26081fd181e03aa00cc06904a1003e000801b001e0584012815f0b5a017c00f8161004a046c2218c79188a329401483790032121a014c39304820c941f182af17ce398a012c025014205842d6402598f2017c050831102c2007c0ff814f0842015a007c00100360094014800f00ab0d3c1bf80810701003e00d8001005201540008c450036009400780d900520a3c1b9816d05320c4408f80c9097a116c2158e5e801f00a4007805580d200b66228335010209e2007c029051e00946228373062200f40078219005a03ec1cd801f01be11a41a3815b1b8d00b6622816d0042116c21583e1070600b400f812f0dfe0fd2007c3110892053c02a86590ca224d45ad83e3062203a4007841d196501562248c4515ee05b2014c025188a00a402a834f056612cc22183ab022a01dc1c08c4501b2116c3a580e10c0a1d6c2fa83450a9217744624055805231141bd805502320b2403382b904f20eac013809280ef311406c81550a41019e034805586f600a40128c4506e605b414c8021028100a60148219171a0d1c0ad83c1076631dc2624029804a00a40d48c4500aa0d3c159835906960f8c3de865d16b62e9a02acc4506f6015415c816d034a0eac06380270886129a02ac06900420dec1b98055053100a6012845b00520d3c076834b0886040c01e80670322005a033c01f02a20adc3c04029988a00a413c81a5070603cc00f803d016a005a014c44900ce0dec0ae825b01820d1c6388af3048a01a41b9814f0982022c3588cb90051019e010837b003e01a43cd814e804b00940338157051e311403b82b306b20d2c1ff87c280ef311403b819f066901de010806d00ee0eac0648e4f012608041c9407780da0b0c17f8247097a0e0c1f6406782ae0094622806705660d641a583ff07c601fc3de8d330cb9019e0368c4500cd01b608f810d048d019e1bd8067057209e40d28cdd09820e0c631406787c20dec03382c301ba0872033c4c100420dec1c1805500420dec1238c270ca21974358805d189207e41d38c7705e1018615c8095034901561d5819c804b055c0128055047e095c027cacd009e13da02ac1570746007c147805506fe0e04109834a80ab007c622805504f206941c180f280ab00841f080550f36087202ac383085603cc120802d899e0f2a012c02502760c5c11f825700ce116466a8acc804b055c00f83a3004a0d2c1578381070610ac1f1812306e203ac477866b068e1afc6eb4025803e31141bd802504f20e3c0d2800b0292086c64c402580420dec1d1801f03fa017432880251b860872012c4c106f6007c0fe805d0cb224d462180c2800707f40fb812880030094000800300aa094417280750329000e12882e500de0b72000c02500360004001802d04ba0bdc221806d05160eac08a80c700c201dc0d0813318360364290407786f201fc620406d80021b3c030cc450c5100b600d8025188a00046168a9f000600b403081c306f2110c0368279058601dc10e406d8002000c0168061038607d406c82c9185a110c036822300ea0ae40d28149075606ac54340778756130c3de406d88b61cd2030c001185a018454f814e80c3000c0168373062205b414c802301920eac1bc8109012500b662280010d9e30b2001c00304e200046288c2c801310ec0ee87268007183c00089171859000600f80610006000417680ef04ba0bdc22183790b9212f4004828b00ee1ae436c802d18ba07b428984d8805b000c00082f7003e09742218009051601dc35a866107561ac417684bd06f2058c24680111abd0026030800101de000c12e8443003e0bdc12e8019196e0682000c00300c2007c000806d08860c1c05c8121005a0022090c01f035e070c22188cb0dae1adc03b8075057102e61bf83810566232c5e1807680db0c4403682990dae0eac35b82e88003000c030801f007a02e4221830700020484004cc1b16de154c0b9845b001221920e1c0750669048600180b9003e04840d7c07504f1048603a833504160482000c37f07020004090c4bd0a3239ba05cc03d003e01b4368868106e60c4447c8cb5094a053a001c061000603bc17080b90242000c12e80b900c203bc00f8b7b0516058c011815304c20d740fb817d0cca19f421d818a8173018400180ef04ba0bb400f8b7b196e) (ReplayFast.packedGroup 6 0xdf413c84bd070617d428a81570c060694387869b003102ce14f82bc80f3184c2b1405f80be0304669800c80bf01e401b80bf19a601341ac838f072e02a413c8149003e035422a85db19a20694059805f023a16d415c40d599a6060c66980a904f217d41c180bf003e02cc02f85230b361b7426f88db033102ce669804d00f205241cb838f016502fe6698079009a0e3c1cb81490bca050c1128077017e239c4478c150b12358205fc04d00f205240b48225028617940548279006e0d640c186030bea2e6c05f8163062e103c274859d089902fe11f830e80fb096c2ee88d50632387426481df054e1ba203cccd300f200dc0268359071e00341cb801f018239d415c807d0107055c2ea407d801a030403c801f009a05a405482790706050c1cb838f030e01f410f805f03ba10ec28f87690f960c3c2418155032501f62f28143015220bc2c0841f0306180c3d180be80f3334c03e80a904f20e5c1c7804d00960ae4695819880cb16cc581405f9122058a01bc0370106019402f81471339019604181470669017e06a8a6b194a01e40a8868308da152c2bb822102da0afc0098a7f026a017c15b832900c901e66528a6b01aa020c01b89c11322257c66f8d59194e1ec40be8079139225c408980c104c207dc18582af020e0b8c1b5869481ab0fcc056ccd30099020e04180ad009a13440dc40ad810601340568545112102b60418d070099020e5c181a880cb019420a82da80f319d41494037828e06ac01b8b83009900de0d5819f16fa00dc5d8807912be26ec4c880d513922f546918cd7138210ac4b889a901f60eac6e185c70d620ff203cc1ab006e2ec40568cc119ae34fc093819d056e157403c896f138a020c4d382af0b8a0c2442e817510b101e60568b7903da06ac01b8bb11a7e067466b812701f62df41f08379095a12d46da86d70d6e100403c83ab01fe253a056c0ad035500de0d5823f006e2efa0d5c0c117b600320d4c0c1007232b40c0419f847e061c0a382cb17b60132083c107055e34343b6419d99a605a20c6c02d08fe08bc0c6419580d60dfa0c6c30f087607740c687a9093a014a0c8c4bf1bd903ce2b680871a3901b61ff85d500da0b02016c02d01e5063630380c3061e1ea20c4c4051a060f5a0c2c37b0f8500de01b8ca50485060e6228188830300340af87ba81c3038460c411d855e047401388db07121e6a0aac3b5075e047c6328155074105b60b58576818305b40c08341068603041e0856d199505b611c889102d906061a9816c81ff0abc07f407d80fa05b20a3cc4502a2334c054800103022e040a38b6f044e060c2068b8302e60794092836d072e240c11683648307334c0548001007233d4239847914b62f0460a837109ca2dba0c0ccd30152329c000417394b623320aac1830479054601c81d318f2224400f40f19a8a03c40ae41418fea1fc430487f2827f123c15184b88027004c4e1401186f200446e5412f80ea0032091c1f71aa1040625f83f8805b07cc10082f6801b311403e801f009a04040068cdf047200b2006c15f001a30b2090c1dd08760c3c394400d80fa007c006804c8203057c03e801f009a04041448c2c823f16243884101809a01f400f85e5043e0e5c1c7882f01520dc451089210202052463c835903f239d413c83990ce224d4570410180fa007c10f804d0bca0e3c1cb8c7714422c9a03ecc45020205241c78397009a0afc615803f00fa02a419a8093067a11bc23b8c1506e2047c25d81630a5204840e58089057223441ac4121988a01341cb838f0202052403e803f01260cf408f815f185a06045b7411f847201f2049c45718560ebc232832d041d01f60808c45029200fc0268c2b071e0e5c15f8093194a00b463b859f191211f410d807c81273114026810102920e3c0b1811f0946024a08fcc4504f204040a4815f066a12f40b1820b007e01346168b81195a2dd407d81a5057210b4511411783fa07c40774101820231140264101988a045c19a821102fa12fc08f81a5085a04040f58685126a198432c829b06b22dd41648e450571047e0e58117066a08440b48187057e057c16480d905720b7c13082330e5e354c13d877f01d21584680411782d20e3c1cb80a904f2045c08f83b919fe0ae4475835903ee10dc1c18ae10d0e24d436186590c960d7c21283bf0751047e08b815f023e2dd4616411f830e0afc0af82c901b20ae416f8c2c822f02a40d2810104f210b46c88e62821b045c08d82dc820701a415940ff897e1b9c1f1891481fb134425740f98706148c19340f580de0dca079c0ef03ea0dfa075c11f07e103a60748733103e0f5440c40e981d21cc41e7881c81d30f241e3873881cb176c68240df80de096206ec5df12420572061c3f7015202e6299852505ed02d605a834f0baa0a6205ac0b5069603f415940b58baa03fc12340b18a520bba057c3ab094d02862fa8383087a38ea04ac0690621024e0378358809b013419a808b8152000202bc14902c610ec478404d80ae06540268359033e05a2026c2b900722dbc5c0804d003e04fc1118133002d013602684fb02d101365c080fb0d721ac436c893516b601340d28b8109a2058407a8163095e2c941b84057832a00040b480a908560cd402b835916fa05b43678cb708ba007a02bc00101520cd410081950002015c11c8b0880af)))) (q (q (ReplayFast.packedGroup 6 0x145456740698152000402b823f028e0d2c03483e501520e0412b8acd063a130403c8e29068a17d403e8acf086a0dda03ec23f028e01a412b8acd063a02a403c8e29068a146c1c040798c0a16dc5b44069828e01a41a280a9000215241a7805706960e04622809b025219ec03e801e80d302a40a3834f00ae0d2c0768381087a0e0c2fa80a11b820acc35f866b1b7a007c10f8d6b0001015e0ab809507d6058466980af003e08fc12b8c45000a072c67f84bb00ae05cc63b8069069e0a640a2802107b6071c0be826100f2062a034cc77000a02b40118068815b040c0024069803e01a409481c704c2048c03cc6770d0239da02bc239012a072c0b0807919a63114002854f015a015c060801b08be036421a80c90ead0256669808b19a60584622800501aa02fc04a40d580f2334c12240bf988a00146698079015e007c0b080bf00d2031e11c8054817f02fc12c834f04a214940108214817f0e6c086834e815f08e466980af19be0002057c07919a602bc09b8157018e153c05680c10036117c21a80e706e6167405f84471129031e6698157015e01e434e40c18a4a146c1c940ad80f2334c12c80ad04e902be6698000815b020418f408f886e10ac128407999a601e411c800080f30fac11f8257011e05cc03c408f994e334c622808f02ae08e4056800480f302bc66981470a9232ac03c801f0006334c655801f015e152403c8147188a072c11c800501820e0415981290962031a060cc450016023e6698c45039608e40578157000a0cec1b9829902c2008c1a7818901821524655808f003e0f6c0a280c784c205f40e38d2715c103061f5837109760c4420e80c10cb224d457081e7028a05ec01f83dd00390306098801f02b6037205fc01b188a0014065805501b2035402b40af87d608e40ad825b06e2119c1a3808718ce1a32056c06900a9025604a837e8157311404a8004810f2b2c1a340718a02006a030c37d07e900661bc801880bf0f0c392405d988a002a02bc29905fe0204161404d95762cea01bc47100e207ea00cc443015d004e1008190802301d4002400b80d20012003c06b000b002c448803706b2001c15c80270016017c0b1833506fa03f400280110ede015a008c00b00be0034060803706b20cd400382b902c603f425f820d08de020c5dc4007809a017c00680c100221154003827900160e5c1c78005006e2fbc01e813d04be063404381651905004602f8335097e0014026800b00be00340608ca9000e09e401b835902c60cd41068397071e004436d865b09fa0ae46f785b517de00f42c181cf0fdd0046005805f006e0d640b18335041a0df407e8397071e013400284d709a611c40a44007809a002c02f803706b2058c19a820d06fa00340608005000e32a40d280ab000e0e0c02f8335097a0134005803706b2058c106837d001a030407e8397071e00145f7813d0b6a11bc20d81490876063a003c38309f20134005805f006e0d640b18335041a0df400680c101fa001422a8555030617d400381a507ca004415c8bef08de32f4301870e8023001c0d2800b00be13e4026800d018211542aa8335097a00dc1ac8163041a0df407e8907020a05ac3804007801a041a002c007000a018400c800b00be0044006833504f203f4060837d041a12f41db82b9002600bc30385f50c061c3c48381988027002c02f80190aa5004600880c106a62f8c0024011800e01bc0304007806e0064002835900160ebc1a983411a8a0f02002c005006e0134003893700321242003c037000a00644a583a70026017c4a4805d018210c41f08379022a0fec35886b50022198400388bb1289001e1bc80071b95017601b8019000a252c1c18013009a0e9c4a28745126e01740ab893880bb00dc21583e100be25241bc8109015a0fea002c019000a004c08c82170181001600c801306f6013403083a700be00144dd8c490d76196c102856f13210016030820d0032004c1bd804d074e001402e86570d6e0f841fd835303ad001605f801900260dec0028007097a01841f083830d2624d465a40bf8032004c026806100be271c10689bd1c9e1d144b0406180320e9c005899f0706018400980c7001600dc49f80bf0232041e0ab80c0817f002c1f08037127e017c4ce837d017e058a063c00b07c20e0c02f899d006e24fc1be8163173202fe4cc842b189202b6358869f06a634da030c00b02c6018463080c080c3002c1db89551332058c00c899f006e24fc0af80c70222036403084510826180c38c805280c30edc0af80d9006e002c49f895502222664063843700be1c5420b81811bfa018411887348033002c00c80ad018202fc46181d9133210dc08383b709ba1af41ab80d9093225540638714820f03041c8800c81ab044438a40bf835602b600c806100be334c026833502ae0df40d283b701570f9437082b880c3002c02f820103e6267200cc03719a60d62005c05f0016334c19a400b815a08e4005805f0032334c2a7400b9ab200dc1ac800d0182055c22a80190a8609e41be8571046e093405f82830016007c2ef888f028602ac337400b834a0034060838f006e0d6400580610b6a052200cc03719a60d64006837d018200640ab8455064608e411b8339017e0aa405d8a51003e04f403040bf801a03041cb838f1779006611c8cd3030600dc1ac800d0182) (q (ReplayFast.packedGroup 6 0xedc008805f04ae296c00580b5006a0564083807905a60f041a3805b186e179c231816f01de09b4240400b9946002a00bc0a914b600f43a482a51782005c366406580ca0724651800480cf07cc1a740658022296c01e874919462f0400280ff00d6012c0ac837f006a14a403c82d307820d1c2318c17170e30dc0328141005d00d61db813d04be00f45e08749185601cc2da847708aa17a411a401196ea022c01a86cf002100d652d8e4d01e1004601a801f178200145be801116e233d44d0834900ce01d41288311076232dc60080ad029d019e52d83b300022f3c1ef83a7003e02d406080db018e019c2e483790236100406584430c0e1ad435083d9077e0d1c3f78ccd005d004600f8b7d002202d406080db018e0de408d844303fe02b445c8ae501550046237801f16fa001400882510622093c0e4852906a2374436a86a3096e120c1a1832d034e02840a7406781821184033412183fe02b208ec0a90059040e0ca80da800f311400340f1828e040c0004017802e03c207ec01701f9046600b8120822f005c0aa4113802e045a05cc017017100b600b802c804b005c0124067802e019a004c0170011044600b84f4821f005c2d1402f802e00ba086c01707dd030e00b80c28217005c2224107802e10ea04fc017013d040e00b81c081ff005c61640f3802e0b2a077c017037d03a600b88d681cf005c3244053802e014a06dc01705ed035600b830e81a7005c17640c7802e0b9a060c01705c902fe00b82e0817b005c14540bb802e154a05ac01704b902be00b823c8157005c0d04095802e0caa046c0170455021e00b822e810b005c0ed407d802e078203cc01703b9018600b815280bf005c077405b8faa15f43ed805980b2016c3e983c90fad017600b8147177d016602c872680b70f4c1e687d080b3017c3914057802e351202ac7a70f5612843d4404186fa0834375401799a6005a010c60b0109005e03e806108da000411f825700aa016402b805d0042005c5da849f06e205cc26488ef057a0d0c020814d043e179420c845f15e60c6419882f9003a2e4c14088a0808301842368001047e095c0108017093e05cc1b8841f163e324200bc02100fa015c1a3834111de0dc4020832f002d01061a38c4500ba008406c8a5b00c211b4000805b047e095c1b783e907ce29b4020845f0e0a12aa010c05d00c211b40008a5b004201f402d823f04ae015402b8acd0102096c141831d00f202cc04e8e29010e0d1c5c68c7111de332c00e83710abe0cbc2d080db003e09ec085808d058e0bac275824906d1023620481670955021e030846d000208fc12b8acd063a01e4714805701660a0c02e8a5b004201f402d8055093e319c1e0837101b6158400f83db04f61684085853102ce05ac155824907490176030846d0002296c03e823f04ae1d24227803d08e6319411b80f28043015c010805d029d008602b806108da0874260805500fa080c0fc8383071a000402d823f04ae012c5668247063a01e42ea8e2915c200840da868706be10d42fa8d2c81030d041a1849f011901f6030846d000208fc12b8c770b3e11f4615821b02e6102c14a4061810208fc6698257159a0a0c11c800100c2015403e837d188a001404a809d010e0dc424f8347171a007401f82010dd60b0c0968513006d021e12d8086813b2a745da83d6812b334c11c80010036096c11f8257159a296c03e805500b200f4069809d027a0edc3a48165040229440148b63176a08cc074408180c20f94669805500fa016402b82390002057405e80ab01f6321c05a4061988a001402a80570896334c02b808106ea08fc12b807d00aa08e45668001043a025403081b50baa11540578246810308e41ef805719a601f402a8371047e095c02c821d0102053c566825b0506021e2338086815712fc055407d99a6015c038824104720e4c1f284c100fa0c7c21a85f501822b3a03ec23f04ae01f456682390002115405d80af05fd02ee11c839300fa130402b824107ca00040388055188a00142ea807f06b619b43308485074e223c4d483db039902be09e8cd48043311400280550042108a055cc45000a0154010820117ba352a030c4c1188a001402a802100ae09041c182011a96018432c89351885028e1f083e5037901f6055805480bb017402a407b8146125c4e5879480ab334c02a4069838e11c443e85ed00f5015602a806900f90286087809080d309345b7405580d20154094837f188a145c0024055847201a465280a1003e015c1a580ed00aa0dfc1c0838309120b7415781ff07ca12fc11f825704b607a434385d9013a36ec15940a180d201f411f8257014208e45668d47182e0d0c196854f111e0002050c069194a031a04dc38d070e0e2c048c1ff01fd01f603e8ca500d201f404d8057188a00e45e58d29003e028404881bd06f2121a048c06900fa026c01c8bcb1a52007c0508c45000a2e045b78b7d01f607b404880ad87c217241bc84bf055e078c36d86bb09b60bcc20040918272024416040a180ae31140028241064a0b5c0fb836709522df417f409b80ae329401c801680fb01a41bf8057069603b411f82570472096c1c08055177a12f418e83e500020ddc03e8095068a0ce415482a7017605e448f801f01f604f40f681cd0565025625e85f50a2a10d4567407d897a10a422a83450bea) (ReplayFast.packedGroup 6 0x11422a8b63092a003c2b3811e806b2e940a38003005201440198bc1066e288404684f280530a1414680850de500860a3802114b600d2010c0150092002c00f80a9000611f4196847908e631a40108a5b001d008602280510169003e054800908aa006c00780690612015401082610052014a010c845107e2144429804f02ee0f54010405580d20494029cc150b3a1664436404f907e18cc42a4045808a0022024c147003e02a40048591053a00d423e8b9116c61154022c03706e6051428f81c50f6d00d600184ef021e01243b74015872a00540a380a90006013424d8035008a13bc087804980922882022c0a9006a00ee1968333078900d624d84191ae603941f4847904fe169c5e240038006176c01a8147002a013201ac3950007176c20384150006033c007845306e2138c04a84e7008a18d403f400f80a6051c01d4003880e24cc20a85db0006114c1b884e3012a139c03e8e150089000e2ed85af080e24cc208801f006a051c63b8003126601a40278033001e0cf42fa84ed1059013e0348d55001201440e481710a1d00d6004812f006901162f085db08d6180c02a805d082a105c1cf804f021a01f402281ad016e029c1d2819680bb01542ed846b0bc201cc02e807d01110176301805d009d022602280b702fe02ba022c1b7008901ce229800b003e1a5c167807d0f9901562ed846b0c0613c42f0805508a6002c00f801b04f601cc03fc697059d01ce6278453003e000c004812b082a105c15d804f0a7601440e480be80ab176c2358603018201cc1cf804f00a6033c0e4809100a901ce2ed805d99a6117a027c39f072a060a026c00900770d1401cc06b030500d60048095013e0dcc0278258805700c405d400599a6030c002805d006e0514015807f0012024c12883790161001601c80c319a6002400280011706350c01b8373003e0b6427f400580fe030c669802d000a2e0c6158d430676240c01b8089003e12fc0a783e5055e303c6dd400599a601fc03980c3000a00dc1278251011e00ec69f801e800b01fc6698901003e034401a8607000a15c4017403580e619cc166845901aa225a002ccd319ae03ec5ea807f00e6240400f809b01a2181c017816719060a0c5ea8901003e335c07d803501ee08ec5b780390016001405181a3054e33d4070816b0a060c8201ac04d024200d2051c0a3037a0b5400c82af01921c72051c07302420dd4215803a80ff030c669800912560e2c02f8311007224045ea8b8300ba028c00f824105ae0abc03f8dbb0f9219b41c98661190601c43de80bb81760012061ccd3017304bc004400581720012016cc3f19a600b2060c1b7015d02fe3d583d10f4902f6006834e80fb0a04057407999a60dda022c04500f901460228078800b014400240bb81ae001205cc1d5000902d61aa8004806700cc002403180620012003c007001102ce44780dc815b07bc2a340218b820082055cc45000901de2b2807681430fcc07540998016109a049c14701e5019e0338008812307c4004406d801601b2024c5fb009101d6035800880e703f400440698c0e030a031c00b0871018662280e680bf002c17f404d80160b0201ec00b056500de0058298806b002c123402980160db2011c00b054100660e4800999a6002405a801902ae02aa00cccd300460064000402399a6002405a802301b600a400580bd1706017c082807f0222031c3758c9706c219c433689350cc212141d38c7718960182014ccd30046036c00480b51706334c02f80bf04ae044c0fc801f01320182011ccd3001202d45c1805f04020df4669800b0dd602f200cccd3001202d40ab80ab19a602a406d8009016a00640608b8300be0474088800b017a02fc12b80e3020a13f432c867d00ca07ec611806108de024c3b7401999a6002c05e8111003202ac084802300be0614063402399a6002c05e80190156042405480db001202d401c890100c6007c0f680ac8033334c0048157016900260148cd30152036c006804502be03fc25f8b6f03da2e0400480c1001602f40628023018e0064055813300ca39bc00f402999a60004004ccd3001a01140af80ff19a6002c05e800d007200241d38669195a02aa004ccf519a6051c06d83f3001602f400680c5008a057c03280c701b210dc01480d3006a018408380790232002439187290c0e18e4318804d075a1c7c3968d970e560c0c055806904c500d6669800b017a0034062814701b601140af80d90052034c03280bf04ae30ac6a18477003e30541b882c5056e042c282873e805313e401280bb0c0e0822008c04501fd002e622800b002203fa005c00b02ae02ca005ca5b007a2f04008800b000208ec3dc8037027600a41d983bb179e1334622803502ae132c60c85b900e60c6c189829101aa19cc22c807d019a00bc083813e80e70bf417d826f010d00de00f8011006a3114002800b006e055c1d1806500d6030406d80910155019628880b9005d016e30380d50ce6030c410403780b6004402f803506fe14a400582dd070a296c000823b1906055c3dc834b0142007c09d831300220d2c622800500be00d41bf8529001606c416e838514b600dc0508129003e099413583bb0766133405984cb05f5016e008804b80be04bc1a740358016022a00bcb8d0039002e032825714b6002c02580168017019465180c70e92))) (q (ReplayFast.packedGroup 5 0x3e00185c3000a00b421783e111b2006c0ab806c800300340008075003a005400c801b001d0066001800f00da006401e811502ae0d3a00ec00f0032002405483810a46181c21783830bea007405482250041003e001800f00022e0400f400f80060004006800f003f01d416e400f801a0024303800f015200641c08021085e148c1c185f5044a00762cd801f0dbe1abc317400f801e003407d801900370a3c004837f0a5a13845ec400f801a003c000401980ea0002007c07500290006000800d828e0012000c00303da00240068001015208ec0438157006600ac5e0800f17790036001800d017a00dc1288e4f049d005e0018458802b000c16e85c306fd000e6698015015600440018004802b006400b8015075e015c1e083a8802b005401f8019067a2dac1a38bb5187a02ba00bc015007e2f040558cd31706005c615801b067a11dc637401b875e02ac6698b830032005c0058015007e01f402b815717d5006600a803f17822e0c669811d1856000c52d80a500ca00bc30381b300322ed46f4801d08ca0cf40cd8829000e10ca00cca5b068e1fbc2848c6e802f002403580ec802b334c5c180ab00120054035803c802b00545c18cd3015600240358101025100560018b8319a6040c055400f81da0e2c01180410719000e05581470032000c2c28cd30016035400d80110102296c22a8159013a003c023819318ee127c0b3805100b1003e00185850ae2045c19780168007334c00182bf02a2002400780150096037c00182bf02a202a400a804b001203d40048003057e054400a804b00de002400a802901f20512014cb9b0005005600780a900060afc0a880151736008200ac00f001200e40018015062602a40078603028617942d4807b00521664713892107d20f9c27785d508f211cc04c40298152003c00a86030006050c2f283130b5201ec1d783b5005200ec27740298992131c0418098804300241a2838101f204a200ac0290006050c00780a900120afc0a885e50042389c3f584ef044a2d8c2378229002a060a014c00f0152180a010c003001e0afc0a885e50f4608a40264015868a09d40a581c900c602b2007c0a90006179400780150b0211541f486050c81005601080b900060afc0a8834f006e009c0338b9b002a0512010c0b900061794277800f0b2602a44818057144202ca007c0a900060afc0a885e506360c5403080e90022003405e8067006e009c0078145006615fc00ac0a906e600242608c4b0d0a124c23781c50561003e0018077008611ec0188c6500ae02cc1ce81ba8007030c669800b028e000c0108ba5021e11cc23c8c69003e02a400a8029006a) (q (ReplayFast.packedGroup 2 0x1ac00340058b0a0012003c001004a0034000800305ba0dfc076803d005e15c40048c83020204a40158157012e01e2000ccd30006022c00180010012181c002800705ae0b74106801700b5001e003805f000a0dfc0168e4f00e1001e002800b000e00f2005c0090a5a0014005800f01720d3c01380a10025) (ReplayFast.packedGroup 0 0x19a6000c0458001005e00940028007002202aa003c0ab0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23100 : (runProg 6 (evenMask 217) (s23100,get4 s23100 0) p23100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h47 h52 h71 h85 h98 h99 h102 h103 h108 h111 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u79 := (R (R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72) u103 103)
  have u87 := (R (R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72) u103 103)
  have u15 := (R u79 Z724 79)
  have u23 := (R u87 Z1148 87)
  have u95 := (R u91 (R u87 (R u79 Z1596 79) 87) 91)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s23100 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5441,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1105 21),Z6944,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2354,(R (R Z3260 u95 95) u111 111)⟩,⟨⟨(R u1 Z417 1),Z5780,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1380 91),Z7290,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2589 u116 116),Z3517⟩,⟨⟨Z674,Z6304,Z674,Z674⟩,⟨Z1552,Z7545,Z1552,Z1552⟩,Z2833,Z4175⟩,⟨⟨(R u65 Z866 65),Z6787,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u37 Z1961 37),(R u121 Z2976 121),Z5131⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5490,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1137,Z6984,Z1137,Z1137⟩,(R Z2381 u102 102),Z3278⟩,⟨⟨Z492,Z5853,Z492,Z492⟩,⟨(R u91 Z1426 91),Z7352,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u52 Z2658 52),Z3666⟩,⟨⟨Z690,Z6530,Z690,Z690⟩,⟨Z1651,Z7675,Z1651,Z1651⟩,Z2867,Z4942⟩,⟨⟨Z921,Z6828,Z921,Z921⟩,(R u121 Z2106 121),(R (R Z3099 u108 108) u116 116),Z5315⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5606,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u8 Z1215 8),Z7025,(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2447,Z3314⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z5982,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,⟨Z1501,Z7426,Z1501,Z1501⟩,(R u37 (R u21 Z2716 21) 37),Z3753⟩,⟨⟨Z712,Z6720,Z712,Z712⟩,⟨(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103),(R Z7800 u108 108),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103)⟩,Z2893,Z5008⟩,⟨⟨Z992,Z6871,Z992,Z992⟩,(R (R Z2219 u108 108) u111 111),Z3158,Z5366⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5704,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1324,Z7227,Z1324,Z1324⟩,(R Z2487 u108 108),Z3415⟩,⟨⟨(R Z617 u108 108),Z6070,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1518,(R Z7473 u108 108),Z1518,Z1518⟩,Z2781,Z3823⟩,⟨⟨(R u8 Z794 8),Z6762,(R u8 Z794 8),(R u8 Z794 8)⟩,(R u37 Z1876 37),(R u121 Z2933 121),Z5053⟩,⟨⟨(R Z1040 u116 116),Z6917,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u47 (R u37 Z2278 37) 47),Z3201,Z5400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5452,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1109,(R Z6952 u108 108),Z1109,Z1109⟩,Z2359,Z3265⟩,⟨⟨(R u65 Z450 65),Z5789,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1385 91),Z7301,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u99 Z2632 99),Z3524⟩,⟨⟨Z678,Z6370,Z678,Z678⟩,⟨Z1621,(R Z7636 u108 108),Z1621,Z1621⟩,(R u87 Z2845 87),Z4499⟩,⟨⟨Z898,Z6795,Z898,Z898⟩,(R u8 Z2030 8),(R u121 Z2980 121),Z5146⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5503,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,Z6990,Z1141,Z1141⟩,Z2435,Z3282⟩,⟨⟨Z499,Z5863,Z499,Z499⟩,⟨(R u91 Z1430 91),Z7375,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u52 Z2662 52),Z3690⟩,⟨⟨Z700,Z6608,Z700,Z700⟩,⟨(R Z1655 u95 95),(R Z7705 u108 108),(R Z1655 u95 95),(R Z1655 u95 95)⟩,(R u52 Z2872 52),Z4948⟩,⟨⟨Z929,Z6836,Z929,Z929⟩,Z2124,(R (R Z3103 u108 108) u116 116),Z5323⟩⟩,⟨⟨⟨Z149,Z5634,Z149,Z149⟩,⟨(R u87 Z1228 87),Z7173,(R u87 Z1228 87),(R u87 Z1228 87)⟩,Z2451,Z3321⟩,⟨⟨Z580,Z6000,Z580,Z580⟩,⟨Z1505,Z7433,Z1505,Z1505⟩,(R u101 Z2734 101),Z3757⟩,⟨⟨Z716,Z6728,Z716,Z716⟩,⟨Z1818,Z7806,Z1818,Z1818⟩,Z2900,Z5021⟩,⟨⟨(R u52 Z1008 52),Z6882,(R u52 Z1008 52),(R u52 Z1008 52)⟩,Z2227,Z3178,Z5377⟩⟩,⟨⟨⟨(R u8 Z364 8),Z5736,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1345,Z7235,Z1345,Z1345⟩,(R u121 Z2529 121),Z3441⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z6079,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,⟨Z1534,Z7501,Z1534,Z1534⟩,Z2792,Z3835⟩,⟨⟨(R u79 Z806 79),Z6768,(R u79 Z806 79),(R u79 Z806 79)⟩,(R u37 Z1883 37),(R u121 Z2939 121),Z5084⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u23 23),(R Z6925 u108 108),(R (R u21 (R Z1066 u5 5) 21) u23 23),(R (R u21 (R Z1066 u5 5) 21) u23 23)⟩,(R u101 Z2310 101),Z3206,Z5404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5462,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1113,Z6958,Z1113,Z1113⟩,Z2367,Z3270⟩,⟨⟨Z480,Z5820,Z480,Z480⟩,⟨(R (R u91 Z1393 91) u95 95),Z7332,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,(R u52 Z2649 52),Z3572⟩,⟨⟨Z682,(R Z6466 u108 108),Z682,Z682⟩,⟨Z1643,(R Z7660 u108 108),Z1643,Z1643⟩,Z2859,Z4906⟩,⟨⟨Z908,Z6803,Z908,Z908⟩,(R (R (R Z2059 u72 72) u102 102) u103 103),(R u121 (R u91 Z3029 91) 121),Z5179⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5507,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1145 u85 85),Z7013,(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u47 Z2439 47),Z3298⟩,⟨⟨Z508,Z5872,Z508,Z508⟩,⟨(R u21 Z1461 21),Z7399,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u52 Z2666 52),Z3742⟩,⟨⟨Z704,Z6624,Z704,Z704⟩,⟨(R u98 Z1754 98),Z7711,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u52 Z2876 52),Z4957⟩,⟨⟨Z933,Z6857,Z933,Z933⟩,Z2150,(R u121 Z3136 121),Z5342⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z5647,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨Z1238,Z7182,Z1238,Z1238⟩,Z2475,Z3372⟩,⟨⟨Z602,Z6034,Z602,Z602⟩,⟨Z1509,Z7443,Z1509,Z1509⟩,Z2753,Z3810⟩,⟨⟨Z721,Z6749,Z721,Z721⟩,⟨(R u52 Z1838 52),Z7817,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R Z2907 u116 116),Z5032⟩,⟨⟨Z1026,Z6905,Z1026,Z1026⟩,Z2235,Z3192,Z5382⟩⟩,⟨⟨⟨(R u8 Z368 8),Z5749,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1352,Z7245,Z1352,Z1352⟩,(R u52 Z2554 52),Z3447⟩,⟨⟨(R u79 Z645 79),Z6186,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1540,(R Z7515 u108 108),Z1540,Z1540⟩,(R Z2802 u102 102),Z3874⟩,⟨⟨(R u79 Z813 79),Z6776,(R u79 Z813 79),(R u79 Z813 79)⟩,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R u121 Z2944 121),Z5091⟩,⟨⟨(R u21 Z1097 21),Z6931,(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R Z2325 u111 111),Z3210,Z5412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5473,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1133,Z6976,Z1133,Z1133⟩,(R Z2376 u102 102),Z3274⟩,⟨⟨Z485,Z5849,Z485,Z485⟩,⟨(R u91 Z1422 91),Z7342,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2654 52),Z3615⟩,⟨⟨Z686,Z6501,Z686,Z686⟩,⟨Z1647,Z7666,Z1647,Z1647⟩,Z2863,Z4920⟩,⟨⟨Z914,(R Z6822 u108 108),Z914,Z914⟩,(R u121 Z2093 121),Z3052,Z5189⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5594,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u87 (R u71 Z1184 71) 87),(R Z7019 u108 108),(R u87 (R u71 Z1184 71) 87),(R u87 (R u71 Z1184 71) 87)⟩,(R u47 Z2443 47),Z3310⟩,⟨⟨(R u91 (R u79 Z544 79) 91),Z5966,(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,⟨(R (R Z1495 u85 85) u95 95),Z7405,(R (R Z1495 u85 85) u95 95),(R (R Z1495 u85 85) u95 95)⟩,(R u52 Z2672 52),Z3747⟩,⟨⟨Z708,Z6715,Z708,Z708⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z7722,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,Z2883,Z4963⟩,⟨⟨(R u91 Z971 91),(R Z6863 u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2162,(R u121 Z3143 121),Z5352⟩⟩,⟨⟨⟨Z247,Z5661,Z247,Z247⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7194,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R Z2482 u108 108) u111 111),Z3378⟩,⟨⟨(R Z613 u108 108),Z6046,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1514,Z7466,Z1514,Z1514⟩,Z2777,Z3816⟩,⟨⟨(R u79 (R u71 Z755 71) 79),Z6756,(R u79 (R u71 Z755 71) 79),(R u79 (R u71 Z755 71) 79)⟩,(R u98 Z1857 98),(R Z2911 u116 116),Z5039⟩,⟨⟨Z1036,Z6911,Z1036,Z1036⟩,Z2245,Z3197,Z5393⟩⟩,⟨⟨⟨(R u8 Z372 8),Z5770,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1357,Z7269,Z1357,Z1357⟩,(R u98 Z2584 98),Z3491⟩,⟨⟨(R Z669 u69 69),Z6236,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1548,(R Z7539 u108 108),Z1548,Z1548⟩,Z2806,Z3890⟩,⟨⟨(R Z829 u72 72),Z6781,(R Z829 u72 72),(R Z829 u72 72)⟩,(R u37 Z1913 37),(R u57 Z2956 57),Z5116⟩,⟨⟨(R u21 Z1101 21),Z6938,(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2350,(R u47 Z3231 47),Z5417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5443,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1106,Z6945,Z1106,Z1106⟩,Z2355,(R (R Z3262 u95 95) u111 111)⟩,⟨⟨(R u65 Z434 65),Z5783,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1381 91),Z7293,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2594,Z3519⟩,⟨⟨Z675,Z6318,Z675,Z675⟩,⟨(R u27 Z1560 27),(R Z7551 u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2834,Z4367⟩,⟨⟨(R u65 Z872 65),Z6790,(R u65 Z872 65),(R u65 Z872 65)⟩,(R u47 (R u37 Z1972 37) 47),(R u121 Z2977 121),Z5136⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1138,(R Z6985 u108 108),Z1138,Z1138⟩,(R u47 Z2403 47),Z3279⟩,⟨⟨Z495,Z5854,Z495,Z495⟩,⟨(R u91 Z1427 91),(R Z7370 u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u52 Z2659 52),Z3668⟩,⟨⟨Z691,Z6532,Z691,Z691⟩,⟨Z1652,Z7676,Z1652,Z1652⟩,Z2868,Z4943⟩,⟨⟨Z922,Z6831,Z922,Z922⟩,(R u121 Z2109 121),(R Z3100 u116 116),Z5317⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1218 8),Z7034,(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2448,Z3315⟩,⟨⟨Z565,Z5984,Z565,Z565⟩,⟨Z1502,(R Z7427 u108 108),Z1502,Z1502⟩,(R u37 (R u21 Z2719 21) 37),Z3754⟩,⟨⟨Z713,Z6723,Z713,Z713⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103),(R Z7801 u108 108),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103)⟩,Z2894,Z5014⟩,⟨⟨Z1001,Z6872,Z1001,Z1001⟩,Z2224,Z3172,Z5367⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5713,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1328,Z7230,Z1328,Z1328⟩,(R u121 Z2516 121),Z3417⟩,⟨⟨Z618,Z6072,Z618,Z618⟩,⟨Z1521,Z7476,Z1521,Z1521⟩,Z2784,Z3824⟩,⟨⟨(R u8 Z795 8),Z6764,(R u8 Z795 8),(R u8 Z795 8)⟩,(R u37 Z1879 37),(R u121 Z2934 121),Z5073⟩,⟨⟨(R Z1041 u116 116),Z6920,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u37 Z2285 37),Z3202,Z5401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5457,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1110,Z6953,Z1110,Z1110⟩,Z2361,Z3266⟩,⟨⟨Z455,Z5793,Z455,Z455⟩,⟨(R u91 Z1390 91),Z7304,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u99 Z2639 99),Z3525⟩,⟨⟨Z679,Z6450,Z679,Z679⟩,⟨Z1622,Z7637,Z1622,Z1622⟩,(R u87 Z2847 87),Z4659⟩,⟨⟨Z904,Z6798,Z904,Z904⟩,(R u8 Z2031 8),(R u121 Z2981 121),Z5147⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5504,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1142 u85 85),Z6991,(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u47 Z2436 47),Z3283⟩,⟨⟨Z501,Z5869,Z501,Z501⟩,⟨Z1446,Z7376,Z1446,Z1446⟩,(R u52 Z2663 52),Z3692⟩,⟨⟨Z701,Z6618,Z701,Z701⟩,⟨(R Z1656 u95 95),Z7706,(R Z1656 u95 95),(R Z1656 u95 95)⟩,Z2873,Z4950⟩,⟨⟨Z930,Z6837,Z930,Z930⟩,Z2130,(R u57 Z3106 57),Z5324⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5635,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u87 Z1229 87),Z7176,(R u87 Z1229 87),(R u87 Z1229 87)⟩,Z2452,Z3326⟩,⟨⟨Z583,Z6006,Z583,Z583⟩,⟨Z1506,Z7436,Z1506,Z1506⟩,(R u101 Z2738 101),Z3793⟩,⟨⟨Z717,Z6729,Z717,Z717⟩,⟨(R u52 Z1835 52),Z7807,(R u52 Z1835 52),(R u52 Z1835 52)⟩,Z2901,Z5022⟩,⟨⟨Z1016,Z6901,Z1016,Z1016⟩,Z2229,Z3180,Z5378⟩⟩,⟨⟨⟨(R u8 Z365 8),Z5737,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1347,Z7237,Z1347,Z1347⟩,(R u121 Z2532 121),Z3443⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z6090,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,⟨Z1535,Z7504,Z1535,Z1535⟩,Z2794,Z3854⟩,⟨⟨(R u79 Z807 79),Z6771,(R u79 Z807 79),(R u79 Z807 79)⟩,(R u37 Z1885 37),(R u121 Z2940 121),Z5085⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6926,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u101 Z2311 101),Z3207,Z5405⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5463,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,Z6971,Z1114,Z1114⟩,Z2368,Z3271⟩,⟨⟨Z481,Z5839,Z481,Z481⟩,⟨Z1394,Z7335,Z1394,Z1394⟩,(R u52 Z2651 52),Z3574⟩,⟨⟨Z683,Z6482,Z683,Z683⟩,⟨Z1644,Z7661,Z1644,Z1644⟩,(R u52 Z2860 52),Z4908⟩,⟨⟨Z909,Z6804,Z909,Z909⟩,(R (R (R Z2060 u72 72) u102 102) u103 103),(R u121 (R u91 Z3038 91) 121),Z5180⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5508,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1146 u85 85),Z7014,(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u47 Z2440 47),Z3300⟩,⟨⟨Z509,Z5954,Z509,Z509⟩,⟨(R u21 Z1467 21),Z7400,(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u52 Z2667 52),Z3743⟩,⟨⟨Z705,(R Z6650 u108 108),Z705,Z705⟩,⟨(R u98 Z1758 98),(R Z7715 u108 108),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u52 Z2877 52),Z4958⟩,⟨⟨Z934,Z6860,Z934,Z934⟩,(R u98 Z2152 98),(R u121 Z3137 121),Z5345⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z5648,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R Z1253 u72 72),Z7188,(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2476,Z3373⟩,⟨⟨Z603,Z6038,Z603,Z603⟩,⟨Z1511,(R Z7461 u108 108),Z1511,Z1511⟩,Z2774,Z3811⟩,⟨⟨Z722,Z6750,Z722,Z722⟩,⟨(R u99 (R u98 Z1845 98) 99),(R Z7822 u108 108),(R u99 (R u98 Z1845 98) 99),(R u99 (R u98 Z1845 98) 99)⟩,(R Z2908 u116 116),Z5033⟩,⟨⟨Z1027,Z6906,Z1027,Z1027⟩,Z2236,Z3193,Z5383⟩⟩,⟨⟨⟨(R u8 Z369 8),Z5750,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1354,Z7247,Z1354,Z1354⟩,(R u98 Z2573 98),Z3449⟩,⟨⟨(R u79 Z647 79),Z6202,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1541,Z7519,Z1541,Z1541⟩,(R Z2803 u102 102),Z3875⟩,⟨⟨Z815,Z6777,Z815,Z815⟩,(R u37 Z1907 37),(R u121 Z2945 121),Z5095⟩,⟨⟨(R u21 Z1098 21),Z6932,(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2329,Z3211,Z5413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5474,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,Z6979,Z1134,Z1134⟩,(R Z2377 u102 102),Z3275⟩,⟨⟨Z486,Z5850,Z486,Z486⟩,⟨(R u91 Z1423 91),Z7345,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2655 52),Z3661⟩,⟨⟨Z687,Z6502,Z687,Z687⟩,⟨Z1648,(R Z7667 u108 108),Z1648,Z1648⟩,(R u52 Z2864 52),Z4939⟩,⟨⟨Z916,Z6823,Z916,Z916⟩,(R u121 Z2096 121),(R u52 Z3066 52),Z5190⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 (R u71 Z1193 71) 87),(R Z7020 u108 108),(R u87 (R u71 Z1193 71) 87),(R u87 (R u71 Z1193 71) 87)⟩,(R u47 Z2444 47),Z3311⟩,⟨⟨(R u91 Z548 91),Z5968,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1496 u95 95),Z7408,(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2700,Z3749⟩,⟨⟨Z709,Z6716,Z709,Z709⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7731,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2887,Z4987⟩,⟨⟨(R u91 (R u87 Z973 87) 91),(R Z6866 u108 108),(R u91 (R u87 Z973 87) 91),(R u91 (R u87 Z973 87) 91)⟩,(R u98 Z2163 98),(R u121 Z3144 121),Z5353⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5668,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7196,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R Z2483 u108 108) u111 111),Z3380⟩,⟨⟨(R Z614 u108 108),Z6054,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1515,Z7467,Z1515,Z1515⟩,Z2778,Z3817⟩,⟨⟨(R u79 (R u71 Z761 71) 79),(R Z6757 u108 108),(R u79 (R u71 Z761 71) 79),(R u79 (R u71 Z761 71) 79)⟩,(R u37 Z1873 37),(R u57 Z2929 57),Z5041⟩,⟨⟨(R Z1037 u116 116),Z6914,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z2248,Z3198,Z5394⟩⟩,⟨⟨⟨(R u8 Z373 8),Z5775,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1358,Z7270,Z1358,Z1358⟩,Z2585,Z3493⟩,⟨⟨Z671,Z6246,Z671,Z671⟩,⟨Z1549,Z7540,Z1549,Z1549⟩,Z2827,Z4095⟩,⟨⟨Z830,Z6782,Z830,Z830⟩,(R u37 Z1914 37),(R u121 Z2973 121),Z5123⟩,⟨⟨(R u21 Z1102 21),(R Z6939 u108 108),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2351,Z3233,Z5431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5447,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1107,Z6947,Z1107,Z1107⟩,Z2356,(R (R Z3263 u95 95) u111 111)⟩,⟨⟨(R u65 Z437 65),Z5784,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1382 91),Z7295,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u52 Z2595 52),Z3521⟩,⟨⟨Z676,Z6320,Z676,Z676⟩,⟨Z1606,Z7564,Z1606,Z1606⟩,(R u87 Z2836 87),Z4423⟩,⟨⟨(R Z878 u85 85),Z6791,(R Z878 u85 85),(R Z878 u85 85)⟩,Z2011,(R u121 Z2978 121),Z5141⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5493,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,Z6986,Z1139,Z1139⟩,(R u47 (R Z2404 u15 15) 47),Z3280⟩,⟨⟨Z496,Z5857,Z496,Z496⟩,⟨(R u91 Z1428 91),Z7371,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u52 Z2660 52),Z3670⟩,⟨⟨Z698,(R Z6602 u108 108),Z698,Z698⟩,⟨(R Z1653 u95 95),Z7677,(R Z1653 u95 95),(R Z1653 u95 95)⟩,(R u52 Z2870 52),Z4944⟩,⟨⟨Z925,(R Z6832 u108 108),Z925,Z925⟩,(R Z2112 u97 97),(R Z3101 u108 108),Z5318⟩⟩,⟨⟨⟨Z141,Z5621,Z141,Z141⟩,⟨(R u8 Z1220 8),Z7035,(R u8 Z1220 8),(R u8 Z1220 8)⟩,Z2449,Z3316⟩,⟨⟨Z576,Z5986,Z576,Z576⟩,⟨Z1503,Z7428,Z1503,Z1503⟩,(R u101 Z2729 101),Z3755⟩,⟨⟨Z714,(R Z6724 u108 108),Z714,Z714⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),(R Z7802 u108 108),(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,Z2895,Z5016⟩,⟨⟨(R u52 Z1002 52),Z6873,(R u52 Z1002 52),(R u52 Z1002 52)⟩,Z2225,Z3173,Z5369⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5734,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1330,(R Z7231 u108 108),Z1330,Z1330⟩,(R u121 Z2523 121),Z3418⟩,⟨⟨Z628,Z6077,Z628,Z628⟩,⟨Z1531,Z7478,Z1531,Z1531⟩,Z2786,Z3825⟩,⟨⟨(R Z800 u15 15),Z6765,(R Z800 u15 15),(R Z800 u15 15)⟩,(R u37 Z1880 37),(R u121 Z2936 121),Z5077⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u23 23),Z6921,(R (R u21 (R Z1063 u5 5) 21) u23 23),(R (R u21 (R Z1063 u5 5) 21) u23 23)⟩,(R u47 (R u37 Z2291 37) 47),Z3204,Z5402⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5460,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1111,Z6956,Z1111,Z1111⟩,Z2362,Z3268⟩,⟨⟨Z459,Z5798,Z459,Z459⟩,⟨(R u91 Z1391 91),Z7305,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2642 u116 116),Z3563⟩,⟨⟨Z680,Z6462,Z680,Z680⟩,⟨Z1626,Z7640,Z1626,Z1626⟩,(R u87 Z2850 87),Z4711⟩,⟨⟨Z905,(R Z6799 u108 108),Z905,Z905⟩,Z2032,(R u121 Z2982 121),Z5174⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5505,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1143 u85 85),(R Z7009 u108 108),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u47 Z2437 47),Z3284⟩,⟨⟨Z506,Z5870,Z506,Z506⟩,⟨Z1447,(R Z7382 u108 108),Z1447,Z1447⟩,(R u52 Z2664 52),Z3694⟩,⟨⟨Z702,Z6620,Z702,Z702⟩,⟨(R u98 Z1752 98),Z7709,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2874,Z4951⟩,⟨⟨Z931,Z6838,Z931,Z931⟩,Z2133,(R u57 Z3112 57),Z5340⟩⟩,⟨⟨⟨Z165,Z5636,Z165,Z165⟩,⟨(R u87 Z1231 87),Z7177,(R u87 Z1231 87),(R u87 Z1231 87)⟩,Z2453,Z3352⟩,⟨⟨Z592,Z6018,Z592,Z592⟩,⟨Z1507,Z7438,Z1507,Z1507⟩,(R u101 Z2740 101),Z3795⟩,⟨⟨Z718,Z6730,Z718,Z718⟩,⟨Z1836,Z7815,Z1836,Z1836⟩,Z2905,Z5026⟩,⟨⟨Z1018,Z6902,Z1018,Z1018⟩,Z2230,Z3181,Z5379⟩⟩,⟨⟨⟨(R u8 Z366 8),Z5747,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1349,Z7240,Z1349,Z1349⟩,(R Z2537 u97 97),Z3445⟩,⟨⟨(R Z643 u5 5),Z6094,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1537,Z7506,Z1537,Z1537⟩,Z2797,Z3866⟩,⟨⟨(R u79 Z809 79),(R Z6772 u108 108),(R u79 Z809 79),(R u79 Z809 79)⟩,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z5089⟩,⟨⟨Z1095,Z6929,Z1095,Z1095⟩,(R u101 Z2320 101),Z3208,Z5408⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5467,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1115,Z6974,Z1115,Z1115⟩,Z2371,Z3272⟩,⟨⟨Z482,Z5847,Z482,Z482⟩,⟨(R u27 Z1395 27),Z7337,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u52 Z2652 52),Z3598⟩,⟨⟨Z684,Z6490,Z684,Z684⟩,⟨Z1645,Z7664,Z1645,Z1645⟩,Z2861,Z4914⟩,⟨⟨Z910,Z6818,Z910,Z910⟩,(R (R (R Z2061 u72 72) u102 102) u103 103),(R u121 (R u91 Z3040 91) 121),Z5187⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5587,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1147,Z7015,Z1147,Z1147⟩,(R u47 Z2441 47),Z3302⟩,⟨⟨Z510,Z5956,Z510,Z510⟩,⟨Z1483,Z7403,Z1483,Z1483⟩,(R u52 Z2668 52),Z3745⟩,⟨⟨Z706,(R Z6652 u108 108),Z706,Z706⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z7717 u108 108),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u52 Z2878 52),Z4959⟩,⟨⟨Z935,Z6861,Z935,Z935⟩,(R u98 Z2160 98),(R u121 Z3138 121),Z5346⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z5649,(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7190,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2477,Z3375⟩,⟨⟨Z605,Z6042,Z605,Z605⟩,⟨Z1512,Z7462,Z1512,Z1512⟩,Z2775,Z3813⟩,⟨⟨Z723,Z6752,Z723,Z723⟩,⟨(R u99 (R u98 Z1848 98) 99),(R Z7831 u108 108),(R u99 (R u98 Z1848 98) 99),(R u99 (R u98 Z1848 98) 99)⟩,Z2909,Z5036⟩,⟨⟨Z1029,Z6909,Z1029,Z1029⟩,Z2239,Z3194,Z5387⟩⟩,⟨⟨⟨(R u8 Z370 8),Z5751,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1355,(R Z7265 u108 108),Z1355,Z1355⟩,Z2574,Z3472⟩,⟨⟨(R u79 Z648 79),Z6204,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1542,Z7520,Z1542,Z1542⟩,(R Z2804 u102 102),Z3881⟩,⟨⟨Z819,Z6778,Z819,Z819⟩,(R u37 Z1908 37),(R u57 Z2953 57),Z5098⟩,⟨⟨(R u21 Z1099 21),Z6934,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2335,(R u47 Z3219 47),Z5414⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z5478,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z1135,Z6980,Z1135,Z1135⟩,(R Z2379 u102 102),Z3276⟩,⟨⟨Z488,Z5851,Z488,Z488⟩,⟨(R u91 Z1424 91),Z7347,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2656 52),Z3663⟩,⟨⟨Z688,Z6503,Z688,Z688⟩,⟨Z1649,(R Z7670 u108 108),Z1649,Z1649⟩,(R u52 Z2865 52),Z4940⟩,⟨⟨Z918,Z6826,Z918,Z918⟩,(R u121 Z2100 121),(R u52 Z3069 52),Z5191⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5601,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R u87 (R Z1196 u85 85) 87) u95 95),(R Z7021 u108 108),(R (R u87 (R Z1196 u85 85) 87) u95 95),(R (R u87 (R Z1196 u85 85) 87) u95 95)⟩,(R u47 Z2445 47),Z3312⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z5970,(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,⟨(R (R Z1499 u85 85) u95 95),Z7409,(R (R Z1499 u85 85) u95 95),(R (R Z1499 u85 85) u95 95)⟩,(R u37 Z2703 37),Z3750⟩,⟨⟨Z710,Z6717,Z710,Z710⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7732,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,Z2888,Z4995⟩,⟨⟨(R u91 Z977 91),(R Z6867 u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2166 u108 108),(R u121 Z3149 121),Z5357⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5691,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7199,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R Z2484 u108 108) u111 111),Z3412⟩,⟨⟨(R Z615 u108 108),Z6056,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1516,(R Z7468 u108 108),Z1516,Z1516⟩,Z2779,Z3820⟩,⟨⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z6758,(R (R (R u79 Z773 79) u95 95) u111 111),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,(R u37 Z1874 37),(R u121 Z2931 121),Z5051⟩,⟨⟨(R Z1038 u116 116),Z6915,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z2249,Z3199,Z5397⟩⟩,⟨⟨⟨Z406,Z5776,Z406,Z406⟩,⟨(R u27 Z1377 27),(R Z7275 u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u98 Z2586 98),Z3495⟩,⟨⟨Z672,Z6262,Z672,Z672⟩,⟨Z1550,Z7543,Z1550,Z1550⟩,(R Z2829 u23 23),Z4131⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6785,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 Z1915 37),(R u121 Z2974 121),Z5125⟩,⟨⟨(R u21 Z1103 21),Z6940,(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2352,(R Z3258 u111 111),Z5432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5450,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,Z6951,Z1108,Z1108⟩,Z2358,Z3264⟩,⟨⟨(R u65 Z441 65),Z5786,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1384 91),Z7299,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u52 Z2601 52),Z3522⟩,⟨⟨Z677,Z6354,Z677,Z677⟩,⟨Z1620,Z7635,Z1620,Z1620⟩,(R u87 Z2839 87),Z4487⟩,⟨⟨Z883,Z6794,Z883,Z883⟩,(R u8 Z2029 8),(R u121 Z2979 121),Z5144⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5495,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,Z6989,Z1140,Z1140⟩,(R u47 (R Z2406 u15 15) 47),Z3281⟩,⟨⟨Z497,Z5859,Z497,Z497⟩,⟨(R u91 Z1429 91),Z7374,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u52 Z2661 52),Z3689⟩,⟨⟨Z699,(R Z6604 u108 108),Z699,Z699⟩,⟨(R Z1654 u95 95),Z7685,(R Z1654 u95 95),(R Z1654 u95 95)⟩,(R u52 Z2871 52),Z4945⟩,⟨⟨Z927,Z6833,Z927,Z927⟩,Z2117,(R (R Z3102 u108 108) u116 116),Z5321⟩⟩,⟨⟨⟨(R u8 Z147 8),Z5632,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u8 Z1221 8),Z7036,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2450,Z3318⟩,⟨⟨Z578,Z5998,Z578,Z578⟩,⟨Z1504,Z7431,Z1504,Z1504⟩,(R u101 Z2732 101),Z3756⟩,⟨⟨Z715,Z6725,Z715,Z715⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103),Z7805,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103)⟩,Z2899,Z5018⟩,⟨⟨(R u52 Z1005 52),Z6881,(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z2226,Z3174,Z5376⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5735,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1344,Z7232,Z1344,Z1344⟩,(R u121 Z2525 121),Z3420⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z6078,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,⟨Z1533,Z7486,Z1533,Z1533⟩,Z2788,Z3827⟩,⟨⟨(R u79 Z804 79),Z6767,(R u79 Z804 79),(R u79 Z804 79)⟩,(R u37 Z1882 37),(R u121 Z2938 121),Z5082⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u23 23),Z6924,(R (R u21 (R Z1065 u5 5) 21) u23 23),(R (R u21 (R Z1065 u5 5) 21) u23 23)⟩,(R u101 Z2307 101),Z3205,Z5403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5461,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1112,Z6957,Z1112,Z1112⟩,Z2365,Z3269⟩,⟨⟨Z478,Z5799,Z478,Z478⟩,⟨(R u91 Z1392 91),Z7312,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u52 Z2648 52),Z3564⟩,⟨⟨Z681,Z6464,Z681,Z681⟩,⟨Z1629,Z7642,Z1629,Z1629⟩,(R Z2853 u103 103),Z4719⟩,⟨⟨Z906,Z6800,Z906,Z906⟩,Z2054,(R u57 (R u27 Z3012 27) 57),Z5176⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1144 u85 85),Z7010,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u47 Z2438 47),Z3288⟩,⟨⟨Z507,Z5871,Z507,Z507⟩,⟨(R u21 Z1455 21),Z7395,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u52 Z2665 52),Z3727⟩,⟨⟨Z703,Z6622,Z703,Z703⟩,⟨(R u98 Z1753 98),Z7710,(R u98 Z1753 98),(R u98 Z1753 98)⟩,Z2875,Z4953⟩,⟨⟨Z932,(R Z6856 u108 108),Z932,Z932⟩,(R u98 Z2148 98),(R u121 Z3132 121),Z5341⟩⟩,⟨⟨⟨Z187,Z5637,Z187,Z187⟩,⟨(R u87 Z1234 87),Z7180,(R u87 Z1234 87),(R u87 Z1234 87)⟩,Z2454,Z3353⟩,⟨⟨Z596,Z6026,Z596,Z596⟩,⟨Z1508,Z7441,Z1508,Z1508⟩,(R Z2748 u85 85),Z3799⟩,⟨⟨Z720,Z6748,Z720,Z720⟩,⟨(R u52 Z1837 52),Z7816,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R Z2906 u116 116),Z5029⟩,⟨⟨Z1021,Z6903,Z1021,Z1021⟩,Z2233,Z3188,Z5380⟩⟩,⟨⟨⟨(R u8 Z367 8),Z5748,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1350,Z7242,Z1350,Z1350⟩,Z2541,Z3446⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z6098,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,⟨Z1539,Z7514,Z1539,Z1539⟩,(R Z2800 u102 102),Z3868⟩,⟨⟨(R u79 Z810 79),Z6773,(R u79 Z810 79),(R u79 Z810 79)⟩,(R u101 Z1901 101),(R u121 Z2943 121),Z5090⟩,⟨⟨(R u21 Z1096 21),Z6930,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u101 Z2322 101),Z3209,Z5409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5469,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1132,(R Z6975 u108 108),Z1132,Z1132⟩,Z2374,Z3273⟩,⟨⟨Z484,Z5848,Z484,Z484⟩,⟨(R u91 Z1421 91),Z7340,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u52 Z2653 52),Z3613⟩,⟨⟨Z685,Z6492,Z685,Z685⟩,⟨Z1646,Z7665,Z1646,Z1646⟩,Z2862,Z4917⟩,⟨⟨Z913,Z6821,Z913,Z913⟩,Z2064,(R u121 (R u91 Z3041 91) 121),Z5188⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 (R u71 Z1180 71) 87),(R Z7016 u108 108),(R u87 (R u71 Z1180 71) 87),(R u87 (R u71 Z1180 71) 87)⟩,(R u47 Z2442 47),Z3303⟩,⟨⟨Z511,Z5962,Z511,Z511⟩,⟨(R (R Z1494 u85 85) u95 95),(R Z7404 u108 108),(R (R Z1494 u85 85) u95 95),(R (R Z1494 u85 85) u95 95)⟩,(R u52 Z2670 52),Z3746⟩,⟨⟨Z707,Z6714,Z707,Z707⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z7720,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,Z2879,Z4962⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z6862,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,(R u98 Z2161 98),(R u121 Z3142 121),Z5348⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5656,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7191,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2481,Z3376⟩,⟨⟨Z608,Z6044,Z608,Z608⟩,⟨Z1513,Z7465,Z1513,Z1513⟩,Z2776,Z3814⟩,⟨⟨(R u79 (R u71 Z752 71) 79),Z6753,(R u79 (R u71 Z752 71) 79),(R u79 (R u71 Z752 71) 79)⟩,(R u99 Z1851 99),(R Z2910 u116 116),Z5038⟩,⟨⟨Z1032,(R Z6910 u108 108),Z1032,Z1032⟩,Z2242,Z3195,Z5390⟩⟩,⟨⟨⟨(R u8 Z371 8),Z5752,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1356,Z7266,Z1356,Z1356⟩,(R u98 Z2577 98),Z3488⟩,⟨⟨(R u79 Z660 79),Z6222,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1547,Z7521,Z1547,Z1547⟩,(R Z2805 u102 102),Z3882⟩,⟨⟨Z822,Z6779,Z822,Z822⟩,(R u37 Z1909 37),(R u57 Z2955 57),Z5115⟩,⟨⟨(R u21 Z1100 21),Z6935,(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2348,(R u47 Z3225 47),Z5415⟩⟩⟩,⟨⟨⟨⟨Z35,Z5485,Z35,Z35⟩,⟨Z1136,Z6981,Z1136,Z1136⟩,(R Z2380 u102 102),Z3277⟩,⟨⟨Z491,Z5852,Z491,Z491⟩,⟨(R u91 Z1425 91),Z7350,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u52 Z2657 52),Z3665⟩,⟨⟨Z689,Z6504,Z689,Z689⟩,⟨Z1650,(R Z7672 u108 108),Z1650,Z1650⟩,(R u52 Z2866 52),Z4941⟩,⟨⟨Z920,Z6827,Z920,Z920⟩,(R u121 Z2102 121),(R u52 Z3072 52),Z5192⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5604,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1201,Z7024,Z1201,Z1201⟩,Z2446,Z3313⟩,⟨⟨(R u91 Z554 91),Z5974,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,Z7423,Z1500,Z1500⟩,(R u37 (R u21 Z2710 21) 37),Z3752⟩,⟨⟨Z711,Z6719,Z711,Z711⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R Z7797 u108 108),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,Z2889,Z4998⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R Z6868 u108 108),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,Z2170,(R u121 Z3150 121),Z5359⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5703,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1307,Z7207,Z1307,Z1307⟩,(R (R Z2486 u108 108) u111 111),Z3413⟩,⟨⟨(R Z616 u108 108),Z6058,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1517,(R Z7471 u108 108),Z1517,Z1517⟩,Z2780,Z3822⟩,⟨⟨Z777,Z6761,Z777,Z777⟩,(R u37 Z1875 37),(R u121 Z2932 121),Z5052⟩,⟨⟨(R Z1039 u116 116),Z6916,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z2276,Z3200,Z5399⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5779,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1378 91),(R Z7277 u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u98 Z2587 98),Z3496⟩,⟨⟨Z673,Z6264,Z673,Z673⟩,⟨Z1551,Z7544,Z1551,Z1551⟩,(R Z2830 u23 23),Z4163⟩,⟨⟨(R u65 Z859 65),(R Z6786 u108 108),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u47 (R u37 Z1960 37) 47),(R u121 Z2975 121),Z5127⟩,⟨⟨(R u21 Z1104 21),Z6943,(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2353,(R Z3259 u95 95),Z5436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23100 ok23100)
