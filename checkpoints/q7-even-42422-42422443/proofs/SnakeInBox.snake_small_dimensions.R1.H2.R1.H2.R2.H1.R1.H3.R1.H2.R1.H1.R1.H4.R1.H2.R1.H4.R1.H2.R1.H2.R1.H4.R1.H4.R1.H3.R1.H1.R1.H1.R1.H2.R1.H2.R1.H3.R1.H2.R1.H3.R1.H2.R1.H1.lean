import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s35719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 8781541995173441486908) (lf 57349)) (node (lf 10920724719606218129416) (lf 864786795295408174) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8486466154191170060422) (lf 9150666008041444212760) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664419893416) (lf 655411) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 92919001325701) (lf 3195245) (lf 92919001325701) (lf 92919001325701)) (node (lf 7583703081) (lf 963877535526600768) (lf 7583703081) (lf 7583703081)) (node (lf 5839167571) (lf 9298113862040845713436) (lf 5839167571) (lf 5839167571)) (node (lf 70926083956785) (lf 129751499767816) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1237015) (lf 131951060148336) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 1080987068958376032) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 8265042160611307880494) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 10335420442) (lf 2056315) (lf 2056315))) (node (node (lf 999903581552459918) (lf 1116999920441557020) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1135011022429913244) (lf 864783497096069160) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876069) (lf 9298276015816687157320) (lf 1876069) (lf 1876069)) (node (lf 70926889590849) (lf 8707709957593427836942) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1335435) (lf 3260741) (lf 1062971565098647632) (lf 1335435)) (node (lf 12416524425) (lf 1135002772938129454) (lf 12416524425) (lf 12416524425)) (node (lf 13490495625) (lf 7084306414808068325404) (lf 13490495625) (lf 13490495625)) (node (lf 1126030764565946594) (lf 1466496) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 9961593105864873598982) (lf 3449251) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8855301943827497287824) (lf 954873085252239432) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14295916741) (lf 9372026939125384740892) (lf 14295916741) (lf 14295916741)) (node (lf 2056437) (lf 7305703361494888349704) (lf 2056437) (lf 2056437))) (node (node (lf 31337759285257) (lf 878300893584719896) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711688377) (lf 1144039662764933220) (lf 16711688377) (lf 16711688377)) (node (lf 16980386011) (lf 9150449850652492824628) (lf 16980386011) (lf 16980386011)) (node (lf 9372081034554964132026) (lf 108863462883376) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1297089473536032792) (lf 954849991749959710) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12819325103) (lf 1116994971833925690) (lf 12819325103) (lf 12819325103)) (node (lf 16443613413) (lf 9150666049822886068324) (lf 16443613413) (lf 16443613413)) (node (lf 3416479) (lf 6936714443421567451156) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 1026927929504596020) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 6862999529118679597084) (lf 1925339) (lf 1925339)) (node (lf 1135037413930598604) (lf 135800692539428) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (node (lf 93091568007182266614972436) (lf 1008922874092453972) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104422856248573974) (lf 9298239963929923944478) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566565) (lf 1062924286098538504) (lf 8389566565) (lf 8389566565))) (node (node (lf 87421711769747) (lf 1116976279800709144) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026805) (lf 1135043454868357240) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 9298276008120105762874) (lf 1826911) (lf 1826911)) (node (lf 16980549821) (lf 129755526299716) (lf 16980549821) (lf 16980549821))) (node (node (lf 125906229469349) (lf 783718703467708456) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115624304824) (lf 1144031962760986710) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911075) (lf 999897532694511624) (lf 16040911075) (lf 16040911075)) (node (lf 3326223) (lf 8707601877799440515098) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134610055) (lf 3293535) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221903) (lf 1008913531397734458) (lf 131403519221903) (lf 131403519221903)) (node (lf 6375989263) (lf 9371783744745506291740) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762366017742) (lf 1112519963132674118) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83417800140907063963435012) (lf 102264246198330) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515699) (lf 1026938372113596502) (lf 1515699) (lf 1515699)) (node (lf 15101239497) (lf 7379562412976084877352) (lf 15101239497) (lf 15101239497)) (node (lf 9298276040562678857908) (lf 9530507278) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302559) (lf 864776899690758172) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 954848892573876252) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194654) (lf 9150666030031676768320) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1148555360443678910) (lf 15838740588) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15503532199) (lf 1026913083346157608) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910645915652) (lf 7822122132363240767512) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16711999657) (lf 11811577904) (lf 16711999657) (lf 16711999657)) (node (lf 3408169) (lf 8191237164420267802660) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 286739) (lf 3506487) (lf 8707755023276515573828) (lf 286739)) (node (lf 97318121824393) (lf 954870335063883822) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 6420178592157042720796) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742819) (lf 14898937907) (lf 7315742819) (lf 7315742819))) (node (node (lf 6198790635083801870468) (lf 3441009) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318524493969) (lf 1026927930309902400) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916691) (lf 9298122869240100470812) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107185) (lf 7305550239107557474312) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84023517438318590189256710) (lf 138548129915004) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543145) (lf 1135030264486920288) (lf 4362543145) (lf 4362543145)) (node (lf 6107586587) (lf 9298239972726016966702) (lf 6107586587) (lf 6107586587)) (node (lf 8523833435) (lf 10335813658) (lf 8523833435) (lf 8523833435))) (node (node (lf 4362330141) (lf 1144021518205829148) (lf 4362330141) (lf 4362330141)) (node (lf 4362592303) (lf 1116985076229275688) (lf 4362592303) (lf 4362592303)) (node (lf 59930162274341) (lf 9298239993616737894484) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926621089889) (lf 8707754993589701623822) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1597603) (lf 3227975) (lf 130850474541136) (lf 1597603)) (node (lf 1342130966965370914) (lf 837768496066019380) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1486246157188972610) (lf 9297915703657241051164) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8389533805) (lf 882803943187972116) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600770206283894702214) (lf 3187075) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 417827) (lf 1026930679290298440) (lf 417827) (lf 417827)) (node (lf 2007253) (lf 7084360459103108497438) (lf 2007253) (lf 2007253)) (node (lf 2056439) (lf 8781442887394336833544) (lf 2056439) (lf 2056439))) (node (node (lf 10268893333) (lf 900803497686532120) (lf 10268893333) (lf 10268893333)) (node (lf 9150449853405299277976) (lf 1117019164512288870) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101239453) (lf 8412670159695316156468) (lf 15101239453) (lf 15101239453)) (node (lf 70926889558125) (lf 130853695766576) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 811043) (lf 1008893187278503966) (lf 811043) (lf 811043)) (node (lf 17114325167) (lf 954868683783176256) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 9372081028500401651824) (lf 16443547813) (lf 16443547813)) (node (lf 3383707) (lf 7231970434992514236436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543577607) (lf 3490133) (lf 1543577607) (lf 1543577607)) (node (lf 3154436111) (lf 1080971125033140276) (lf 3154436111) (lf 3154436111)) (node (lf 1679557) (lf 8855247889082935050268) (lf 1679557) (lf 1679557)) (node (lf 62129856897071) (lf 891809487940640816) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403094675) (lf 107212585435160) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 1035944471856726100) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967038103) (lf 9150368779262130241576) (lf 14967038103) (lf 14967038103)) (node (lf 7852564533) (lf 1062924287440945160) (lf 7852564533) (lf 7852564533))) (node (node (lf 8043618171440365453450) (lf 1143997877564981272) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124085) (lf 1144052853146370172) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451415) (lf 8855337980866691924032) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023825007) (lf 122059079008326) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 1026913085091496068) (lf 837761898996252712) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1597507) (lf 1117018061578109028) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 12013649934) (lf 16040911015) (lf 16040911015)) (node (lf 3227927) (lf 7305757414586021543962) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13356032135) (lf 3375461) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176731410598) (lf 1080971125435793466) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 13893165199) (lf 8412580074508629049372) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762097385646) (lf 1071978769118249054) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 99516071190675) (lf 109960827592776) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023609) (lf 1080981571400237142) (lf 2023609) (lf 2023609)) (node (lf 14295834777) (lf 8855337967672552390696) (lf 14295834777) (lf 14295834777)) (node (lf 974935) (lf 107762072190996) (lf 974935) (lf 974935))) (node (node (lf 2080563215) (lf 954870333855924252) (lf 2080563215) (lf 2080563215)) (node (lf 106115557187741) (lf 1134992877669023772) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 9372062987713613070400) (lf 1843297) (lf 1843297)) (node (lf 70927023841401) (lf 6493920524759159963662) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15503581351) (lf 1080956278874701864) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 9371648634557661675544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175112361) (lf 12616958003) (lf 16175112361) (lf 16175112361)) (node (lf 3195179) (lf 891802891542118436) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1071964472044535876) (lf 1204357)) (node (lf 97318121808009) (lf 1026916381881040942) (lf 97318121808009) (lf 97318121808009)) (node (lf 1477224663142137864) (lf 8264852999531353325596) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8255299691) (lf 15839158380) (lf 8255299691) (lf 8255299691))) (node (node (lf 7379454317793767399558) (lf 3391859) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 132503030849681) (lf 1080971125838446656) (lf 132503030849681) (lf 132503030849681)) (node (lf 46734814781461) (lf 9371954881531346681884) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007733) (lf 8191020976244990836744) (lf 1007733) (lf 1007733))) (node (node (lf 10671546515) (lf 702645114081869848) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 1035953271707844708) (lf 8120639529) (lf 8120639529)) (node (lf 1794259) (lf 8264979113515059462196) (lf 1794259) (lf 1794259)) (node (lf 17114833147) (lf 108862657576996) (lf 17114833147) (lf 17114833147))) (node (node (lf 6510092319) (lf 878297595452440606) (lf 6510092319) (lf 6510092319)) (node (lf 8523341883) (lf 1008901983707070510) (lf 8523341883) (lf 8523341883)) (node (lf 13134568224772871192612) (lf 9150621006130030886998) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 116061638510497148659695712) (lf 999877191192526862) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 499749) (lf 900818890849321012) (lf 499749) (lf 499749)) (node (lf 1925325) (lf 7379481341585722294300) (lf 1925325) (lf 1925325)) (node (lf 139104396091627) (lf 135799618797588) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 97316511015049) (lf 3391869) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466531) (lf 1117002668079775816) (lf 1466531) (lf 1466531)) (node (lf 16443416773) (lf 9371783745845017919518) (lf 16443416773) (lf 16443416773)) (node (lf 2056371) (lf 8707709954294892953608) (lf 2056371) (lf 2056371))) (node (node (lf 12416393353) (lf 1008889888743620632) (lf 12416393353) (lf 12416393353)) (node (lf 105016045559963) (lf 1144040762276560998) (lf 105016045559963) (lf 105016045559963)) (node (lf 14295867549) (lf 9298023806540972556346) (lf 14295867549) (lf 14295867549)) (node (lf 14020102025499227553852) (lf 12617121852) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1351717) (lf 1080950781316562974) (lf 1351717) (lf 1351717)) (node (lf 4362575921) (lf 1080969473349779520) (lf 4362575921) (lf 4362575921)) (node (lf 134705543946405) (lf 9127780360) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260681) (lf 8191237155624174780436) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3473751) (lf 2617368583) (lf 2617368583)) (node (lf 7449468943) (lf 1135014320561684532) (lf 7449468943) (lf 7449468943)) (node (lf 5436465223) (lf 7084387479601361141788) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567834702) (lf 1112497972765573188) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7748434236364146507923) (lf 86871082819614) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1117009265149542484) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711868629) (lf 7379535391378320605224) (lf 16711868629) (lf 16711868629)) (node (lf 16712114389) (lf 96766553096206) (lf 16712114389) (lf 16712114389))) (node (node (lf 4093878299) (lf 756690508633669660) (lf 4093878299) (lf 4093878299)) (node (lf 8389107771) (lf 810731505474502680) (lf 8389107771) (lf 8389107771)) (node (lf 105784551419033653416149022) (lf 9298113881832055013440) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 69827243663423) (lf 14898937936) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1368103) (lf 900812293779554344) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 1144046256412147824) (lf 1630403) (lf 1630403)) (node (lf 16175128805) (lf 12013699092) (lf 16175128805) (lf 16175128805)) (node (lf 3195163) (lf 8191246166121964421146) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740061028098481635332) (lf 3539301) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1450033) (lf 1135014320964337722) (lf 1450033) (lf 1450033)) (node (lf 1071978770998018190) (lf 7822320292945868685340) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946257) (lf 84671522357256) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136316053) (lf 117657408987222) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564839) (lf 1135024766928781398) (lf 1564839) (lf 1564839)) (node (lf 16711950489) (lf 9150666016837537234984) (lf 16711950489) (lf 16711950489)) (node (lf 2023639) (lf 129752305074196) (lf 2023639) (lf 2023639))) (node (node (lf 87421577519247) (lf 1008913529384468508) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138589) (lf 963857191340261406) (lf 106115557138589) (lf 106115557138589)) (node (lf 8657838161) (lf 8855446071655795523656) (lf 8657838161) (lf 8657838161)) (node (lf 70927023808625) (lf 693632413309550606) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 26940786663433) (lf 1134999474403246120) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217821735768226848834) (lf 9150395792063801491480) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712081609) (lf 13153894451) (lf 16712081609) (lf 16712081609)) (node (lf 3440943) (lf 8707709976285125509168) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 108860241739846) (lf 1204359)) (node (lf 11342749833) (lf 1080959577409585198) (lf 11342749833) (lf 11342749833)) (node (lf 13490512009) (lf 9371657643955939688476) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 15973376110) (lf 15906726115) (lf 15906726115))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 132504104607889) (lf 1135014321366990912) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531287650685304852) (lf 8855473069064303984668) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 811091) (lf 7305649318299359805448) (lf 811091) (lf 811091))) (node (node (lf 1677910037) (lf 878294296514854936) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 1117018065000661092) (lf 12416622745) (lf 12416622745)) (node (lf 16846151899) (lf 7822284277342989189172) (lf 16846151899) (lf 16846151899)) (node (lf 17114816747) (lf 130852890460196) (lf 17114816747) (lf 17114816747))) (node (node (lf 1297071879068287000) (lf 878304192522305566) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12953575611) (lf 1135002773273673774) (lf 12953575611) (lf 12953575611)) (node (lf 15369789637) (lf 9298240000213807661152) (lf 15369789637) (lf 15369789637)) (node (lf 3162371) (lf 7231817312605183361044) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 10000343173) (lf 10000343173)) (node (lf 7315267621) (lf 963869285632622644) (lf 7315267621) (lf 7315267621)) (node (lf 1925327) (lf 8486285986010308657180) (lf 1925327) (lf 1925327)) (node (lf 9298240007368016167116) (lf 882803944261713956) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11812348046) (lf 3359103) (lf 11812348046) (lf 11812348046)) (node (lf 33538661720085) (lf 1144024265844047944) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 9371846796239801221150) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389599349) (lf 891787498379329544) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738724379) (lf 1035911486507892760) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 1135039060579942512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266031145116) (lf 9371846811632964010042) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 139105067180221) (lf 12617515068) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 55528894308389) (lf 1134993976845107230) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691421873) (lf 1080973871396290632) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 891811141637423112) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211535) (lf 999880487445594132) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 9597689991) (lf 9597689991)) (node (lf 97318524477583) (lf 878307492936286266) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989319) (lf 8412553052910864777244) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 1071964475467087940) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29139004497941) (lf 95667176431662) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 1144030862913814612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255833) (lf 8855274917277769089064) (lf 15101255833) (lf 15101255833)) (node (lf 16980549813) (lf 9530114062) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537361557) (lf 810733704162213916) (lf 10537361557) (lf 10537361557)) (node (lf 68723839311925) (lf 756690508969213980) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862815) (lf 9298167925027583557696) (lf 140202833862815) (lf 140202833862815)) (node (lf 140204578824415) (lf 129757271130206) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6912598055) (lf 963862688562855976) (lf 6912598055) (lf 6912598055)) (node (lf 55531042054213) (lf 6198808653873847435288) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081639) (lf 11006271524) (lf 16712081639) (lf 16712081639)) (node (lf 3244321) (lf 7305757420083579682852) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205152083657170948) (lf 3457383) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 35737416622121) (lf 900827140743299136) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271052884099144) (lf 9371846795140289593372) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 62129856716849) (lf 107761266884616) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957885309074) (lf 125353990381668) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023591) (lf 1026943873429831776) (lf 2023591) (lf 2023591)) (node (lf 1117015867253227672) (lf 9150422825756193669166) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1693419988264583224) (lf 96767358402586) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 122608365592719) (lf 1035935127148740636) (lf 122608365592719) (lf 122608365592719)) (node (lf 864795044787683484) (lf 1134993977180651550) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15504023779) (lf 9371981927318366765128) (lf 15504023779) (lf 15504023779)) (node (lf 70927023743041) (lf 7305703364793423233038) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10920724719606218145828) (lf 810743599766863918) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 127008023060679) (lf 9371846792941266337816) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664420122824) (lf 13288128563) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3391797) (lf 8707755012281399296048) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 1062952873400860732) (lf 155655)) (node (lf 97318121824421) (lf 878307492130979886) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489704943750) (lf 9372026936926361485336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664285675688) (lf 1466448) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 92919001391241) (lf 3162479) (lf 92919001391241) (lf 92919001391241)) (node (lf 62126769446953) (lf 1008911878976176192) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107603027) (lf 9371900838335818137628) (lf 6107603027) (lf 6107603027)) (node (lf 13577380161132323242032) (lf 130851011411976) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 2080579607) (lf 131954482741360) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 1117015862219309152) (lf 3825639465) (lf 3825639465)) (node (lf 6376087635) (lf 9371846805035894243374) (lf 6376087635) (lf 6376087635)) (node (lf 8523849851) (lf 122056126218266) (lf 8523849851) (lf 8523849851))) (node (node (lf 999903581552427150) (lf 1134992877333479452) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1135012671898681500) (lf 900812294115098664) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 59930162520133) (lf 9372062992111659581512) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889525345) (lf 7305793436785970806798) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1597579) (lf 3342661) (lf 1071978764487606352) (lf 1597579)) (node (lf 6789194545579406164104) (lf 1135014320159031342) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646729) (lf 8264898035527627112476) (lf 1646729) (lf 1646729)) (node (lf 1941613) (lf 1048695) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365063) (lf 3473785) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080969475564830864) (lf 963880284506996808) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14295916693) (lf 9298275991627431346204) (lf 14295916693) (lf 14295916693)) (node (lf 2007267) (lf 792708306576998408) (lf 2007267) (lf 2007267))) (node (node (lf 3825410057) (lf 837753102903230488) (lf 3825410057) (lf 3825410057)) (node (lf 12416524441) (lf 1080990363735162982) (lf 12416524441) (lf 12416524441)) (node (lf 16980336797) (lf 9371810779537410097204) (lf 16980336797) (lf 16980336797)) (node (lf 2072701) (lf 11811815472) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 954870333990141982) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 1135009370343440442) (lf 12819325087) (lf 12819325087)) (node (lf 15906676933) (lf 9372026978707803340900) (lf 15906676933) (lf 15906676933)) (node (lf 3482023) (lf 8191093040436098662420) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (node (lf 3288719375) (lf 1035926879670681652) (lf 3288719375) (lf 3288719375)) (node (lf 1794187) (lf 7084360458003596869660) (lf 1794187) (lf 1794187)) (node (lf 1135039063399366860) (lf 1112519960850972708) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447589) (lf 1008922877850550356) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038163) (lf 9372026940224896368670) (lf 14967038163) (lf 14967038163)) (node (lf 8389566549) (lf 1071931485487497224) (lf 8389566549) (lf 8389566549))) (node (node (lf 6862900449933387776138) (lf 1116999920173121560) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362575931) (lf 1135043458626453624) (lf 4362575931) (lf 4362575931)) (node (lf 69825498701911) (lf 7822320312737077985344) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980484285) (lf 130855037943876) (lf 16980484285) (lf 16980484285))) (node (node (lf 125906229436549) (lf 878297596123529256) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624304816) (lf 1035951069262037088) (lf 106115624304816) (lf 106115624304816)) (node (lf 15504007367) (lf 1071955126732570632) (lf 15504007367) (lf 15504007367)) (node (lf 3178773) (lf 8191147086930162090010) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 1026927929907249210) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731087) (lf 7379562406379015110684) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017710) (lf 129754385449040) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 83418980732527781374738436) (lf 107214867136570) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564857) (lf 1026938375871692886) (lf 1564857) (lf 1564857)) (node (lf 16711950549) (lf 9150449844055423057960) (lf 16711950549) (lf 16711950549)) (node (lf 991351) (lf 90169885884436) (lf 991351) (lf 991351))) (node (node (lf 2080595991) (lf 878307490923020316) (lf 2080595991) (lf 2080595991)) (node (lf 8389107741) (lf 1008892088102420508) (lf 8389107741) (lf 8389107741)) (node (lf 9371954918371161129118) (lf 9298239982621621616704) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1148555360443547838) (lf 15972958318) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 11745419427) (lf 1026927928699289640) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172896167502018) (lf 8412417942723020161048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503794345) (lf 12013928496) (lf 15503794345) (lf 15503794345)) (node (lf 3457321) (lf 8707745998485074772004) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 9518817198302440767492) (lf 3522871) (lf 8781541999571487998020) (lf 9518817198302440767492)) (node (lf 11879653543) (lf 963865987097739310) (lf 11879653543) (lf 11879653543)) (node (lf 44535120453641) (lf 6862900449926877265948) (lf 44535120453641) (lf 44535120453641)) (node (lf 8255283307) (lf 14899634270) (lf 8255283307) (lf 8255283307))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132503030849705) (lf 1035933476740448320) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 9371909845535072895004) (lf 14430134419) (lf 14430134419)) (node (lf 16175194289) (lf 639585919246123016) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268893331) (lf 138551552508028) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 1144037459983581280) (lf 4362543129) (lf 4362543129)) (node (lf 8255135771) (lf 9372026949020989390894) (lf 8255135771) (lf 8255135771)) (node (lf 8523833403) (lf 96768029491236) (lf 8523833403) (lf 8523833403))) (node (node (lf 6509813789) (lf 756691608145297438) (lf 6509813789) (lf 6509813789)) (node (lf 4362592287) (lf 1134999474738790440) (lf 4362592287) (lf 4362592287)) (node (lf 64328208785445) (lf 9372081013107238862932) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926621089857) (lf 8781541969884674048014) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 1062971566440939614) (lf 7158066364012550996100)) (node (lf 401445) (lf 878304193998700596) (lf 401445) (lf 401445)) (node (lf 1695949) (lf 9371702679952213475356) (lf 1695949) (lf 1695949)) (node (lf 8389501029) (lf 1112496870032703508) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 417811) (lf 1035937878545055816) (lf 417811) (lf 417811)) (node (lf 1745045) (lf 9371756724247253647390) (lf 1745045) (lf 1745045)) (node (lf 2023651) (lf 792708309798223880) (lf 2023651) (lf 2023651))) (node (node (lf 10268893321) (lf 900827138058944536) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 1135033559263707238) (lf 1531963) (lf 1531963)) (node (lf 16980385997) (lf 9372026952319524274228) (lf 16980385997) (lf 16980385997)) (node (lf 70926889492541) (lf 11812208688) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11208532131) (lf 1008913529518686238) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 1008911879311720512) (lf 17114325151) (lf 17114325151)) (node (lf 15369543845) (lf 9372081032898448162936) (lf 15369543845) (lf 15369543845)) (node (lf 3178761) (lf 7305757411287486660628) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 7449468967) (lf 1116991672963498036) (lf 7449468967) (lf 7449468967)) (node (lf 15906480325) (lf 9150395794262824747036) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574767) (lf 891809491229130800) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 85771571781660) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 1035944475614822484) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430036119) (lf 9371729708147047514152) (lf 14430036119) (lf 14430036119)) (node (lf 7852433461) (lf 81373390077966) (lf 7852433461) (lf 7852433461))) (node (node (lf 8043618172539877081226) (lf 1144021517937393688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504349) (lf 1144052856904466556) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451359) (lf 9150485886046581620800) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023726687) (lf 129755660517446) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8412526037914533249156) (lf 878304193193394216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 1144039659342381156) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 9530433550) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 8191201130125690634266) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3391845) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071953480082833550) (lf 1116994971498381370) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040845519) (lf 8855301932278463594524) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 135804585246814) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516339658901) (lf 109964250185800) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564851) (lf 1117010364661170262) (lf 1564851) (lf 1564851)) (node (lf 16711852185) (lf 9371846801737359360040) (lf 16711852185) (lf 16711852185)) (node (lf 2040055) (lf 108861583835156) (lf 2040055) (lf 2040055))) (node (node (lf 6375596055) (lf 963856091493089308) (lf 6375596055) (lf 6375596055)) (node (lf 139101174472891) (lf 783713206245113886) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329681) (lf 9372081002112122585152) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841393) (lf 7231790287708884205582) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15503515783) (lf 1080971124227833896) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172895966150788) (lf 8855193843688383250456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711983305) (lf 12617932860) (lf 16711983305) (lf 16711983305)) (node (lf 3391789) (lf 1062939679261327396) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 999907975236288582) (lf 1335429)) (node (lf 11879653541) (lf 1026927929101942830) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 8486213928416270598172) (lf 13490512069) (lf 13490512069)) (node (lf 909419) (lf 15838666860) (lf 909419) (lf 909419))) (node (node (lf 7379454317793767399556) (lf 3473779) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 106114751733905) (lf 1116998270033264704) (lf 106114751733905) (lf 106114751733905)) (node (lf 64327135043605) (lf 8855464061865049227292) (lf 64327135043605) (lf 64327135043605)) (node (lf 958563) (lf 666607520231620616) (lf 958563) (lf 958563))) (node (node (lf 14429708439) (lf 878287699444989976) (lf 14429708439) (lf 14429708439)) (node (lf 8120639513) (lf 1080989264223535204) (lf 8120639513) (lf 8120639513)) (node (lf 2056411) (lf 9150422829054728552500) (lf 2056411) (lf 2056411)) (node (lf 16980599019) (lf 11006509092) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362313753) (lf 810734803673841694) (lf 4362313753) (lf 4362313753)) (node (lf 4228243487) (lf 1026916382216585262) (lf 4228243487) (lf 4228243487)) (node (lf 13134604253569890156580) (lf 9298239994716249522262) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 116061638510497148659564608) (lf 8781713106670514438158) (lf 116061638510497148659564608) (lf 116061638510497148659564608)))) (node (node (node (lf 2483200005) (lf 3260747) (lf 2483200005) (lf 2483200005)) (node (lf 892965) (lf 900827139937992756) (lf 892965) (lf 892965)) (node (lf 1679499) (lf 7822203199355556839452) (lf 1679499) (lf 1679499)) (node (lf 139104127639781) (lf 135800021450778) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 96766755192968) (lf 3416479) (lf 96766755192968) (lf 96766755192968)) (node (lf 1466515) (lf 1117002671837872200) (lf 1466515) (lf 1466515)) (node (lf 14295802005) (lf 8855301933377975222302) (lf 14295802005) (lf 14295802005)) (node (lf 1859795) (lf 7305793433487435923464) (lf 1859795) (lf 1859795))) (node (node (lf 828746454143238280) (lf 1008913529116033048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001394393243) (lf 1117024658312331376) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980287645) (lf 8265042167208377647162) (lf 16980287645) (lf 16980287645)) (node (lf 14020088513050675347516) (lf 122058407919676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 55528088969251) (lf 1080971123556745246) (lf 55528088969251) (lf 55528088969251)) (node (lf 8657575997) (lf 1116998270368809024) (lf 8657575997) (lf 8657575997)) (node (lf 9003074083391570215076) (lf 16577003528) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293449) (lf 8781532965983954173972) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 4764852231) (lf 4764852231)) (node (lf 61026049777679) (lf 1144013270727770164) (lf 61026049777679) (lf 61026049777679)) (node (lf 6376005711) (lf 7379535384781250838556) (lf 6376005711) (lf 6376005711)) (node (lf 110620845065368920025317422) (lf 107764152664132) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 107212988088350) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 1117009268907638868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150809) (lf 7822257249148155150376) (lf 14430150809) (lf 14430150809)) (node (lf 16712114357) (lf 103363622961166) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025429) (lf 878294296783290396) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 837753103238774808) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664121374) (lf 8412724209487914467392) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711704186634747966) (lf 15838576720) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3154452519) (lf 900827139132686376) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 1135043455203901560) (lf 1728707) (lf 1728707)) (node (lf 16711999717) (lf 16577101844) (lf 16711999717) (lf 16711999717)) (node (lf 3277083) (lf 7231916400593078714404) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205143286557491204) (lf 3359079) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288719401) (lf 1144016569262653498) (lf 3288719401) (lf 3288719401)) (node (lf 62128917192777) (lf 8265042150715703230492) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 90169080578056) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136348821) (lf 117660831580246) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564823) (lf 1144031962425442390) (lf 1564823) (lf 1564823)) (node (lf 16711753881) (lf 9298239969427482083368) (lf 16711753881) (lf 16711753881)) (node (lf 2039929) (lf 130851816718356) (lf 2039929) (lf 2039929))) (node (node (lf 105014032031887) (lf 1026906486276390940) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472885) (lf 1008893187614048286) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843423) (lf 9150593976835685220424) (lf 1843423) (lf 1843423)) (node (lf 70927023808609) (lf 7231862345302922264590) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 26940786647049) (lf 1135014319756378152) (lf 26940786647049) (lf 26940786647049)) (node (lf 98530627489893313900199942) (lf 9371756720948718764056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081577) (lf 13154803780) (lf 16712081577) (lf 16712081577)) (node (lf 3457327) (lf 7305793455477668479024) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 8707863110767084290118) (lf 1335431)) (node (lf 101716705222793) (lf 1080971124630487086) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512009) (lf 6420223628153316507676) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 15972884590) (lf 16846266603) (lf 16846266603))) (node (node (lf 1216014782356905990) (lf 3375481) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 864788446912512144) (lf 1144019867797536832) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12544308434414017740820) (lf 9298194926834138529820) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 811059) (lf 738665111048454152) (lf 811059) (lf 811059))) (node (node (lf 1677910025) (lf 783709907374686232) (lf 1677910025) (lf 1677910025)) (node (lf 16711622837) (lf 1135032459752079460) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 8265006135112823734324) (lf 14967070875) (lf 14967070875)) (node (lf 17114816731) (lf 11006902308) (lf 17114816731) (lf 17114816731))) (node (node (lf 1297089471254331416) (lf 864777999202385950) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12953575599) (lf 1144009972528431150) (lf 12953575599) (lf 12953575599)) (node (lf 15369789605) (lf 9372026976508780085344) (lf 15369789605) (lf 15369789605)) (node (lf 3195139) (lf 693635711844433940) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 11074084997) (lf 11074084997)) (node (lf 7315365937) (lf 1008905281906409524) (lf 7315365937) (lf 7315365937)) (node (lf 1695883) (lf 9150368772665060474908) (lf 1695883) (lf 1695883)) (node (lf 1135039063399416036) (lf 1112496871106445348) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 96766755192968) (lf 3383707) (lf 96766755192968) (lf 96766755192968)) (node (lf 93089501971846011145191444) (lf 1144024269602144328) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856248672326) (lf 8855446048566051340318) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121131109) (lf 8191246156226359771144) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404224882845128286226) (lf 1080947482781679640) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126003273486450842) (lf 1144046256076603504) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266031079580) (lf 8855446063959214129210) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 16980598973) (lf 108864805060676) (lf 16980598973) (lf 16980598973))) (node (node (lf 6778429477) (lf 1135014319085289502) (lf 6778429477) (lf 6778429477)) (node (lf 106115557171377) (lf 1144024266179592264) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400242012121219110) (lf 1112497968739041288) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244303) (lf 8707863083279293595668) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3162463) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221927) (lf 900827140340645946) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731143) (lf 8855274910680699322396) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 1112519962998456388) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 107214061830190) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 1144030866671910996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711868617) (lf 9150422822457658785832) (lf 16711868617) (lf 16711868617)) (node (lf 16443547861) (lf 122055320911886) (lf 16443547861) (lf 16443547861))) (node (node (lf 12684861595) (lf 878300893853155356) (lf 12684861595) (lf 12684861595)) (node (lf 4362575901) (lf 783712106733486108) (lf 4362575901) (lf 4362575901)) (node (lf 140202699579551) (lf 9371954901322555981888) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824383) (lf 130856782774366) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 11342766243) (lf 963877533915988008) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565910847266882) (lf 6420169582758764707864) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16175128777) (lf 12013830180) (lf 16175128777) (lf 16175128777)) (node (lf 3277089) (lf 846766895268331556) (lf 3277089) (lf 3277089)))) (node (node (node (lf 84122371432583) (lf 3506535) (lf 84122371432583) (lf 84122371432583)) (node (lf 62125695688745) (lf 954868683447631936) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513271053890756686) (lf 8265096193911231774748) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186193) (lf 108860778528776) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7822230218758660702340) (lf 125357412974692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023575) (lf 1035951068926492768) (lf 2023575) (lf 2023575)) (node (lf 1117010369560772760) (lf 8855301942174068244526) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1693423836756623416) (lf 103364428267546) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 855771350710796430) (lf 1080949681804935196) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1135012671898730676) (lf 1144001176435408926) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15369789603) (lf 9150666034429723279432) (lf 15369789603) (lf 15369789603)) (node (lf 70927023611969) (lf 8191147080333092323342) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10920688686960707141640) (lf 878300895061114926) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8486466157489772093634) (lf 8855392002071987912728) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664420122792) (lf 13289021510) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3473717) (lf 7305793462074738245692) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 286727) (lf 3424567) (lf 8707863105269526151228) (lf 286727)) (node (lf 92919941079177) (lf 900815592314437678) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 9298275989428408090648) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 974928) (lf 1925227) (lf 1925227))) (node (node (lf 110511187435657) (lf 3285391) (lf 110511187435657) (lf 110511187435657)) (node (lf 11216124835161333678120) (lf 1008913531800387648) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6107619411) (lf 8265105201110486532124) (lf 6107619411) (lf 6107619411)) (node (lf 13577380161132323012656) (lf 9127854088) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 5838675991) (lf 136349106659448) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 1117015865977405536) (lf 3825639449) (lf 3825639449)) (node (lf 8255168603) (lf 8855446057362144362542) (lf 8255168603) (lf 8255168603)) (node (lf 8389615675) (lf 129752707727386) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140077751713934) (lf 1135014318951071772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 954855489643642920) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 9372081006510169096264) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926889525313) (lf 8781532962685419290638) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1335443) (lf 3162439) (lf 1071986461069115472) (lf 1335443)) (node (lf 483375) (lf 1144009972192886830) (lf 483375) (lf 483375)) (node (lf 745551) (lf 8855193845887406506012) (lf 745551) (lf 745551)) (node (lf 68727060930661) (lf 2023552) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 96217938927759) (lf 3506553) (lf 96217938927759) (lf 96217938927759)) (node (lf 434227) (lf 1008916277022687304) (lf 434227) (lf 434227)) (node (lf 14295916693) (lf 9372080982320913285148) (lf 14295916693) (lf 14295916693)) (node (lf 2007251) (lf 8191147077034557440008) (lf 2007251) (lf 2007251))) (node (node (lf 10330428896601853558792) (lf 864774700667502616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622825) (lf 1080990367493259366) (lf 16711622825) (lf 16711622825)) (node (lf 15101239501) (lf 8855337974269622157364) (lf 15101239501) (lf 15101239501)) (node (lf 70926889607277) (lf 122057602613296) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 303139) (lf 963857191004717086) (lf 303139) (lf 303139)) (node (lf 17114325179) (lf 1144016569598197818) (lf 17114325179) (lf 17114325179)) (node (lf 15906676901) (lf 9298276037806919712880) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 7305703368091958116372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (node (lf 7449485359) (lf 1035935128759353396) (lf 7449485359) (lf 7449485359)) (node (lf 1925259) (lf 8264952078723155656732) (lf 1925259) (lf 1925259)) (node (lf 1957999) (lf 882803945067020336) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3309953) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447573) (lf 1026937272601968724) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134471) (lf 9372080983420424912926) (lf 14430134471) (lf 14430134471)) (node (lf 8389566517) (lf 8707863076682223829000) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043492070650799079562) (lf 1134990678310223896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026781) (lf 1144050654123114616) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 7896107289032050409536) (lf 53332690001951) (lf 53332690001951)) (node (lf 1139548161054703804) (lf 13154385988) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 810740302977712260) (lf 810740301231980584) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 106115624272048) (lf 1080987065535823968) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007335) (lf 1112519958971924488) (lf 15504007335) (lf 15504007335)) (node (lf 3195157) (lf 792718205402873882) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3342687) (lf 13355835527) (lf 13355835527)) (node (lf 131404458745999) (lf 1035930178205564986) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972615) (lf 7822284264148849655836) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 135805658841168) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980840614172431630340) (lf 105562781081664) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515687) (lf 1035945571368353878) (lf 1515687) (lf 1515687)) (node (lf 15101239449) (lf 9298023796645367906344) (lf 15101239449) (lf 15101239449)) (node (lf 1040503) (lf 96766955749396) (lf 1040503) (lf 1040503))) (node (node (lf 2080595983) (lf 900805696709787676) (lf 2080595983) (lf 2080595983)) (node (lf 95509714830349899919687708) (lf 1026906486611935260) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9371954918370892693662) (lf 9372026958916594040896) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1148553160883421374) (lf 5682263785514463297550) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15503515811) (lf 1035920282600914984) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 8855139800492854706200) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712081637) (lf 11812134960) (lf 16712081637) (lf 16712081637)) (node (lf 3506473) (lf 8781532974780047196196) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 8781650085962545086532) (lf 1106053)) (node (lf 11342766217) (lf 1008901983371526190) (lf 11342766217) (lf 11342766217)) (node (lf 44535120437257) (lf 7379409283991684235292) (lf 44535120437257) (lf 44535120437257)) (node (lf 893035) (lf 16577708126) (lf 893035) (lf 893035))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751783057) (lf 1035935129564659776) (lf 106114751783057) (lf 106114751783057)) (node (lf 8043744303020015894674) (lf 8412724189696705167388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177905) (lf 8707502788712033533960) (lf 16175177905) (lf 16175177905))) (node (node (lf 10671562903) (lf 139647641542782) (lf 10671562903) (lf 10671562903)) (node (lf 8120705081) (lf 1144037463741677664) (lf 8120705081) (lf 8120705081)) (node (lf 12765696389844703002650) (lf 9298276001523035996206) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8255135803) (lf 103365099356196) (lf 8255135803) (lf 8255135803))) (node (node (lf 4362330137) (lf 878294296917508126) (lf 4362330137) (lf 4362330137)) (node (lf 4228341807) (lf 837765197866680366) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382426180) (lf 8855446079352376918102) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70926620958785) (lf 8707863079980758712334) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1409359877) (lf 3490121) (lf 1071978765695696990) (lf 1409359877)) (node (lf 499761) (lf 864790093830291508) (lf 499761) (lf 499761)) (node (lf 1679555) (lf 6641611578635998052380) (lf 1679555) (lf 1679555)) (node (lf 13429788193594314408036) (lf 81369229582356) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7600842271574581174410) (lf 3277179) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1482931) (lf 1080973871060746312) (lf 1482931) (lf 1482931)) (node (lf 16443416773) (lf 8264979101420431556638) (lf 16443416773) (lf 16443416773)) (node (lf 2056419) (lf 7231970428395444469768) (lf 2056419) (lf 2056419))) (node (node (lf 10268876937) (lf 954870333587488792) (lf 10268876937) (lf 10268876937)) (node (lf 4094124059) (lf 1135033563021803622) (lf 4094124059) (lf 4094124059)) (node (lf 15101173917) (lf 8855301948771138011194) (lf 15101173917) (lf 15101173917)) (node (lf 114852675792889672658419772) (lf 107764756545596) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15235063971) (lf 1026927928028200990) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 1026926277821235264) (lf 1581121) (lf 1581121)) (node (lf 134706081079461) (lf 9127223304) (lf 134706081079461) (lf 134706081079461)) (node (lf 3211529) (lf 8191201126827155750932) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 4764803079) (lf 4764803079)) (node (lf 4228243471) (lf 1116999922052169780) (lf 4228243471) (lf 4228243471)) (node (lf 1941709) (lf 9297969746852769595420) (lf 1941709) (lf 1941709)) (node (lf 69826438324271) (lf 882808889044140092) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403111059) (lf 107212853870620) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460773) (lf 1080980468130512980) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798001593970114710) (lf 7379508369780556333096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 84671925010446) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286173) (lf 711654512359882780) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 711652313672171544) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 8265096213702441074752) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023726655) (lf 130855172161606) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1026919682161262724) (lf 864783496760524840) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581699) (lf 1117024658647875696) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 16577052686) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490073) (lf 8191237158922709663770) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410574) (lf 1116999922454822970) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14966972559) (lf 9150449837458353291292) (lf 14966972559) (lf 14966972559)) (node (lf 1974385) (lf 78074452492296) (lf 1974385) (lf 1974385))) (node (node (lf 117108525703317) (lf 116557897359444) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466535) (lf 1117010368419266646) (lf 1466535) (lf 1466535)) (node (lf 16711950537) (lf 8486466136592473571368) (lf 16711950537) (lf 16711950537)) (node (lf 2089207) (lf 9932767252) (lf 2089207) (lf 2089207))) (node (node (lf 6375596047) (lf 963877533110681628) (lf 6375596047) (lf 6375596047)) (node (lf 103916399665309) (lf 837756401773658142) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510338129) (lf 9371900862525073948744) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841377) (lf 8781316789903305113614) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8486285992611741450374) (lf 1116985075893731368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9371702677753190219800) (lf 1630279) (lf 1630279)) (node (lf 16711983273) (lf 12617441340) (lf 16711983273) (lf 16711983273)) (node (lf 3359023) (lf 1062939680603734052) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3195197) (lf 1062958370958999622) (lf 1597573)) (node (lf 101716168319113) (lf 1035923581135798318) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512069) (lf 8855148809891132719132) (lf 13490512069) (lf 13490512069)) (node (lf 1007723) (lf 16577822828) (lf 1007723) (lf 1007723))) (node (node (lf 1171595) (lf 3506547) (lf 1171595) (lf 1171595)) (node (lf 132504104607913) (lf 1116999922857476160) (lf 132504104607913) (lf 132504104607913)) (node (lf 1531287650685304900) (lf 9150611967044938924060) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 958547) (lf 8191047997842755108872) (lf 958547) (lf 958547))) (node (node (lf 7895918115861830975622) (lf 711652313336627224) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 1080989267981631588) (lf 12953526453) (lf 12953526453)) (node (lf 1794203) (lf 9297996781644673400884) (lf 1794203) (lf 1794203)) (node (lf 16980599003) (lf 122056797306916) (lf 16980599003) (lf 16980599003))) (node (node (lf 6509797401) (lf 878300893987373086) (lf 6509797401) (lf 6509797401)) (node (lf 8523341871) (lf 1080959577745129518) (lf 8523341871) (lf 8523341871)) (node (lf 13134604257418382180388) (lf 8855473106447699329120) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 116061638510497148122693696) (lf 1062927585975828494) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (node (lf 892989) (lf 954862086377865268) (lf 892989) (lf 892989)) (node (lf 1695939) (lf 7895990175650529263644) (lf 1695939) (lf 1695939)) (node (lf 139104396091621) (lf 1112511164086730778) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731948680) (lf 3441021) (lf 9731948680) (lf 9731948680)) (node (lf 1482805) (lf 1135017066589290568) (lf 1482805) (lf 1482805)) (node (lf 16443416725) (lf 9371810767442782191646) (lf 16443416725) (lf 16443416725)) (node (lf 9224480056518695862450) (lf 8191237149027105013768) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269787) (lf 1026904287253135384) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 1117024662070427760) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1135030266031145164) (lf 8855337977568157040698) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 14020102025498824900668) (lf 129754989428796) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 3557105701) (lf 1116979578335592478) (lf 3557105701) (lf 3557105701)) (node (lf 8657575993) (lf 1144019868133081152) (lf 8657575993) (lf 8657575993)) (node (lf 1892455) (lf 882803942382665736) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 891794095449096212) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3539287) (lf 4764917767) (lf 4764917767)) (node (lf 61027123585039) (lf 1144021519816441908) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449747535) (lf 7822257242551085383708) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332567638062) (lf 135802840023108) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46730922074131) (lf 92368641548328) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002857885867424759972) (lf 1135023663659057236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255881) (lf 7896044225443127574568) (lf 15101255881) (lf 15101255881)) (node (lf 16980549861) (lf 107761669537806) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093878293) (lf 783712106397941788) (lf 4093878293) (lf 4093878293)) (node (lf 4362575925) (lf 1080947483117223960) (lf 4362575925) (lf 4362575925)) (node (lf 105785658228184424395685918) (lf 8855446067257749012544) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 115457138711701987074490430) (lf 15972810832) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 6912548903) (lf 954855489308098600) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 1144050654458658936) (lf 1859779) (lf 1859779)) (node (lf 15504023753) (lf 12013748250) (lf 15504023753) (lf 15504023753)) (node (lf 3178785) (lf 8707655926492527198244) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740205152082650513412) (lf 3408231) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362477615) (lf 1144021520219095098) (lf 4362477615) (lf 4362477615)) (node (lf 12396716473473078771784) (lf 8855337961075482624028) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 70926084202577) (lf 96766150443016) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 6641530511650192507012) (lf 123154967126112) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023615) (lf 1144031966183538774) (lf 2023615) (lf 2023615)) (node (lf 1117015867253227720) (lf 9372026945722454507560) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1693423836756623476) (lf 9933160468) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 122606218076303) (lf 1026927927893983260) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472861) (lf 1080950781652107294) (lf 139101174472861) (lf 139101174472861)) (node (lf 1859683) (lf 9371954905720602493000) (lf 1859683) (lf 1859683)) (node (lf 70927023808577) (lf 8191093037137563779086) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 31339370061833) (lf 1144006673658003496) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217785703672605851654) (lf 7379562404179991855128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16174882985) (lf 13154312260) (lf 16174882985) (lf 16174882985)) (node (lf 3309873) (lf 8781532981377116962864) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 8781650087062056714310) (lf 1597575)) (node (lf 12416589993) (lf 1116988374428614702) (lf 12416589993) (lf 12416589993)) (node (lf 1646789) (lf 6641584557038233780252) (lf 1646789) (lf 1646789)) (node (lf 16040943843) (lf 16577839214) (lf 16040943843) (lf 16040943843))) (node (node (lf 1216014783430647814) (lf 3408249) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1080969475564880040) (lf 1144021520621748288) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1531287650685190164) (lf 9150666010240467468316) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 111830139851395718072385586) (lf 8191093033839028895752) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677893641) (lf 878297595049787416) (lf 1677893641) (lf 1677893641)) (node (lf 12953526441) (lf 1135032463510175844) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 8412580087702768582708) (lf 14698569883) (lf 14698569883)) (node (lf 17114816699) (lf 103365904662576) (lf 17114816699) (lf 17114816699))) (node (node (lf 1297089473536049180) (lf 878307491057238046) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12953575583) (lf 954865385248292922) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681061) (lf 9298276029010826690656) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227907) (lf 8707556838504631844884) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3260753) (lf 13221568645) (lf 13221568645)) (node (lf 7315365925) (lf 1008913530995081268) (lf 7315365925) (lf 7315365925)) (node (lf 1794243) (lf 9297942725255005323292) (lf 1794243) (lf 1794243)) (node (lf 1080994218402152652) (lf 1112497970618089508) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11812348040) (lf 3408255) (lf 11812348040) (lf 11812348040)) (node (lf 93091568025198314593337380) (lf 963886877818667092) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672278) (lf 9371954882630858309662) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131093) (lf 8707754990291166740488) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404368998033204142098) (lf 1080947480969371672) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 1144046255204073539) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135026967093543068) (lf 9150666026733141884986) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 16980549869) (lf 13153992772) (lf 16980549869) (lf 16980549869))) (node (node (lf 99517145063587) (lf 1144001176099864606) (lf 99517145063587) (lf 99517145063587)) (node (lf 869299194305118384) (lf 1008923973939626070) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400238163494748198) (lf 98415418146824) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3260687) (lf 8781650059574266019860) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208302727) (lf 3211615) (lf 11208302727) (lf 11208302727)) (node (lf 105015240155279) (lf 954870335869190202) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302181903) (lf 9150422815860589019164) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735727) (lf 135802974240838) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801155093) (lf 98965711314996) (lf 46732801155093) (lf 46732801155093)) (node (lf 466983) (lf 1008923973604081750) (lf 466983) (lf 466983)) (node (lf 14430052505) (lf 9297996775047603634216) (lf 14430052505) (lf 14430052505)) (node (lf 16443547829) (lf 129751902421006) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684861589) (lf 837755301926486044) (lf 12684861589) (lf 12684861589)) (node (lf 4094074909) (lf 837755302262030364) (lf 4094074909) (lf 4094074909)) (node (lf 9371954918371161194702) (lf 8855464081656258527296) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140203773386943) (lf 14899216478) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11745435815) (lf 1008898684836642856) (lf 11745435815) (lf 11745435815)) (node (lf 11953868501719538221060) (lf 6641530511643681980440) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175128745) (lf 11006828580) (lf 16175128745) (lf 16175128745)) (node (lf 3326241) (lf 8707709969688055742500) (lf 3326241) (lf 3326241)))) (node (node (node (lf 92919001325703) (lf 3539303) (lf 92919001325703) (lf 92919001325703)) (node (lf 62126769446959) (lf 954870336271843392) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756680) (lf 8855392004271011168284) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926084186161) (lf 9127460872) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7822230220957683957892) (lf 126453502009446) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361316282518) (lf 1035951072684589152) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253129368) (lf 9150449847353957941294) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2040053) (lf 107762474844186) (lf 2040053) (lf 2040053))) (node (node (lf 999886538786652302) (lf 1080971123422527516) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9298023808194401697948) (lf 783718703803252776) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 9298239987019668127816) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590897) (lf 792711608333107214) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 10920724715757726105608) (lf 837765197531136046) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7896134315035445444742) (lf 8855446045267516456984) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080990369708572840) (lf 13288529990) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3506485) (lf 8707746011679214305340) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 548871) (lf 3473719) (lf 8191246189211708604484) (lf 548871)) (node (lf 11342766245) (lf 900827139535339566) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453701) (lf 6198817663272125448220) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 2023504) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261177481) (lf 3309935) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751783081) (lf 1026926277485690944) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 8855401011470265925660) (lf 14430150867) (lf 14430150867)) (node (lf 16175194349) (lf 7231763262812585050120) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838725143) (lf 136352529252472) (lf 5838725143) (lf 5838725143)) (node (lf 8120639541) (lf 1135030260728823904) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 9150666020136072118318) (lf 6376087579) (lf 6376087579)) (node (lf 8523833451) (lf 130852219371546) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080612377) (lf 1144000076588236828) (lf 2080612377) (lf 2080612377)) (node (lf 4362592315) (lf 1026913083681701928) (lf 4362592315) (lf 4362592315)) (node (lf 64328745918533) (lf 8855446078252865290324) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889394241) (lf 891790796914212878) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597587) (lf 3211591) (lf 129750962896976) (lf 1597587)) (node (lf 483363) (lf 1144021519413788718) (lf 483363) (lf 483363)) (node (lf 876635) (lf 9150341751067296202780) (lf 876635) (lf 876635)) (node (lf 7584194661) (lf 1112479277443743758) (lf 7584194661) (lf 7584194661))) (node (node (lf 6420178585566483398790) (lf 3539321) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 483379) (lf 1008916280780783688) (lf 483379) (lf 483379)) (node (lf 1745093) (lf 6420223629252828135454) (lf 1745093) (lf 1745093)) (node (lf 2007219) (lf 8707655911099364409352) (lf 2007219) (lf 2007219))) (node (node (lf 84122774184073) (lf 878307490654584856) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 1117019160754192486) (lf 16711622809) (lf 16711622809)) (node (lf 16980386005) (lf 9371846808334429126708) (lf 16980386005) (lf 16980386005)) (node (lf 68727732019261) (lf 129754184122416) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 319523) (lf 963877533244899358) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 900825488254632000) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 9372063014101892137072) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 792714903646765076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 1080962875944468532) (lf 61026184060943) (lf 61026184060943)) (node (lf 8634058124478226382986) (lf 8412526031313100505116) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826572574823) (lf 1112496871911751728) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659219) (lf 83572548526104) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 1026937276360065108) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038151) (lf 6862972514117985091624) (lf 14967038151) (lf 14967038151)) (node (lf 7852564565) (lf 8781713103371979554824) (lf 7852564565) (lf 7852564565))) (node (node (lf 8043618172539944263818) (lf 1135014318682636312) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 1144050657881211000) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 8265042170506912530496) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089087) (lf 13288210502) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682362613922) (lf 878300894658461736) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115490054320) (lf 1144037460319125600) (lf 106115490054320) (lf 106115490054320)) (node (lf 16040911047) (lf 9529876494) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 7231970438291049119770) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 855780697969049742) (lf 1080966174479351866) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040714439) (lf 8265006121918684200988) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762365821102) (lf 1062971569863491678) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 83418980840616371656237060) (lf 107215269789760) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515671) (lf 1080981567642140758) (lf 1515671) (lf 1515671)) (node (lf 16711852233) (lf 8265042157312772997160) (lf 16711852233) (lf 16711852233)) (node (lf 974951) (lf 103364025614356) (lf 974951) (lf 974951))) (node (node (lf 6375596059) (lf 954848892238331932) (lf 6375596059) (lf 6375596059)) (node (lf 106115557187765) (lf 1116978479159509020) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371950412022486253726) (lf 9298276011418640646208) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9408965512754617893054) (lf 6051198666989325418510) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11745419399) (lf 1035935127954047016) (lf 11745419399) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 9150287705672744402968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175112393) (lf 16577331248) (lf 16175112393) (lf 16175112393)) (node (lf 3522857) (lf 882795695508586532) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 8781713136357328388164) (lf 1138821)) (node (lf 101716705222821) (lf 1008913530592428078) (lf 101716705222821) (lf 101716705222821)) (node (lf 1477224663142154248) (lf 7895918118056491204636) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7449960547) (lf 15838576691) (lf 7449960547) (lf 7449960547))) (node (node (lf 7379454317793297612932) (lf 3359091) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607919) (lf 1080969473014235200) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 9150593952646429409308) (lf 1744981) (lf 1744981)) (node (lf 132507124990128) (lf 7305577260705321746440) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14429659287) (lf 139651064135806) (lf 14429659287) (lf 14429659287)) (node (lf 3825541145) (lf 1035953267949748324) (lf 3825541145) (lf 3825541145)) (node (lf 1827035) (lf 7084387492795500675124) (lf 1827035) (lf 1827035)) (node (lf 114248139091603012690067514) (lf 107763145932836) (lf 114248139091603012690067514) (lf 114248139091603012690067514))) (node (node (lf 6509813785) (lf 783713205909569566) (lf 6509813785) (lf 6509813785)) (node (lf 4228341791) (lf 864786795630952494) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418382426148) (lf 9150593984532266614870) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926084087873) (lf 8781650056275731136526) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 1071986462277091436) (lf 2483101701)) (node (lf 892977) (lf 878307492533633076) (lf 892977) (lf 892977)) (node (lf 1794253) (lf 6862972507520915324956) (lf 1794253) (lf 1794253)) (node (lf 132507057873125) (lf 98416223453204) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 7600842271574514024582) (lf 3375485) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1532083) (lf 1080973874818842696) (lf 1532083) (lf 1532083)) (node (lf 14295802005) (lf 8855274911780210950174) (lf 14295802005) (lf 14295802005)) (node (lf 2056403) (lf 7305757404690416893960) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 963853892469833752) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665754) (lf 1144040758518464614) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980385949) (lf 9150449853951027707962) (lf 16980385949) (lf 16980385949)) (node (lf 14020102025499227619388) (lf 108864268189756) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1017911383462019235) (lf 1035914785042776094) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8657575999) (lf 1035933477075992640) (lf 8657575999) (lf 8657575999)) (node (lf 130307497435301) (lf 12013600776) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227913) (lf 8707709960891962720276) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 1543626759) (lf 1543626759)) (node (lf 7449600047) (lf 1135006071473012788) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 9371756723147742019612) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 891820490371940420) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161240211) (lf 86871083409438) (lf 14161240211) (lf 14161240211)) (node (lf 134702859460757) (lf 1080980471888609364) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101255893) (lf 7822230227550390878248) (lf 15101255893) (lf 15101255893)) (node (lf 16712114405) (lf 90169483231246) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946378261) (lf 878288799225069596) (lf 1946378261) (lf 1946378261)) (node (lf 4094124061) (lf 783709907710230552) (lf 4094124061) (lf 4094124061)) (node (lf 105785658228184424664186958) (lf 8855392024062220468288) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023595583) (lf 13288603718) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 1026919682362613892) (lf 878307491728326696) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1614019) (lf 1135039057157390448) (lf 1614019) (lf 1614019)) (node (lf 9076870067985174806694) (lf 9932529684) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 891797393983979546) (lf 3162395) (lf 3162395)))) (node (node (node (lf 40134926082057) (lf 3506533) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176664227982) (lf 1135009370007896122) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714383) (lf 9371810766343270563868) (lf 16040714383) (lf 16040714383)) (node (lf 70926084202605) (lf 81372987424776) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 99516071190661) (lf 116561319952468) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466519) (lf 1135024763170685014) (lf 1466519) (lf 1466519)) (node (lf 15101141145) (lf 8855446054063609479208) (lf 15101141145) (lf 15101141145)) (node (lf 2023655) (lf 122055723565076) (lf 2023655) (lf 2023655))) (node (node (lf 52228882915343) (lf 1008892087766876188) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021045) (lf 954849992085504030) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838175) (lf 9371909869724328706120) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841345) (lf 6493947546356924235790) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1384489) (lf 1116999921246863400) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 7084360455804573614104) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369576617) (lf 16577429564) (lf 15369576617) (lf 15369576617)) (node (lf 3408175) (lf 7231970450385677025328) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1071965570347958342) (lf 1138823)) (node (lf 12416524453) (lf 1035935128356700206) (lf 12416524453) (lf 12416524453)) (node (lf 1646791) (lf 9297870667660967264284) (lf 1646791) (lf 1646791)) (node (lf 16040960235) (lf 15972810803) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269899) (lf 3539315) (lf 1269899) (lf 1269899)) (node (lf 132503030800529) (lf 1135012668542779456) (lf 132503030800529) (lf 132503030800529)) (node (lf 1531270608053633044) (lf 9298185919634883772444) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1007715) (lf 7231862342004387381256) (lf 1007715) (lf 1007715))) (node (node (lf 1253401) (lf 756688309610414104) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 1117018061242564708) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 7379562419573154644020) (lf 14967070931) (lf 14967070931)) (node (lf 16980598971) (lf 129753378816036) (lf 16980598971) (lf 16980598971))) (node (node (lf 6510092313) (lf 837756401438113822) (lf 6510092313) (lf 6510092313)) (node (lf 8523341855) (lf 1116988374764159022) (lf 8523341855) (lf 8523341855)) (node (lf 15906676963) (lf 9150666047623862812768) (lf 15906676963) (lf 15906676963)) (node (lf 116061638510494949099438144) (lf 6051225691885624573972) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 4630814725) (lf 4630814725)) (node (lf 4094042149) (lf 954870335466537012) (lf 4094042149) (lf 4094042149)) (node (lf 1794255) (lf 8264925057125391384604) (lf 1794255) (lf 1794255)) (node (lf 132507057823949) (lf 846775147242684452) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96766755192968) (lf 3539325) (lf 96766755192968) (lf 96766755192968)) (node (lf 33538930286613) (lf 1135017070347386952) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 8265042151815214858270) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8781532959386884407304) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 1026927927625547800) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 1135039056821846128) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1008926177527169180) (lf 9298059835337991585850) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 16980599021) (lf 130854501072956) (lf 16980599021) (lf 16980599021))) (node (node (lf 6778331173) (lf 1116999920575774750) (lf 6778331173) (lf 6778331173)) (node (lf 8657575985) (lf 1008916277358231624) (lf 8657575985) (lf 8657575985)) (node (lf 61029808365639) (lf 891787497708085256) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162383) (lf 8781541973183208931348) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 864793392365174842) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465167) (lf 8264979100320919928860) (lf 5436465167) (lf 5436465167)) (node (lf 110621361578709332299202606) (lf 1112511166905303108) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46731190509587) (lf 107213659177000) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 1135023667417153620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950551) (lf 8264979106917989695528) (lf 16711950551) (lf 16711950551)) (node (lf 16980549845) (lf 108861181181966) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386186389) (lf 878297595318222876) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221977629) (lf 711654512695427100) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862871) (lf 9150593972437638709312) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457101795695841518534718) (lf 1048656) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6912532515) (lf 954870334661230632) (lf 6912532515) (lf 6912532515)) (node (lf 1613893) (lf 1144052853481914492) (lf 1613893) (lf 1613893)) (node (lf 15504023721) (lf 16577151002) (lf 15504023721) (lf 15504023721)) (node (lf 3211553) (lf 7231970443788607258660) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740205152083657170950) (lf 3424615) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7583703087) (lf 900825487919087680) (lf 7583703087) (lf 7583703087)) (node (lf 1513262256791076936) (lf 9298059818845317169180) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 70926084202545) (lf 103363220307976) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7822122132367603810436) (lf 123158389719136) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1368215) (lf 1026943869671735392) (lf 1368215) (lf 1368215)) (node (lf 1008923978503880856) (lf 9298275998224501112872) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 13872528070710259515448) (lf 90170288537626) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 122606218043535) (lf 1035913685531148316) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971869) (lf 1116979578671136798) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913040483) (lf 9371972920119112007752) (lf 6913040483) (lf 6913040483)) (node (lf 70927023743073) (lf 7231916388498450808846) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 89462576903014139050622984) (lf 1144021519011135528) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 98531217821735768159698950) (lf 7822284261949826400280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711753897) (lf 16577495108) (lf 16711753897) (lf 16711753897)) (node (lf 3375413) (lf 891809488611885104) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1062958372301406278) (lf 1204363)) (node (lf 11879653513) (lf 1116999921649516590) (lf 11879653513) (lf 11879653513)) (node (lf 13490495625) (lf 6862945485923151052828) (lf 13490495625) (lf 13490495625)) (node (lf 16846282987) (lf 1048627) (lf 16846282987) (lf 16846282987))) (node (node (lf 1216014783430770703) (lf 3424633) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1080961229026295952) (lf 954873081494143048) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1745107) (lf 9298239962830412316700) (lf 1745107) (lf 1745107)) (node (lf 2023669) (lf 7231916385199915925512) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 810731505138958360) (lf 3825410069) (lf 3825410069)) (node (lf 12953526425) (lf 1144039659006836836) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 8855301945472603127860) (lf 16846119067) (lf 16846119067)) (node (lf 16846250171) (lf 107763951239216) (lf 16846250171) (lf 16846250171))) (node (node (lf 1297089473536049176) (lf 900806796221415454) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 17114341567) (lf 1008908580776837178) (lf 17114341567) (lf 17114341567)) (node (lf 125909316706469) (lf 9372063005305799114848) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326211) (lf 8781343814799604269076) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3293521) (lf 11074183301) (lf 11074183301)) (node (lf 1351139265865973796) (lf 1026919680415924276) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 1925315) (lf 9371729701549977747484) (lf 1925315) (lf 1925315)) (node (lf 1135039063399416012) (lf 98417297195044) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 963886881576763476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419007622332438) (lf 9150666011339979096094) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131061) (lf 8781541966586139164680) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404369013426501156891) (lf 1080971123154092056) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 1144046259834699888) (lf 1548349) (lf 1548349)) (node (lf 1135030265628426396) (lf 9298239979323086733370) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 139104664527037) (lf 122058944790596) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125906229436579) (lf 1144021518340046878) (lf 125906229436579) (lf 125906229436579)) (node (lf 869299194305118384) (lf 1080981567977685078) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400242012120989734) (lf 135798813491208) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3293455) (lf 8191093043734633545754) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355786375) (lf 3277151) (lf 13355786375) (lf 13355786375)) (node (lf 131404458762415) (lf 1008908580441292858) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449862223) (lf 9297996768450533867548) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 1112511167039520838) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 107214464483380) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123072213014) (lf 1008923977362178134) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868569) (lf 9371783751342576058408) (lf 16711868569) (lf 16711868569)) (node (lf 16443416757) (lf 130851414065166) (lf 16443416757) (lf 16443416757))) (node (node (lf 103364630364308) (lf 878304192388087836) (lf 103364630364308) (lf 103364630364308)) (node (lf 8389107765) (lf 864776900026302492) (lf 8389107765) (lf 8389107765)) (node (lf 8265145767599913156766) (lf 9298185939426093072448) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1148555360443678942) (lf 130857722298476) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11342766215) (lf 1008913530189774888) (lf 11342766215) (lf 11342766215)) (node (lf 11953940559313576148996) (lf 7084252369413516525592) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711999689) (lf 16577232932) (lf 16711999689) (lf 16711999689)) (node (lf 3375401) (lf 882795692287361060) (lf 3375401) (lf 3375401)))) (node (node (node (lf 84122371432581) (lf 3178861) (lf 84122371432581) (lf 84122371432581)) (node (lf 4362477609) (lf 963875882702389312) (lf 4362477609) (lf 4362477609)) (node (lf 1728595) (lf 9150539909450900865052) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 122054918258696) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822230220957885309060) (lf 126456924602470) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 1080987065200279648) (lf 1515577) (lf 1515577)) (node (lf 1117015867118911640) (lf 9298023799943902789678) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2039993) (lf 108861986488346) (lf 2039993) (lf 2039993))) (node (node (lf 999903581552459926) (lf 1116978478823964700) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1135012671898730652) (lf 837761899331797032) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8634112179769926238370) (lf 9372026963314640552008) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590881) (lf 7231970431693979353102) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10920724719606218145800) (lf 878304193596047406) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486430125394151096454) (lf 9150593950447406153752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117019166727536808) (lf 16577511494) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3522869) (lf 8707755018878469062716) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p35719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94475f47e5812a3a1c1288eb6881f23e40e98017087617c42ec83ff0866003c01185e507ce1bf41388443003e137c27584f1091a3f7c8489099061207fc3ef87e10fca1ea43d087a5109621cc422882d081e2b945878ac515c22bdc373848107de15ac25d4ae5a1722b2457286c707b2120424a50b98dce15dc2de83ef0ae22b7284cc09515162a1c53f8f8314f5424600b843b07fe10cc007802307ce0a6404690989fbf008c22280210bb217942bf85f10dd6424247cc1d3002e10ec2f885d907fe008c22280210bca15fc219800f07ce1bf43758443003e42e47ef84df09d613c424688f921232a948608a7705324242860c7870ef62ad455c87110ec242fe17586b491f301b404a909511e223b447e88f91f070fbc1ec900b04a23e0a85dc1b7150d3f7e219800f00460f9c1388021125224d449c90b10aee1b9c14c81c9124a06dc18481f90fbe1ea443985bd081610247ef50b980da02540379093816a23a2761c2ad05a92c8e591809521250b6615682d8964727a40e98271002e003c5918ec309e242e2761d0bb09d63b0c85ed0a5088610cc04b85350a6e057c1ba829ca177005c00790b9811e3b0e84a89009d17025476182511d15425604a80b4964713b42ef84f309ce136c57f8b2312762b3457386e7061e120408281ff0fbe1ea4425856f09793ad61368eb5212942de00b800f0846425c04650b589a614da859c8e9216301bc46350af888642b6219853a882315a429d440f881e104485583ef161e0f6456450ab95c20f6455e50a9888610cc29e50a786e214ea852c017001e428e096808ea1433c2c84ec2331e4d410e38e9042a13708945354eb59d6a17648514ff38846023275aceb5012a005c0078ff3214210ec21980950046005c007808911b2241447e85e50be20f9c47c83ff11d2426c1f788f109a223b41ec8e8704863a7a84dc0951d12090c7504ff3887610cc0118017001e425c48285e50be2137c27583e707fe426a75ac43b086602540118017001e01b405b890511aa23642f285d90be20f9c47c88fd07fe23a403788c709be13ac47888ed07de0f647c182431fe509b604a826d0c8a3ad484a865b0cba427403680b711aa429448288c70be201bc47450a5812a01b405b88fd121a110c21d84330046005c00790a507fe24142f284df09d613c41f3855d11d223e447888ed11ea150c1f783d9200d429604a806d016e17c4482509da13a428e84b8904a14302dc84fc423011d427604a8017001e17942f8909d011e02dc46a88f911fa1b9c04a80b703aa40cc43987a90fbe427c18788c6a13f06dc0fe509d802e10ec1ff8433001e008c1f384df09d6425c84dc08d11d2426647c88fd11e223b41ec83ef1d65425e04a80b8a12b025400b800f212e425405c808ca12b025484a5097812a108c84ac0b712013ad613680950d162ccc75a909380da02d4480508f836e07e275ac68b13d209c43228eb5155a177c2f584f316462c4c49d86e703aa0c3c81981ff211721cc45d87de9d6b1a2c4f482710c8a3ad42e98b230dce0754480828d151e0c240ff87df0f5221cc2df83ef15ce135c26f8aff032e24ea75ac4050d16005c00785fd0cbe2cec75a808f011a13c41468aff210f1dec5474eb596763ad457f877b210d3ad65898433080a003c01183e709c62b341ec8e7884db110c21d8433012a008c00b800f04d6423c202826d0dde07a4137839b07520e9c84989e916662a3c59d89b10ba6422c1f38b1315fe13c427184d7011e24ec5668ae70ace01bc1ec854d1d69424e14885d91209423e04a826b211e0a4448290918be223a2847c09504d62ccc55686eb09da2bfc8459087951e0a34480426d812a09ac138826d210e27a45998b2303aa1bac3738901051a2a3c184908b15fe13c427184d712762b34573806f020a0fbc24081ff097e1f7c846c8bb1095422e3c3877b166e2cec1d490898e221d82843c2910bca2412136c40504e217f42ff8291051e23f400780210392101400b808d04da235274bce7d1cf2101c73d426d83aa1b9c2198405001e008c1f388f911ca0c240db81f90fbe09b42bb87a911e221cc1f785bc84db134426f88ed118e0f640378e9684d709ac178826ca10b06ac0f647c7904222143e350838a2a0512169c2ad05a54206157871706750f1e157833487870f1c17183c2a0ff356c6cd878b1b3d41f66b08da50ede369a83dc39f0ec541e626383fc903f226440f44c18dd213023f8c25705be1fc4450880487ff0f441ff5077968a2c0c3bd8a928eab1b941ca875504ae23043f9c88d0fe541d615981112089042e086810b0abe110c0155073812a02aa838c323208941be1e58589006e0f7a836c617088d1fa645587e8a0d7091c04e504ba0961fa2834c03703e610240268074a0cf006c0099065843e0232831c31f0789418634e884d20bf22cc44848259152209282ec2df0fee416e45d8800a0b30844046505780a6027282ac2190119414e1d58711208d414645487b6a09f22a43e7504d8fa2412e45587b8a093120425e50478dda15643b150458dde078417e5043874a0cf2820c3a50e3a0ce281fc46f015d40f6376865f207707a42e750398aee163a81bc301054a06ec1aa82bca06b087410582fc9b231b9c3748d9099f30e1c1c48cf8a06715dc2dd503184ea2e5a37ac6e30de92fc6180830b17e1) (ReplayFast.packedGroup 6 0x2d0284dc4810f4a212424c418587560612848c299017141861cf83c4a087110c219809702be0ddc29a433587320cd20c2c097012a044c0c24fb7862a1b7c156837309560b5a75cc8511d3f223443c488f8f52223c34e4e9ba11a1f2a743c8b30ff1287638e876293db1ea440082de91d322ec439465fa0c24122136c26d0cbe27b44748e87143a2352445c88d11153a1e37584f109be27743c78783139a27c45a0c39f0e2242643b14a1d812a3a6a474c09513ea1ddc4ee84f11f6e02d446a465f84da19b432f88e9168a1ddc3bc876b16062a4c5a08905088610ec21980950046007c00b800f016a02e42118fb70c02180c18f84e509b20f9424683fd1d0d23a604a88e91646287475c87791d3e2a0a75cc09516163a7e2788e9b9f6e02d2591c78f0eee2a6a50ec8e50ef22432474c8e909e213cc2758a1d15cb24343bb88f4943b19b484b9095051a42f2474c0951f6e02d447448fd941a089452f48f9944a089453948e9918e24343bb876b11ea242427184ed11d201bc29788ed118e007c00788cb01ee2b9232fc26d088610cc04a8e9f073e410c50e8fb70cbe23e405b890511ea1bfc2738783077e24241ba853691f3197c50e8fb720863a7c13688fd012a23e247ecfb7073e19b42228443012a008c010801f0dfe1bf42ef85eb09ce136c2bf848d016a0a7c37684430876025c04a8b230abe05ec17782f70d6a1d64137465f943a3edc8218e9f04da426c32f88fc9b7b089450648fd812a02d447a465f9f6e02543c1865f0e2223c605a89088cbf1e0c37f8fb7073e1bb43368445087602543b187610cbe1994478847311d20a3405b48f1888a10ec3368665002e008c83c8dbd1d360a3412d82fd09924244474806f1d7223f41f788f09d370254010800f077e02dc463890911d20dcc03788dd038a06d474d4dbd812a0bb46de8267051a42ca32fc6ed073e1d8437f8fb70cbe19b404a83c5016a0a7a84dcfb70dda19b458184fd128213fc300860315621e0c36d84870af211cc0378b411b7a1c4435a4fb7802e003c84f4a1da0863a7c1cf826d0cda005c007831f216e4294095808d078a0f04146909b1f6e2c0c3c18a1ca1371bb4222843b0ec61d9435890b10cc9287650e8b4106d6426a85bc39f0dda13cc26e8b0321321e0c3b187111681429674f909520860e7c376826d120a137c84c87630e2223d43c1890895bb2b7457d83ef15494266221843b012e02540118021002e003c2af810b02f5410e74f839f04da19b421d80950046005c82184ef063e13c427284d90c02180c1fe83c515d62b442bc8271207a28740e988f90dd21bb404b809500da4294095817b136a041c84c87df0f52212c82485410ec61d9435890b18b920bf284cc1ff03f60c0c0d88a4b21271b7416c5043802e003c84f8e9f04da19b42b99042a123025405a88c6a087025405a839f120a1bfc26b83c516460a7a7efc6ed07521d8c3b286b104b60bf27c3c4f112093ade2038db89d4303647d04e9f8dda09b475083a91d3e3ad475b87110ec63e1c7dbc4430876025c04a8017001e108c047812b09be05ec2af4f87812a02d47c380951f0702d44724e9f9d4209b474f8f830dfe13c426b857316470ea437687630d622c8a7c1c3a90dda09b4549878516821c44751c5730ec53a7e04a80b91d3d3a86136866d1f060a847db8e9f920a10ec2198023002e003c27884e309ae42dc27688e507ca0ff4474828321623a8c75084071d3d3ede4728f878f1e23d27c1c26d0cda025414e80b89d6f3adc3c78783152d3ade5418785160d3ad6549878f16053a2684d8a1c9d0f1b542bc86ef088a10ec010800f051a199c2e782ed05e21ad41e0873906e62c9e0e285b29647025c04a801f002e0ea43b2818104b6045417e4ae581b639ba502c14f1ce11f961f78fb6881f0fbc2df426d9d6a09b4222843b0fca103c3458b330cca199c37f85df0ba617245024a118f4a1f32502cb130866003c01183e7155a27a40108017053e0a740e481b7073e281449d808f16452816375809509d62b3405a83d9025638e417e47e584e210ec00b8a1d138228642f285d90be20ffc50a88d905321f941848a008fcb28442bb89c103aa1b9c5028433001e008c1f38017036e07e43ef87a910e616f41f78a0b09be023c48d806f1d2d103e75a8095081e2ccc3f28ab1084623e605a8904830b156c0c247e593da10ec00b800f080a23e41eb8ae50ba20ffc5938e870fca023c04686e703a609c404b829915260c240ff87df0f5221cc7448aeb07de16fc3278b45044a29ac745c2af20853a2654986f109b22c0c83b878716821c443af855b032226d2743c095081a10247c38251202d2b9647c840513da008400b800f0bfe2c5c37783d915a2241414c81c9036e2b940478941164701bc7394ae59526110c21d84d309ca2c0c83b878716821c443af87610756157a47cc4050866008c00788f915c3129c1f249e1855e1bb438e86b491f323e41288f4291f3025476a440f9d6a09b421d8433012a008c00b800f164617942ec85f107ce0ffc20789e513c2274447c84df09d627647c189d491f3274400b800f011e1f944168f3d08123d1a416c40d08163cea3f2ce8b0fca101c416440f802e10ec1368eb5164617c42ec83ff0866003c01185e507ce23e4207808f1d161f944168407012a424a416c0951d12)) (q (ReplayFast.packedGroup 6 0x25664f88097012a008400787cd0ae614a4527817d15aa071406e89b9036a3e5c0b28f66928b245c00b800f13ea2d243c086b9153625642708945011e2ae403789970a52261a4cbc0971409256656c895901ba036c52987cd130d25664fa8097012a008400790a90f9a15cc529817d038a26f40da8f6702da3e8a3e6c09706e2057a3e5c26d030a23c448b8195003e003c06987cb13ea2d243c0877d0d722a6c59d87cd128a03dc1b890bd0785251618986e309c2133c55c8af300de041437c8a1102491f3600f800f0f991f2e136818511e2245c0ca801f001e1dc43ba8769166e2a5c3e587cd81ea14a407d47cb803e003c3e580f706e2410c1e147cb93e2034c18986e309c2133c55a8aef00de041409287cb0f9a1ea43d2884b114a1be434a86bb097e2c6c1f785d11655245e4a28769129123c60ca826d003e003c478852f12b2245c4cb80f4922f270448f891713fa299619f90b693fb0cd4869495992b201b40ca852f012e02544fe8573016a05f40c388ce93fb01b404a80b51195265e7db80f692b309b418988f1032a007c00789970a5e256406980f501ee04941b98315099e0f041ce90e492b30654478826d0626265c4e08959024a025c04a8017001e39bc2b9808f02fa13548724959832a14bc04b809512b227962b9817c92b327944ac80dd0a4e259a4f2c0d9030e264a4cbc26d06261b8c3e687a5114a265c35e86f8932f23c40c2819504da265c56c8771159a14bc04a801f002e003c07b8967138228d406c8e6f212202224e0c2ad06e60c5436c82d6932f149c0ca49238ee2243248dcab90ee22ab2478c185032a09b404b80950ae614bc0be88f10eea25240c689bc91e3025c04a817d12c224940c3899a830b06544788184922b430452b491193361e2c4d848f1900243c429788f1124a24540c4891091e323c44cd8193129923c60c6818712c1200638886ed0ae641ea34dc8bb11350616376819504da1b8c7c1839f21de15cc878907b0eca1abc32288f121b619640c286b90d36245c48a891b1272248c18881d3071a0a9c37c889b0f52200443982df0b7e040408383ed099a24ba34dc6e30d36262c4c789af132e29bc0e9838d054e1ea48658873020243942df83ed09991a6e3718103138227244fe8a6514de074c1c987a9219621cc34d85ba9383040c18986e3054e0e3c86589c113ca076487450cb86261b8c53787a910020b7c0ea81d3142929be18988798dc6439a0c2c6e313e225140c290cb14de26e45958311054e0e3c16f8801100e1ea43d1889b10f24352478c26d012a436487e88f1166e242413689e9032a025400b800f21e602d40e9827b011e431c27086bd21e943f63be8901044a43ca7c1c26d1f0643ee87d87810efa2a3a87dcb370f162a5a7c1c1951f06251487d8a9691e301b447850fb831a43c44dc50cb812a07440ea81d31656288485dc659075209ba7c1c26d012a1e0435c89cd1f0642ec1388273219628027c1c09500da3e0a85dc3110dc61be445187a30fc6431c10081d52176174454550c786221b8c86350f992121e0447250f7911a1f8a4f4c9f10efa27a287acad50efa2b32879c09521e6424487150f3812a0a341e282e504cd43c604b80950ab205f2877c09721db0abc38e833ca1d7293c3be8a46a1d30b7c40087a921cf226c37c50e5820a040c4d250e394321df45104185820a040c57781851371438654d878d1615227e450889ea1bf0d5485b50dd8756130c2af4b07a1ba2c2c3b48b06a1bb1dfc3b98b48a1b7025414790caa1b329bc3be8a66a1af25bc3b98986a1ab1be434985baa0870a6448449a995fe1dc4585419584da1bcc2218433003e003c0ca853709f2410c0ae80fb13520f0c18a83c1073e4354585877115fe0a6447a50d58f121dcc59d90bd853224324d4d0cf21aa433c4988a83161606140c689a8a08709b4379819509f210cc22185350a6e025c0af9043067e0dd486790bd21ab1e344928a9b030a063c4cd4a119422229216dc2ad05b5434e48b891f124643461a490b6832b09b424f84ab09520652867c7730eea2a0a85ed0bd13b9432e32e826a866b025c1578334a1931c443a250c783fe1be47edc7e3111a228a514c2ad062a0b5a0caca29012e10cc221815f0a7600840078195055a0b6c16b81c9062a431c3c487730f1a2a6c54787111d4318d43a24195812e10cc221815f0a764204010800f038a06544ee8a3b126225bc0da90cd1d410656010800f038a025c840815f0f121dcc3c690c921963f6c492819512c1432e3888a53219a42da7edc3c3012e42040af8745219606d42b88fdb219b0d741a4895ca197291c52986890dda0e7c3b050c9812e057c8648916945342e4299873b1452245c4ee90c9832a2542861c7f90f42227437c4a2994520dcc1b790c3218f24c4541819312dd430e1568021001e1e243b9878d1536295c54786ed0d6a430c862c2d90b360722861c6ed05c61d8432e90c1844a2802514c33f217a1e3485b8a2d06d628a285ed0b7147528a63c48773216e28a45238a530dda0e7c3b0865d044a27e285cc33f088610cc29d90a5217a0dc485c50bd93ba1dfc4f850b9a16e28ec3bf8a4ea16f0c4437182a50d7e06d4859c6f9057a42c6743889ca14b42945838781150542963bf878d152d427e1d5817a830312ac07e417d82fa0bcc0c04b418dda) (ReplayFast.packedGroup 6 0x13ac26880f50aba17cc2f087e30f9a2a0c3d1c77915fd0cd60c284430876008c00b83350f46139c27584d107fa15742f985e10fc61f3452f8a3b12de24c456e834b01b23eaa3f1c43b002e008c1fe8a7314a6261c5798ab912922cbc1a580d907de3eaa3e6c77712762b9c523897b14ce03642a1834b1f591e8e18e84430876025c5818a6b149625fc5a2834b0eee2ccc14a83bf073a26d42b18547026e3f2a19ac185003e003c07a84eb16062d141e18777052a2cca0cac1850dae0cd418e80972102065438887a314be2c2c3b88aff052a0efc1cd8dbc8f470c743c4877316760a543d183be832b1b5c19a87450fc6435c0ca8a3b0ee6294a0cac0972102008400787cd0f121dcc59d8a730c6a0d2c0e68195163d1f3604b90810042003c52f8b0b06961dc43e647e3830a0c74222843b08661bb41cf8761077e0a1c34486650bae18f219ac33514761e345164335928a1c443a2809721020084007833514be2a0c1a0878b0f9b2bfc31a81cd032a2bda19ac0972102008400787890f1a2a3c8668635150e09b60e6819583763c320c2c09704da1b8c0c281950f9a0cd43c687e3139a0c44439908114ae237451686bf0df222743d087f9122225841a590b692231afc3c680972102295c15389cd0622057c069891091bb110c21982ad0db20c644cb82d690e71f3413681950fc6251438886ed066a1e344e68185088610cc010800f14ca28b415686d906320ddc29b849f0956431435a47e384da0cd43e68195030a110c21988dd0fc61dcc4fa887314ca294a4acc6e30d7a412437c869b8d36212a46ec31f073e23741ba83c091bb110c21988dc90e7025c8408773063e0f041cf87a3873623e219ac19504da1e8c19a8195030a1f343d1844308661f8e4e08fb701d614da19ac9dd1476299419a90d114bd1e8e136819513ba0c443e681850dc6251454186ed0e221e2c57f895904fe21cc37c88a30f461f8c0fc898f21be28ea4c7c1b1088610cc18c898f132f03ac078853690e70c4437186930d6e1aec35e86bf15ee2b0451d84d309d20ab418c80f1131e06c424f81f90d6a1f7c2bc87a915f62b7443985bc932707e416f905b0fbd263e36c82d892b302540e881d503a62bec85d8a0c928b433c87048ed94a6037c56c48dda16a2d0246ac96f0efe260a3e6c26d032a4294583839f030a0c7c85c83c0832b06141368017001e1394277819511da14bc46a87cd21f6256446e806d011a425c1488271128a431c0e98a010f0228824a2c6b90d7a2b5246ed09521f1235604b815f012a251405a88dd012a02d404b815f067e42dc46a495993e21e044e6494d83a6431a4a2c017001e01b4046909704e2251435f894d13d243ec14690c703a6438a4a6c945067e0a641bd894d0eea1e045a483a521dd253685b89cc928b293c8758781053228b2476c097012a15cc0be84d909de139406980eb025a23b435e86bf146923b647686e3128a27544a689d8928b23b421d801700460ff43718095128a264c51a8a311472041c24086f9113622743d487a11096211482484bf0936153420483ef07b2294c5218a3f0af240f44fc81d3218e09c405988dc928b0a9437186f9113a1e843fc8911836a0b023ffc6e321851e9e3d387fe91db0c4418389c48f970a9415f419584da0614272819512ce1af426c896b09021f2c4a883110dc62512207c7a1132d06563e5818509b21394136819511da25640968911081d262e37687110ebd244604a80b509770624472440f830a09b427284ef09b22564096800f0866008c1f2840f212a24444678559131612ec53f877515e5262e56c877514f524464c589cd0ab21dd44fa44bb8a8210ec00b802307fa233c2ac84bb15721dd453b44bb8622120435e86e30df2226c44e87a90f42212c42284bb0936102474b440f8dc6025c04a817d131626844cf89a51336244418886bd0eea1be44de889b0dda1c443d487630ebe21cc1d486450cb2263c4d781d3081d25663718097012a15cc0be8977131626844d283110d7a2532476c1950f96061426c84e504da1b8c04b809511da27042b9817d12b20c444bb89a10d7a1be444e88b3134a12044cbc845093125de7778097012a05b40b38f6492b3136427289d513b2271435e8481054a0c1c24c88490f4a1ff41ae82be91db061418f819509ca003c219802309de0f9426c843b002e0ff42218097003e04b407e8373066a0f041cf839d0ace23b44e889d9139227d44c581370a9a3f347e884091d2923b600f800f030a139407e82ad063e1b641b982d503620f041cd83c304e204b43e584d904da025405a88ed06221b8c35e86f9113a228c3d087a3108a1f8c24c81f90902074c505494d8902251637c891789322274478c8b310891f2e0c288f10f962542478c18509b213bc272826d0dc60c440ca87cb12ce25944b586bd0df2226c3d4884b09021b8c47883ef12ee1bbc48b894d020e41242a0854d130e1c443af907b0cb225843c5897a922f025c04a817d021a15640bd8987073a1dd44b048f1812e025425f84bb020e15040be894c8f97053c04b80950ae605f4272800f0866008c27783e509b210ec00b83fd1e063b3477f8f011dfa05b4203899e832b061427290a8830b09b400b800f032a061447889170f9625143ba8769152e27c44ac8983137213840478ab500de265c73749b9a152))) (q (q (ReplayFast.packedGroup 6 0x1f965a28161088610ec26c8aeb0ace153479f4289812e025414485e111f90a260118433001e0fac29784450876025400f866104da245407b89c10fca28944a48a5315b22c7c597864901ba0a2446e47e58a5e007c007891501ee270421d8017124a237420283ff0bf2135c494882d147e2c3c562893501ba1f92494c01f001e03dc011843307d624bc4b58abd2156036c7d949258c96191c50a491589e213bc2fc48dd8a5e025c04a801f001e03dc4e088dd09da23f64f289b491bb007c00780f714622a7c49480dd1de520b621d8023002e12dc2018433001e0fac297801f080a17e427880f7138220b41f786471e9920b650a8a43159224e432580dd05130f647d9426d850e09aa0cac19501660614222843b0866008c00b800f04da266c8298a9b0ee22a4c2fb85e109c6135c2f68a7707fa0f94545866114f629fc54383ef0c8e0f64805426d832a02cc0c28445088610ec21980230042007c00b800f02c20a2454985f70bc2138c26b85ed14ee0ff41f28a8b14f629fc1368a8707de2a6c2b383d90a9a401a144c195016606143b88a9b0a4e15cc144447f8b2e1ad2144ca7b08fe29fc2408023003e110c24686bd0dc620b414485d70bc61b645438a77145a0f6418386f9108b211444e447f8d7a1c4437686e309aa13642ab8a77124a1d8c4c5882d06260bcc2e385d70df21334543889d08fe0f64422c7a1108a1252425c107090212fa3d4d0b10f95065605981850f1606543d485d710951ea63d485e3109715cc416c7110dda111421d89148f53111422180230042007c13685e10a5e43c44bf818913691e9637685570ec60bcc26643358f4a212424a42898e221bb43b1898b05d6170435a426d8e221bb42bf85f90d9a138c26b848d0d6a0bac75141958ef21e2c0598185088a10ec2198023002e003c5a285f70bc213c427184d70bda0f9c55c83ff0cc22cbc4a48ad915e62c7c37385770d8e12041f7810507b212fc805884b0cde1ea4434858c816706540598335002e10ec0c28195016623f437586cd0bee17841ff8023088a00842f6857f0866003c1f3809504da19941d481dd04ce084c10f82890c7a24043d18a770f1e2a923d1ce97105a3cf47a9840904663fa2059c195030a02cc2f68945166623743d14945830a02cc2f6819511ba1e8c4c748dd888a10ec04a86ed073e42244a281dd050e099a059c195030a02cc4808095052602e2059c195016610cc222863d001e0dcc01081cd06d60cfc4cb88dd1606292c58b81bb0c4e15c47f548dd8f12297c51d8af7054e1afc46e4997830a02cc0ca837306ea17dc4cb899e93434284340867d0cee40924cfc00f004207340c2831d088610cc04a8017078a02e41788223011613ac29b499788761784375844507720a1c149866521122b924c7cb450eee2c0a4b7c2a50fc71afc3f1493b898e157a488c49f0d6906560598741032923760dd87e38dc60c1c85941958046111401081850bd217742bf85f30fc60ba418e83171222065413647e3830a17cc3f182f50dda244414a83c48fc706142f980b311ba1f8c488493184460bc41e247e386ea0a542f480230bba1114010857f078a0bac498844308661f8a498c73b0d69237646e8023088a00840c285e90bba15fc136868b20c20652136c7110ec209b485f4195812a06140ca85e90be61a2c3438021001e425c47a81cd11ca1e3481890a091bb008c2228021030a17a42ee857f0be602cc2218433055a0dcc1bb89110e221ad43f1c49f0a6d09b638884430876262c86e8760832b0ea432e81dd04dd02ce0c281950be606540c280b3055a0c5c36c82d711ba12ac4984195830a02cc15683170db20b540e08445086618f43a2871104d902ce04b9081030a11142198023001e065405986cd0bee17cc2f683e5127609b43f18a4714ce2b345568b1307b20d240dd8fd692771b3438887cd0e8924563b1898b10e70ea433247e3801e10cc01183e5012e420422280210c7a07343a2893b0e221ddc58f8ab914e6294c56c83490c4e0f647fe40b3830a02cc47e831d122a21cc58187770fc62d12439c91501660084007896f039a21ca48ac0b30042003c439898f039923f647e8aff16661e3454748fd9d6a23f43c48a8290e702cc04b9081030a24544c7896f16061ddc4398b4492df0614222843b0f4623f43c486ed0e2225bc541498f830a111421d8aff16661e343d18a8f0dda1c444b7c31d073e1d841df8287128b175c3324915927624543c4878d128a2a3c18e83bf073e1e8a48ac433088a18f45358a4b162e24545994945927623f43c48a67151e0a1c1128a18927710cc222863d14be28ec57f8af7122b06ec1a486271fb923f63c5878d15fd02ce04b9081030a24ec4a280b305163a2448a878d11f9258636a8ea08167065422184330a6e24ec0c28945032a258404a80b3120a23d43c688e492c3025c00f800f02be04b407d4945863a0e7c14a83be927706144888295078524c62fa84fe9223251483b41958a6606523d1c9a90f121dcc59d4335866a2a0c3d18b0a866b2c8c8438b3a84db025410c8213016e23d448687771201065636b80972102061422284330042003c0ca83350e221d143e68a6b149625fc1a588730c6a09b458b487396663ad418e87e3873e0efc14989048f9b17cc2f6863c866b0614221843b003e003c19a907709ce) (ReplayFast.packedGroup 6 0xf961e783e48ecb1bb43b240d18566034216bc2ad05ad29de377903a8b9f1bbc2e74a738d9240da200c3d108010ff61e883fc8aff0f542bf43e3879e0f8a1f5c3cf07d50f9e1e783e6835f0ac40d740ad812a02b2054c0950151133637884cc815711bc05548fd879e23f2537c6e31b21217e442885e94d720743d64a678426072252fc467088d28162898a0494af0f4420988fc9273112449c493b88ca24ea529c42b086e14da527c2592109292e12c82fc910f218c4434a478b32169c35a4a43879e129c1f54a3f8e96195251dc46f147309843324a35807e0722516c05b145928c62da85fc945b017417e4a258c0e1952510c30f1325287684581f88f6b205c3da4a19881611e2049c21f012302440068092942b1b543a24a11879e1124253804307c9283616f869d20be200a0e7c21705f9071e0e78013038d02ae04a806304c602aa505c17105f9281628886b4930f261c22c845b20452806211808a93fb088417e49f991361bd2405c2df1032202a3e8c8ab0fa127d601280fa93e3227c37a49e989fe180c83885f893cb180c30085790b9d27762fd84db0bf92766366874493ab00ec10c81ce93a30f3c2248421007a2b824e6c3d3088d27261e7804307cd249604b8924938b0abc82049bd950a2a743b98a948e371c6c3b14339855e0ce24dcc5ab039521de4508876936b121c35a489191221a724d8c0c901f926be00d81c89353054478049a58eb21ad23e2c7ad00f322ac3e2407780f2000403b484f9142213a0eec1dd04d10cde1578336934306643e7c7cf11521f524cfc8410fbb205c3ee499b8c3e187435a492f812a24ba4cbc3b10339263e16382fc930f25ec80b845f202525ee22a8453203925de28790c90ac525ce08b80f692d71d742b149658e2e0cda4aec44712930f5435a4815915620524a2c31d077d250616380fa884b10944674939894e14da3edc8850fb524d62878562925f02b40578059017924a604b80c921052496064851b0289159e37886ed0acd248e37886ed0ab9247e34586648fa722143e9491b84ce19aa48ac2b3056200aa484c5c7082a0ffa3fac8630fe923f6020844909660f922b2c1d5206515862b284370ac123e621c84410abd235637683a514391d8e3768762883f1c5c3a243e9807a107c1f448c7855a03ac18c82d6910301cc3dbc7b711521eaa41ac443086612ac29e480d906a10a2400c81d10711ebe44c87ae8f4723544bf43bd91562202007c80d001e425c00f8908801f1e8c04b8095017223d4007891511f2231c0c7880111fa0e741de817b06d20bdc47082670fc923e647c800f0f461c8c22184331236134c29a491b888610ec84c839f0ab923e604b809502fa23e440049158f461c8c857400f8f46025405c88f511ca1e1c00747a38f4615cc47c47a38f462002486c39f06420f12197c2a7026e0cba3fcc2a7065d1e8e04a87a30ff202e447248fd812e025417382e302f51fe604b80950ff11e8e04a880d0ede1e8c87880b912191e8e3d18800917322ec45c47a3901a1e040b0809501723e1c3d14801812a200247cc097012a23e47e181651ef523e604b809502ce05b47b748ed8a0e05bc09e48dd85e60f12467c0c30279203604a80b9001f2034467800f012e02544f2482d8f722076455881c901b025c7e2809502ca3df2400c0b9119d003e04a8097212e003c47287f9873a0f14173817a801f425c04a809702fa110c21d800f0aba044c0bd83a3074e23843f2c22511b1064641488990f75042e42d88a9106d003e04b80230042003c00b843b012a06440be855b075605ec08588f5032e231a0c8c8cf032223d23d1c8cf031a231a37dc12d011512ee06e87ca857f22ec40640b38dc61bea00fc185003e02cc04a8289097615cc04b809502fa14bc15f44bb888a10ec25d47a1820e256215fc2bf119512ee18e8295078a0f0c1cf839b0e861a3c2ee866a857f12ec4674289852e02e2136c481081d06564aa822512b9007e0ca81850166007c5478097012a15cc297817d12f606244d8401f8a4e007c1e182931201007e566852f12f6025c04a801f001e0dcc07e8a4701be15cc0be8977136106560598527032a02cc40080b3032a14bc0c28445087610cc011801f002e003c14485ed0bae17bc33083e507fe0afc07e87a10f46025c8408095030a09b4059852f0ae605f447c877111ba26d23d1c0950e861e8c05c892312091e860c281950f421f943a187a28fcb1e8418e83c505e604cc10c874313411e8e109821f0fca1e8c55847e58f46246a3d0c31d07860f0410f82d585e604ca15fc6d5063a0ab41b981c105a90a260c28195063a02cc29784330046007c00783eb05121dc44c38ad9163e0afc277891b07b21e8407e82ad0db20dcc16a821307851e864e088ed1dd10afe56c86bd130e1b8c04b801f001e03dc4a489c10626036c52986f9054a22743d087f9057e0cfc1a5908114e50a262978445088610ec04a801f001e0a240b087e50cc2245413680f7138223742fb84d70ace247c47e8ac515b22a7c4168abc923f10ec22286610a5e25cc4b28987105a25aa47ec97701b6037c48f48dd803e003c07b8097012a2d14568897f128215cc49280db1f3e3db40b78fbc8fcb008c219800f07d614bc04b8095003e17842f18ad1162e25fc55883d90fca03dc4a0857301b63ec47cc816f1ed5)) (q (ReplayFast.packedGroup 6 0x2102562c0c31589435e0b2809aa1ab1ed442050d3905220ea868c46d0abd433e00c808ea19b146c0c150cb8c2e199a406c7c1101920b6018845d081225ec41683de924b05d44925069881200c48344a01825a2802862c38d0fe12cae22d8b2aa187292c860c177015141a68348589156142fe40e83dea17b15e435a50bb80a6117404d50b989960ff24b9c03107ba01cc2478972a16b108c0484fb3883a3eca859c41d11f9415e2579056a15f091c04f50ab82923a8c0a250a580be0f4420c888ca093017c824506b88c641aa851d0512131427618386f6a1330944547509785ee09a284ac1a50015422e20b88a0a113019457fc3d115fd421e061813ca1071c741d28760a0f70e8c0a44bc3976e2ef41f78bc2a0f3194c83bc8870f7d10960238424a0e300b40238e950f5a1eac3e890510849417e22e816512f5416e253905788260f92562c3cd00a605940058ac48afb07942be81aea093106c45049fd8ae614d2106c20d13f9410e098812b05f94106287844d0ae614dc29d84a9093e257639b8b4912b9292e0548a4b20e540fe18c82d6a0770f645445037804a0712819c4a516912a5e02c80b1152d40c6057902582ee05e417e4a4b874e292a811c03b00b202c482c501d82b203240a45017888e052438f833689430f941f385990941404e17e86ff0c05402e0df802a827b059c283813ca00f00fc4844941825e25027f4c265125d3f46030806305f9282e0b98a0a9d6b032475a8a189f9b14242858499109321244184eb5829205cc75a4fcb90da211a7e2c1d5143a15927e1c481097a1264478884c9f7b1a3405c4fb78da61bfc7614fb3895e0f923e7c7cf03353ec600d81ca9f5b27b43ef81fe9f3f199c2e8866a94bf0f4452f4f9983361f6c3de4f978072428a484c1591211022e01d808b011e084405c4f8780d20bf27c1c4611f0510960b2842501353e0e0b6809a9efb03247bdc0391edf12ac09680f69edb130c2464f6b843e07227b3c251013d3d96226873d096a14f275ac8670a793a8e1d1886696372c6c35a4ea1808e01ca74ac11d00e5228623388a09d13171c2fe4a5f8c2e297a6dec4b7091e13ea566c03b15993646230816f013d06f60de802a97e30e6c1df4b498c362d1630c86b481cb03d407b86df1d8502fe01280bf038a0ad40724b4187ea09042da8664967703746254b37940a1ad430d8446962f025423786870c2e2c5a599c58107bd2cbe403885c9657184c4034b2383de01d22d7c44b0b5d2c7e2628b1b819612324e4c025039116be2d789c8946b28d416b40ff896e0fca07cc0ff002203e2587c44d0b5a16745874b178b4a25dc226863916271cf44e6c737140a273435a4b0f940a14ec29b87371221290e0218a429617010c2d783ea960f0e9438e876688ff168423f4b0387521d8257fc41711192bee30b8687089a18f2417c58f10da20ba57bc42b087218f2579ce9f10052bbe12e82fc9487112c2d78a4295d7185c344863c955b118c5564ae78fa610a2572c66d0c792b4656884ad8c361864250c4a1095a1ad2570c44d15a92b760db83de95b316940e44ad58d1a169431e4ad188961a342d1863c959b08640444ac9a0a2026a562c7b901352b062dd8587153d2af62e383fa9573131c1fd4ab58c1a201a558ca6b07bd2ab6023906a92ef06b44bb4aa5884613fa54fc86b10e916c60d5802a8b3f167c2d886b4953710741f14a97807608440444a19819205124c3c449008212cc1f5497b808e026a4bbc59b0b8215fa4b5c047013925962348065015d231682888c49213032407b48c58486027a45dc219011d22ce38e83a5066d22c61238a8e915b05bc4768003013522ae30382470ca922a620b83fe9143171c1ff421b80ca205a104c20904360bf244cc46900ca02a244bc46b12ed22562288a18912711ac4b5484b8dd2212a2b2c6e70ac92246115909c911b119483c48858dce40ca2dec6e70b7916fe37385be8b771b9c2dd43dd87960f721f0c3cb07c10f6e1e583da87bf0f2c1ef44bd8dd212f2441c6e920911bde37186f68df31b8c37c44bf8dd212fa3abc6e50ead1d4e372875287ef0f341fb43f1879a0fc21fac3cd07e90aee15282ba857b0a9415e42c1854a0b021f9c3cd07e5219e15789649033261c228897a902f119c48447e790321f9a3e4c8a10f911e7e40b879e8f83205c3e048079156201a005c8ab00151436433850c90a7219c429484990ce2122436c88d10d921ae4598890901322cc4044863916622c242dc8b310d5203e459880e8fd722cc3f547ed91761fb242cc86311891c3e442870e82132264084479d91321e72414c8991051201645488048f3322a43cc48579152220a419c8a910b51c3e456870e8d3b225c34e4831912a1a72417c8930d39143642c850c9013215c2864429906610a2403c83108512016417842885bf202416f4803900e0b7a3e4c80505bd1e6e40182de82131f24084400b8f36002a3cfc79f00151e763ce800a8f331e640054a93812e02540be4a8f88ba415a1f4c3cf07d12a2e3769088950f1bb483d4a83812e420a0a3c097028d050e04b81428293025c0a4414b812e052a201c3d108050fee1e883fa814f02540534a7f812a40fa057c095015d1d7e376875e94f70c345f8433d855e0cf219dc2af06751d9e37687668ec31bb43b04145812e0512246c3d30919) (q (ReplayFast.packedGroup 6 0xa641e14bdf8902126248bc6d90dae1b5436686b7191e323463d8c45060e0f6463984dd190a120448b4bdd913a449a5edc39d23212cee39e84491e821d0436a86d70e7a1b648be83eb0d9a1f8c778842f0856045c35b812d017a02d41388f3517b62cec3ec87af1d023d4c8ae8571081a012c6468bdd00ed2cee1d98117034206642b7857102c240848688a190ac6137459d839f23212f766478c45060e06e40fc90fd05812f6e05a83b302a23a047a98f050ae2103450c892502c23d640cf845317b31f6c41e847696770ecc63181511e0926c67d783b30a1e14547dd8f9d0ade05440b38c67182225361ce817f05ce0f023f1c0f91de10fae8be86d90e7a1b5c36a87410d9a1adc29789b101f20fac778894d07861f8c5ec83b71fe11f8e8bc87e301b62cea5ecc155076645e24a6c06d129a3e048bc83b31e692536138828d0526071c79a8155129a0ae478b494d989630744a68c2c87d71b5c36c89b122fa1cf436a87410d9a0faa59dc0d91a311f8e5f78bde87d714bc07c852b0fc645ac1f183eb080a003477880b5017a3e045ee8bd917ce2cec63f4bd98ad22f6c5ec4bdda0063b047f5811d05722f725edc8410fba3cd474083b3023a06825ecc56908fa11dc3c58771089e2f645ed9053015e098412e8a8a97b72fa406e8c8297b3310c627828d20a602ba3f1c0f91fba3bc42b48fff17ba2f845f18be7054a2f647fe8eb107b215cc798900508a611dc41d87af00ee06e43f14bd997ba0c1c1d982b917be0f0c146829304e22f6c5ec81d3224e3f6c0fc4fff823a3a027eec0f91de23e060aa8f3497ef011c22b897b0f6e45725f7cbef01be2fda4d8c52b0e7a1b5c36a918d1e8213bc4d84d178aee28324d8c6cd0e821b5439e86d922fa14bc39186d71362045c2b4857309b2345c1d98f311d6240147ee840d08a607bc23b90d500ed345e68b8f529a8b01946a24d17822e345c7589005081a114c23b883b0f5e45740228047009a3e047ff8d4588d20ff268bc1170d6e464c336919708fa20fc42088590fba1e540cf81a102aa345c1e18d451a8615340838fc29a2f0a641ae8d16a32f10342038ebd1d8a114c23d883f10b21e543a58ec7157b119c55e51938d421adc8c9840d080e3af476286030bf2171c3af8ec70cea1d2c6b2919585260f0a8c9d19307860a4c301519398c635146a58d171a8605542408307122f245c8934fdd87663ac4301840d006219b423e81c7107220ec7ee881d0f5e0f7c632c1b700ed318e6318c6507b231a28c8c31f0781463627783e2988f13641fe4c21852202ba4d8c07f18423cd40a881551de226c47824c21810a020c79a83b3188e30841e182990c05311e8c88c47036a46328c8c1b72319463e37c885b113946360e38f16a317104c1f15189881a11da7d8c00d1f61461e22a867908f10b5618f82d50781347615c83d91a3946160b2813aa3071b6436a81c6a30300fc07d917f804a072a8bec73d1ec145ee22e913aa2f32f7c62180dd18c945de22b8476a2eb05bc4bd517388920f8a8b8c15d01f145be2ac83ab0ec945b617881e1078a0a64046459f8b3e45ae02183ea9a1f0d6c1ae834f1a1d45a60238ac900e9459e11a8f04a2cb0194454516384623c5a8b0cab100e5457e0188ab122b922f607888bc99db074c0ec8ceca2bb10340188072a2b7115c04e488188ae011c440809ca09f20dc23c48ada09e414423088aca2431f4c41e48bd8dbe0b62397c70322421cbc43188bca2b3115c04f40a180a61174050515788ae11e28aac80108f1454e01a83dca2a311e401a8424a13b1afc84e514f8f4e22da8a6c2bf115d452e2288478a293115c7bc51478dde1bb4330504d808e01d26c8c03f01e923b66c8904d11d90fe626683f909fd451630384551009450e0b084b70aa945060b0855e8a7f014c1fa45398a7210bc29f513f874e09a2838c14f20e144f63a58552a277014c1f947c3809a0fca212c80107b9038e08e814f0186038c3e19051209e109289cc46f20e544de20c808f09be0ff289ac1d503f9190e2f281c88c7718ec2188642a26701bc86351318e2244be2ab8a868e2b00ac48a81e305f91c4e3898715088d44b61ca8752a257101c23b5129879e112422351278d7e1be219cc399067144961b883c0a24701942349072a2431c0c3a9511f87521974545511d8cb21d9288dc377118d446633f8894a22f115c23c90d9013944563888762901b05bc283880d0135444e287846b088d440e8698894a1cf3cc487391031ced44462468b44911312345a448778d06222443b884f0b761a6425e510f887223e647c855d07561d82886c11b1f85442e30b863ea213002c0d281a9034e43d2881d10308a23cba881c4052205441e3d78972a207440c7975105953e1592881c04d1bda37a401883cb220a43bc03980750236441c40e83df07ba1b1c8818837104a0fd41f9857709023f0c24c884311d2223c2b285051655441e41c9102a20b1ebc41d910388ee44062b88f38a1ff13bc29b50fda1ee1fea83dd07b143143d60fc90f50b1d434628790d0a1f7110431e50f983f240e487ac85b0fc143ce2208536a1e3139c29b50ef805a3a52875c49f09522d22873c41d1e59439686a8476a1c714540a44ac995921eaa870c6eb0bf52d16321863d0e262d1286fc5ab130d43762d18986a1b72b2441b50d98f82) (ReplayFast.packedGroup 6 0x3db282bc04120ad28a61b88a28a31b0dcc8c648bd863222f288dc6d9223525de30e8976a40710e431f52018e8618ea8ffd1fd08f1400e2269002946b28d40e351fd90020f7a8fdc44d043e1a3401d8ad50b4a2bac0e481ab035a10e4211801b226f17f430191370b9d47e61cd91909efb05647be51f7821a060a8fac4071e6147ce3a191e89ed708640484a0180722802439c8730cc132a601d8f6a8f3f00fc65442a988ae0f2c15582a9008e103401884790f3e210274ac7990f563a52494c159125147c6026915ca3df11442058aa4a3db11343a191e902fe47ae28789fca3d314540ad853ca0b300ec82c51e78b9e17f27b3c45720a23d9a832d043011d3dbe0968f6e884300f42109064a3cb46d48909086913f227c40851e388ca111a8f0c40720dd477e23b91dd956a20e28edc0fd004a07328ecc0e90055475e2908446a3ab131c20b8abca377019484551b588a646ea4c7d1b5131d474e0238f82a3a305644b951cf888e25261e98948a10f053c84351cd8086416a8e5c0651041472622a867108f1471e40b91c5801a416a8e1c6650cc60eac30f9046a383168c5f451bf8896104c2d183e2a37b168c8b94b0b88962c2a82dc44920b509ee40d8823103e41443da883b013a01d413d8478a37715b423b513b881244ea8dcc461013519a602c80b11a39198e33484390cc546de0648142a36b0f4403485b0a3671d9446a839f06fd46c636487caa35f1b241a491a4a35b15143eb51ab8dbe03c481f500581d640128d4c1d90c9222128d3c3110ded46960dd82bc81670c4405949f189560b5a45ac9f11169468e27580f4a3430afc3fb519f84663d828cec06f03fd466e35c86f6a333074c0fc51978d8a1f2a8c9c6bf0579463618a917d8db23b0a8bccf6122eb08cc78d516b87521d9289cc3a10ccd43ee431889c9d63118c75850e58b02433e24783e0a0430c5c36e81c105b11f2602780510f91405e1ce83c0a01b0c6c16b4b4188ba2d02514c6df01e628a2802c09702bd400e3a1863e91eb23dc47a802a8df700e437d48658f8221927b7c039219e3dba7ffc03b058608540e24ffd840e172c8424ff18e821ad27f5c40511413f76161821703893eee23091749f5f10fc3354f9d82e6032480b4f87a1aa11f2688c04d08163442111c2f70445344668888949f030c641694c8d80ca20fc6468887084e194255cc46515713ac668d809c9b1f131c59d4d7380be02326a9d0a3106d35362348a4a9a5710fc0154d29809e05a404d4d21825a0242564cac900e534761309138935f00344d74d1b8f7e221c32a4d1980be0ffa3e2c7c501c1344e22b804708f2344686a8074999f0c5c1694ca985960712450c06511413256309810e8b5b16b42ce86b4991b11a441f8837110e20cc2a9854f02c212dc0578403048216d432b4c8388a611ea440c251110131ce22a8453201931a621790fa98c70a9c1c7880a989f0754625c5770b79247e2378261123d312622a867108f52f8e22e8be2988b115423c4c2d8c0e18444174c1d8c2e1134889871b088d2d060299051104a2d0404e4bff8392071c0d682cd0d692fbe018840d07b92fa620e84a722e52f9e2bb860b153e22125f1c82520a2014c89d809b096e45025ecc44d088218c429e4aa5809a0fd254dc7230c5927a62d2863a911b033c246482187a2104c446469580ca12761e8888c892f127434a84968faf041c44147b180ce3e1a1f5c3ab02950ade0418323026504f60ba814a821f1d2c32840498e7a1b5c36a804915363d02024c10f027a0fac8be873d0dae1d0436680491ea63a0479a80b1154a045c15b845308ae11447c690a51f110ade2b88f8107662f640d040498e7a3d4c4f4813d021e09c41f5917d0d9a00d41d98155023a15c40d087db0fae20f441087b100f211dc1ef83dd21de01dc22984910006012402581b701c20adc0fc87df0fce423445384bd224e363c6b984dd17fd2f7645386f893d31cf43a08f34821f1cf43a08f3522fa0ecc36686d50dae1cf436c917d07d604f420291731e821a9c20280d3021e0a5c14c81c717c615c45ee8d1d1fd5043e27f84f5021e27a430182e3010604ca5f1cd5307b235325eec1c71fd60ae469481b7199d2cee28784650ab9251614989449537112454d49f5808e115c4d8d0e500e5245e86c847a827b45f439e813d0ae23d4a3f1c04d081201ca19cc5711e6104f639e87411e6a1d0436a86d70e7a1b648be83eb067204f47789163007e27d40e647d983f20d6e7ed86f8827b04f40ac8ef0827b1f8c1ad81171e6a245c1d9814d1eb23c140d087d70faa1f643e888ad0f5e04f476e800301623d4c8ae8e80922f0f0c1d98d4d1aa60f646a3808501791f8e0af89871e810d6e08b8f35029a0ecc0d087db107a3d4c1ad8405081a101c7a58e8107a2017c446435b88ee115c2288edd21123d2a19cc3eb22fa1b6439e86d70daa1d043f18b3b0a6e143c28a89b1130e3d0479a86d90d42245c5ee835d06b6346c19c834f1a212f7636c86cd0d422f741ae8be306b634825f1c339069e344a5eec6d90f1a1dcc3c4835d17ba0f0c8c88299073e34aa5eecd23222a0eac0c58ca8922f1b64366891717ba312c3c6878918862f846244bdd8daa1b345f183550d9a1a8435b8bdd18da0ce41a48c5c97bb0c1c1608e8717b92f8e0dd8c950f1a1e246348c9317c3))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c0188e1102ba488417e927f103e20ec93e527f82ba0b2c1ee83df091e16048b880fd064645fa92cc161023a49fc78281751eb215b47f488410fba496293fd27d029e047441d88410f5e1f7403b827f033149f623e85711ec149ee01890732246006c7a588951a2220e40f79277903a0f7c2c081c8842b085470a822f1bcd085610a92771e45050617b82f103560502500c059140149e62838b2f249549de1179276917700ec21188baa4ef08547a9509785e6425a93ac0cd00551bde7ed86f6a4d70ab415881ca824f1a3c5dc40c78072049c06380f6a4b3067c1db8f60842b496410a85cca49f1a047b045cd91223c5a10ac21924b23c9c42b82151ebe461c41f88871072207433c85cd1e96114402c842324de3bc401a83df0b0249ac25cc5b51b7d085601d92591c22016410a826304ca0864832421588de49642e68f4b1c22016442b8a7f02c2086492684b9084e08547ac91b510721f44211926f249e3bc44678f048973086401d84511c2201641e582151eb246d441b80e11e0a05cc8324215843200ec708805902f24192084c215040a0bf2060c38d0ff101560608055023212e408452598b9a215c1178f2124b23c2c837881f1076114490f92738cf63caa938c99b0ccd49be2118f96a4bf378c5058ef901c240947925259843200ec2e6822f1e4211446f1805910ae108c047808d24de19c4794925f24b246d4792526f845e086402c84231f2e3b9401a85cd1e4211446f28de110ae0f2c90f8839107e20dc40e8887104a454c1ef8493092216042c1925924de3ca292cc837043200ec02c8423011a023c6f183cb08de493c92f8ef924b23c9225ac4b50d69055e0ab8148a4df49ac30385b50cbf0fd41f8865100aa451438485490cbd49b64298882a4d71a3c2fe52698ae215b47ae506588464192923c167132d1736234805910ae1734793904908363d7c1ff84550cf2461c2da8cb7907e221c6df45cd8b9a215c1178f0b20de412485292688b9b173465b924687b7123c1ed4cb78b9a3c9c8248f2910ae0f2c30384550ce23fa441b80e11df215b41e8923d007611a402c841b04320ff41ff808f0b6a172c09884d9191a282c65b854b2289491e8528f249fd3114c2b684748b9b08bc234805910ae106485283fd07fe3d6425b85b508a615b48da883f106e221c419924b1e0a17347af86791b7f184c92345cd88d2016420c83ff0b9a0ff426583d1247a00ec7f4808f042a41145058dbea2e30b2c8b8499782a2265a6dfc26512c9263e04a81591252032407e817102e6263a42bc85724d648c49368dbf08123972936c40d080e36ea918c469246149ae42b8e070de21bbc20280590802101c6ff48cf829e233a934c81f107649a47948f250ce2320a934c81f107619fc641926784723c5242bc8571c0610342038daf1bf60f4491e8e111bc608e46ed5265848a1952931ca0b12514986132817914fd497e236925f125e09941319042a4bf086402c8179014a4934821485790ae3a9292ed145106d073e10381cea4b73c4411c8f20a4b3183407052578a2a14f292ac6072491215e203885724a23d2a929c1550341493e02c803b249e023a928c22f1e41493e10c80591fd2098c926c5c921093fa6098904314163fa2925c1670a0e1542924c50715ce421a922c2351e613aae06481571b213aa628a81469d4f133c29e485790ae3a967a9822f1e45215e42b840d08d2101403283ff0b6a22849228ea71d5219c422a8aff1d4a15b46418c8d0e963aaa922c40d08d2101403283ff0b6a22841178ec715fe19e43098ec508aa320c41f8887248d44fe44c913f2245215e448840508d201941ff85cb0b6a22841e588571e523c9c785867108aa181c852803b04323c94047856d026211ec41f8837110e48ac32992451df1215e202846900ca0ffc2da88a1045e3d7c85284550cf2184c12288571eb1491e1228652a48b0904922414182fe050401548578ca6215c6415245941624ba921d2410a6e1d0450252418a7614e42548a049f3b14547ce501d8a2a407291fc3b3033948f604a805900762452805c1c32015272600889c8a477083c16381c6a473011459189aea36701648d950c180c2430291bc175246b29fc00c814a885f10bc220863ea467018c52552318dde1bc4032840297b3113431d8bd90c8105de03081770992031c0948114a45f1bbc2014b37889a2cda901c42b240548b622d87c2a3fb47f48da522b88a60386283880480070474877800301c148a634689e8a423083c908522788da016405890c2827f141c0b3813ea44b0ab41578380a4470acc1578148a44304440868d9094d7103401f81c7039a07bc0128d9101fa045c247807714d62fba90fc40708f1452e203914aa43b03240ab803f059603f2641c56d1905486e1ee8801900211f290cc42f088219027cec095125205647ce52178d1a480290ac01500520712909c46d015d484616181c6a41f1b74761520d893e14f2905c6f102260bf2870c6ef21c1482633a8d10a40f0c5480b485790ae20da51fc45f147d481616581c6a36702c4839480d88c22032562c45d1589128620e84a0a2bf262c8d94c9588be3252455c40d22bd19ce33988aaa277117489d519b8efa466a8c9c6bb0df1038e01680e2a24b0c548925127860e464a29fc45d0a7d3ece0208fb29edb0c1c89345178a2e) (ReplayFast.packedGroup 6 0x4c4410f868d054610e421180910262400c1e053199e26101c78853178e963c6a98ac44d0e864a748f6930d09ca024285ac13121694c4e22a84531eb54c4602c80b104ba029c1ce82a0a61f05747bd530d8e8611348f484e126114c2e907917d0c754c263a1929c9fe31cec7f852b18dd61bbc34f86ab25614c1e0dc896ea60b44047985303843e1a34058809104ba4c068c882a294d70b2c53552ff808e43ba97ed0cd02914bee24f848ca5f3118c564420f8a1e24ea101c20f04060bf297bc36902954bd61ef83dd0b02123c5ec52f388a244aa978c15b22be31e2977ca770bf52c6e2268f650a7a1cdc58d52ed968a032c88852eb889a407449483a325d53dc60b38f70a5d7480419b88670c3618e2974c4410a793e3e22a8f8e9463160451840ff81fe13da973c461159144466349110a5cb106c1fe4f6f88463dba400c80107bd42fe41c81b7217d4b8e3a1844d0c812bde3468af6a5c341444b552df8cea311289ec4630a0e05bc89e52dd8e862f6296dc16d21754b6614f91f905454b5e29f917b21762a3c0ec888525ab3ae48d652d3873e199a690c4231a4116c62d89262a5a3096412e9042a58f017c937425b84b64b1a945c2b3251528060588a00a59f0ee451652cd8dde1bac30052cb8846408a964c2ad05620712963c25f05f94b161ef83dd0b02123c8ed52c3951e192429f51db807e0b2c0ae91daa02740d48094ea3925240747519256a3a303248e852c1820a3f0a7eac2ad1fa9000e08e80028e1f25ec0c79176800701dc3878002a57f3a9408b88aaa57b056c4e48a82a5771bfc81252b989de14e2938c75d094649c2926c06324994ade1cf832107814a0e33d9282a56b0434099429b83de0a6a959c1d50fb30c443ec527da4fa221c41f91c89d13171c8458467157a3a2430084c50b521bfc4cd88730f614ac62d985fea55f017c20052ad8e963ac2955c6070cde18b2564c04715914aa63768662a4bb49748e4526da4da21ea744c4171d114a9e63e847318f54a9641d91c8953f1c2454f4425884a11e26b9c41b1ae54a8e30186010af216ca488c4a912214a8603283fca53f1b943738650a53b14540ad853a9d570b2c7554eb582b2145475a525782b2495a05fc011017d4a6e246899aa46f146c91b529982ba14e2492c15912491c3e0f7870e908f108c82a4123908e048c87b81f8a52f04b445d529587320dac43340ab815601ca4a0c03f1281038622c80e0a52715dc363858f213621ba948ca0b12c94a3e2b783b7033d4a3618986f8a5170ab407d46118c22141440252898a2a052a943ca0502954a1636a85b2a4fb115493e4b33825a3a92062c0c501862cca7eac31505f922464488fd4a50715c423e505580764152940c06508d20ffc89fd12303d244fa93fc45f01c149f63038652a4ef2ad4413525f8e4649662478538a49f266c4394c2d8a0e2ad2454c4691151183e3078c2ca4370f2c55a5181a3560b5c36c8538a2e31bac27e49a182ce268484351658c0e116c4035155845a3cc288cc39f0ec93f1620b8126905f01cc03a811703de4602251c4a3105d3a962559170931f00fc4c7406180c23a926f3d15520dd2cce2868830943b15940ea8123143927f626186b48e3f1c7c19d49738e9624be0b385070aa5215e03a858b081f12042b2840f10e921260a8832d027d20be06585168f33318c42a4751809a25ca393c029035a111c38986208e1f0ad40e3444f876e1d2c3ca423b8b8e100a10ac48110922f7a0e7c50f0e4627f2055c0d50f31018610a885700c248c46d98e151bce37fc018867f223201348348d11107220ec6ef81ef103a1ebc5f783df23e243bc2478581022e374c8c082cb047637ba030c82f166601841198f0a80c308545998e75006237946f0882f10ae0f2c0d88061089e11a4236846f1e423c94794804d0ada46d48fe86710c0e486c41f8837107620f42c385831a2203842478887104a1ebc77c8aa50f8647c487781d50156120408281231dca19540fc921d0fbe3c744f6888f071a1c9c282870e80c306c410a8b331cea00c46f28de1105e02f442b83cb00c23ca433884550c0e11e441c883f106e20ec40e8887104a1ebc5f783df091e16042c181cf008a018c032915d00ea43bc790811703de3b9455280ab23021954163824124be24ba0e7c45508f220fc4438de51bc241cc12086530caa16d405588a91e4102ae018845508f220e440e83df17de1b1c41d87af106e209468887c323e216e42408105024607e43ef89ed0ea2223a030c215017a02ac5998e751bc620bc42b860d22ca003400d806100ca3c842288fc5125e09940e7924f24e611e2927c03124ee20e28b2c0ab01523f148458f209f8b19140d8927308a200c41e58d11112a20e441b881d104a497c1ef8aa505fe3f12709ce9f1145383e2349164966708bc417487991d221e2417c5cd042a3a040188f2710ae0f2c0d88b331ebe115433c9187107220fc41b881d110e0f741ef86c71ebe3c9c7078e130c2609146df88050caa15dc2418709105d2cce79382151d0202f442b846f1666003401f80a91de2493c92c4b339e4e085474080bd10ae493c599527b8d8e488681c888511d221a2599c46f1e4e49ec1328b33045a3cd2599c0ab08de00c47089221113202a47a5801b00c2225468882fd107207bc161881d1666072a910d2591de2)) (q (ReplayFast.packedGroup 6 0x10241098eed023a380c703864501ce05340aa814f1e623c049088a4f257a05d40b88f5722be3d44099874b17f1039e073864507da05041cb8119217e3cf40098e7d08123d4c0268eed0f8a4912568c31923011f1610981c7056a004c73e802d023a380c7038a4f1e02030c3e290ee949f145410989c9038e26bc0ad93010292293c12c83670bb60a72073c1190282084c32283ed072e42fc79e80131cfa10247a986071dda00b4026811d038e0ad411a8f3124222b442b990ef0f5a1eac03c882501ce48b424784b709ee4ad48684ad19eae116c1e686451ea249243a592f11e0128360ba80ae91f310145084815887215cc26188f8872f084c74a40c1857e03021b2c2130b4a1a349149217038e180c39e900c82332b440a08013218639bc8118e810ce2181c01a80131b6236b410984070362116c1e68271239220e441f88371082205440e888710b21f741ee83df092612442c085830cbe16d42dc8e850ae24bbc0098db11b5a26bc0e38a4f056a308473b815507661cac0ce81a106ca1e541cb8119023e1c2c5064c21802636bc6d99211260239c49248e7f08da31148128c20a603484450592bca5df19c42fd85fd09da13cc26d8cef17fa36348a281fb02321f7c846888f2597141425e465f904a19c4303845b079a197a861cad1080e05040d88271009a00c481192cb0ce247246888839106e20ec40e88250f5e2fbc1ef91ef245a43bc8f886c70b72048c5ef502384260fb43228e958b4a1a34914844d242e071c8c189c115aa0b5c14e86191d29311623690c295a305045688013217e39e2568c14108162b4485f8f41188a3ba2568c40b009a084c2d2868d038e43841568ad11dd2408c87752d19076225285fc5ab17d105060a090bf1e26116c00984071ce63b8c02690ef0f5e20ec7f48f1aa17f05041eb90bf1c0e2a5a85fc141217e004c1198e8125970134203845b1de243bc3d7883b1fd23d8285fc68d080e00dc00990bf1d0a4b7c41c881d07be160490092a5846239da85fc407006e4a9477a92df217e4822952c04d0d1a00dc08e88ab0b0206dc9049201244d47b60268407107220dc41d881d104a1ebc1ef91ef00ea16042da81ef0bf546ce2269308828305048d991ed1e252a6e2c08a9aa3db004c739840b009a3b8c08e802d00e61ebc95292ca95a32b4483351b3828246cc8f682330816013496590ef23823bc2965c40b0f5e20ec96f84a720ce3d82913c2311e7147b68d9814108b63bb408e8bed883a3bb47018e070c8a11242538be920ce0f942d385991ea600445028f57047a3cc485a8f510e9615bc8de8f0102b647a40a48a8312723fc44c5833106de05c4246903509b22fb28dec167210e141c98045178022145a8d9c1412382004c1198e80a18347ac8f48e7f249239c285ad1eb0a2e3fc2833c41d23793fce2d19216828305047f9804d1e7a102c774811d00e6408e3d7883b25be3d127f9c0131cf13fa62b8867508f531160268f3d0ce243bc86a8c4497e73d143a58f3e97db2fb40da8bf29d2b1bfc9774a97952e108404a930302ba3d4c3a192251a9b1d0c0ae844d0d1a485c801842f2406165c2d0843f0a7a129459b4a979e7a108454b8f5326061d0c04a8eed1c061a3490b90032406165c2d0843f166e06940268409006e0f346a68f0101863a526a6c743089a127c8f44aef902a0d9254bc0131cf928065e8916f16e910861198f12801300241144209847a3cb2058c31103f100f65a492e280274b2c0588059084200f40098df6807b082404a805914020f3c01e89149403004c6f947158ae211ea334d2491df9152635787448413082405880590842004c23ac2331e1d082605880590842004c7a0821f0d1a4c4405884230122410c12c829e82833ba40198f0e8127025412e871480272804965866908ea024c0098f18812710148118ddb1bbe02c498c912325a2024a009c47500264b2c78940138282004c0588059043e3fca009c4750162004c01d8ddf1bb63b8c2a4824104ba2a5c78a846d2182489c10490b4952f19c43038fe9107e221c51f8f1a8a93376c6ef867108aa181c1e58059016241cc89180a708da3c4478a92491fd23bdc41f883702e605c444388250412108c048904303da16d432883f10a9245120a0d1ed08ea3d4c78b8e111de2385454b92d100762a5c811845523da385470883cb00b202c404a9073014e10d42368f5909de13a4098861314a649240a08a0b1e0911d623a866923da08cc7af4a4b8cf63d8a23ac21f23da292c0588475080a02440958131080e0f5c0d891ed256208cc8f68059016238446a68f4a88eb47b4058847508da46cc12c825d03620f5c21192b10122410c1198e1088eb47b423a8a4b84663d4a23ac1b123da0f5c058842325620244833812b026247b402c80b10466384452584691de219a498991ed079638447ac8f4b0ada184c9248f0508ea09645774475a3da0f2c02c80b1014e282c0f685b5264611d441c883f106e201c44388250ca215241f853238cea19c47b053219bae375417e531f80764b2298dc2311e5d4c0e1188f30a6031f4442e8552a3db4c0c844805901624c6c05490c12366097412c86690d1a087c21192cd0122279498084eb23d94c561188deaa607087c98d91b304ba016405880a908460244981810d262a05fa98ec4270aa54c6e058821f0d1a) (q (ReplayFast.packedGroup 6 0x104c1ff85b5108a3a442b68c83191a1d2c74948458ce211540098e7f08d2104c95084c500ca0ffc9188095094e28448b98e730af2129c2248daf079e181c2d385d11d0a281435a874b047a44a43898719167a430473b407980ca000c41080788e4f0a444b2407980f20964001806508d219c422a841307fe16d4777856d190632343a58ef480f3019400188210006096408e80788843112429e83f9953645ca03cc469082a4a8403283ff2462004c04a84cb0ce20f5c03c8be9094e15a426c84d70ba2175c5fd8c49180224f45f588370d7a451418886f90906211203cc5c300f10ca6753853a84b3004c73e8eed023a0962161c6dd0d69096600180931e8e01944108f5108be42fc5f68f12821f15bc7ab4079898a0f3c2248be9094e169c2e983f902660b8450286b50e2614d2001c2c30126000c0098e7b00f2004c032867108aa181c23c883f110e22a484485b51cfe043c7424079802619c422a8405211239fc2b68c830026422473f806508d20ffc2da8c8d0e963a12001c2c301260ca479d867108aa181c1e5840d006208cc23c8dff1dd637ec7888839107e20ec08e8213103a221c3d7807307be01142c088070a02000c0a68155029e3cbc77f93010e4e3d3c12c90851e9216d464a40038ce2115423c883b0f5e20e403c800286530ca433884550c0e108423c883f110e115403288a9211216d45f98650884301942348455080a0ffc2da90891e7e15b46418bf319190ca6032867108aa181c2068479107e221c19488a9211216d4210472782ea27240a244219dde043c77a432980621034338845508f220e440e83df17de123c41f8887046601943038329115242242da8f15262e1942194c83b0f5e160441f8887107201e4303800302aa053c19480650c8a22a420b90890e4e16d4784810f1e050ca603288a9211216d4799810f1e710b0e21092450c0e024c79e8f47079601942348e031c0e084c32288a9082e42242e592a11ea212dc2658f5708be15bc93c8f010e4e05dc26884d305860eec1944727a462019423483ff0b96084c0ad851524464c042d485c321120f6c8af8ff10d6a47a419984310e410f6e262839682ef282c17e825d015d039e2c083da8127025432283ed01ce024c0bb8727002602546d98daf1ce635349524727889a1a3401f821315aa16948709229259210e421f84410c3207244e49183166e06ac252848d0b9e27720bbc17700263a020bbc1770026071e1198e7282ef05dc009813f846a39da091c0951249024e091813f01ce024c39380951bee37cc6a68f2d0816071c78787c584623cb20e3c68d2452084c2d28723038e4bac7a282b51dfa0ecc96f832d02a22bbc41c47279e8208d4796823302ee3c3a0a0c03f04260b2c0a0465f896e1232208c4370a7905de0ae82cb007e12ac109814181fa00943cf413f81263cf4091d0b301cd024e04986130812039c22d83cd027e048c018815d089a1d0c97a881b103e201441d850108224622091c14104e21024091881f10764b7c8e48f60824700c420480d317de0f7c0918f17036e48247b041238d8e184c018840908b60f3411986712392160c6ee8dd91a2220e441f88371076201c44387af0906197c8f884990b72048a0a0c04d02ba29ac2c092be827f0f5c0738093027e381c54b8f12827f00c420492c510461ed40188409009a01cc08b8ea48127039c0a08093006210241f680130e4e04fc78690e70d1a3ce433a92df241247b40da8fb71a4904fe073814101261c9c3e28095027e11b448493151bb504fe0bb861308b60f340a8832d027e1e4e1188f1482ef00c42048f030d1a15b48fe91b5149e160441f91ed075a18ec42c86f30e4605dc784472784060b1e79a82331e19080e11a9162812700fc204804d01a60fb4322801304060b1c0498f3504261a342d2844d0c7a072487386190356479a049c03f0f2601342048203012a024c393892588da242628785731246128a3c9c21325911c9e22686130812116c1e684ab0e4e0544196813f1c1a382c34692290b4a420439e8f5d25da15c433a8d3509aa34ea393c03108123c0c2b691b50d1a48a441f91ed0e46216478486f3076605de3a587928127034c22d804d0812080c163803f0c2600c41e680951c223c1470a8151065a04fc10984ab1eb211b428781770ae61c9c216890908da00fc91d81c9135e27240d5809320611c9e10986450a6a1c9c0e489098b020f7c40f883b25be3d82163c03108120f348e48235107237a46f68efb103a45945f782c707bd080e01f8031125240740b887c507460abc19b86a90d42080c48491c9107220ec40e87af23a1242680e82af124a03247ac91fd095625042c09263035628d20a0c1410b634c0c7894141a48a3cc4073814113520504798861308b60f3404a8f531c0e380c780832d027e3d4423684a38a1e113425584a323d61cf44ae41418282380c703803f012a032449480a309563a8c484842d025e16c2527c0310812013477b8f0323fa46d441d91ed0f5e3edc78480750cea0ecc0dc8d1e8f8b11342558eb4827f141c573813e858f161c2c18fcc8283380c703803f019224a40ac817109563a8c07e842b058e48cc9314119809a225486a90ee81cf04640098e7d1dda00b4026811d028242fc79e840901ce16048b04397819e4bea073c119002639f40a090bf1e7a) (ReplayFast.packedGroup 6 0xab43a183c506f506662d289d48233101c029867f0486445a06ac40b023101e620590ee8083378c02080d500f23722090d1c5104101e603c845705d60bbc15782b31c2237542108121029a407428a815b029637ac0c1819920a20b120ccc7d5106e06644e890a51be637ec417921e8333374417082ef055e0ab405a8daf026604745a9819906822d4203cc2eb05de04d40bd8165055e384403c8deb05da0cb405a8b6c827320dc624407985d60bbc09a817b02ca115c157807904de02d46d788d116da25ec09c8ab50f7109be0a782c91ba101e613782eb05de04d40bd816516ae01e405a426f85d60bbc09a817b02ca0b840ae8dd100f202d46d78133023a2d3203cc0790466376a06ac0411bc60bac17782af055a035409a817b1b92115c0b2826f05da1d0c1c0837b029a0eb47108571033a1f5482882b085db04d41578deb065a054460582c902bd09be6e4816505d60bbc176813502f60abc05a8b6d065a37ac1128b6b04de12be30b86892005073e0ae81ce8843058415782b31b9237540b6814b0a36382a162c97b217612bc6fd42b1813e25ec85d82511b5e37ec8248e1882430bac17782af0566050c866922281ab378c020812105d60bbc15782b3056214540a5816103060b1406a8df31b920bac176826f01a60b841778e1904a2274405a81331b5e04745a740d58c4610846fd8dc908ae3864128809f01aa12be8528dae8843372420390bb20a21082162c515012e185c3b3846b22520b143448dfb1b92185c5a08421906e45dc2b88e20858b37cc2038dfa85630bb417582e105de4c82090c2ed05d60b8417782af1ba2407499040d5806210341e580470f721eec40e87af17de0f7c8ae904d09260354090910880f3084498f40419bc601e4259804100ca0ac45f491bb0b460b140018e668563472c020c0410e4e102c6fd4041879e004c04a86b10d4e0ab4159882700820ac46e0859f095e03f4224898702ba47ac88986330e890ac64138dfb1c160f3c04a8041122a011415882ad056612bc07d8117084201cc03b802f03de26e46ed442181263864130846d0f561ebc412883b08422254311866d1089209e6fd88a10e4f004c6d744b380f2378c00984b30e4e209c6fd8daf114301346e890ef0f561ebc412883b08422254417c67b1c41209e4138db50816393a413c40d1d6d12ce03c8de31be6004c3938e0b1b5e12cc6fd846d0126114470c8261104e10844148e21107615c489548278956013401882ad0c461a2c4228827105620743da83df20de16044178dda908b15cc255850f0d621a9c8f785b50cca10c48f5853702ba1d123b3c44d14bd1c9e8448e0a858b2bfc73440799bc60b1417582ef0a8205fc0098dd51b5e141c0b3856d08a6150435882eb096601e46fd83cd01263864130846f0ec61c9c336868908fa47747084727879a199c33186170b6a384493b91ee80f3150435882eb00f2259413087671c3238843a586751985167e0098dc3012636e2162c2c51bc510866fd8e11012647bc70c85b504c211bc30b86890cc90b1600982af0566407428a82c5029605340b08421096710140098daf081610346fd8df31142129c70c906700063842210c56d1ba236bc08e819b0fb620f48da42c989560b221fcc15b05890b2601c812d25150b1628a9222839f1d0c912410f889a2d1439e863a81f3168459b40038126004c001810f01f20b14164867108aa181c47e84b3130e1124202858108f220e41de81cf0c590b2673d867108aa3cec2068031046611e47888839042620741ef8581240a0962162c0f9021e000c0498f49058a3cec3388c83106e20cc41c83bd0ada115430384b3130e11242c0862d0e46495c77f81670a0e154c3a58f4e858b004c73d8671190620e440e88370c0e0f2c1198bef24fe3c442478eff243a096611a8f2e84130b9417883c0825f082478740f98006295c0328aff0006043c1fc80131cfe15b422a86071cf20f2c73f8daf00ca11a491886231152105c25585c30b964a8425b84c524f239c40ac901d24c6263c0978e7301f2162416282c9062a3a1412c8e7687f3000c08783f9107e221c032867108aa181c45485b50ca22fcc338883f110e019445485b508aa181c32884ab1072207491880d3079610340188bef04660f7c2c185870b3e10840ac85152446263c98b8f148b3f11543388607107e221c94f8837245645147048fcc88433c0c3a58f0887f319c464191c9081a3cfa087c0931e8e000c52b810e82af03241998156821f000c79e83cb00ca11a43038aff082e3d44950845f096e043c1fc8f00821f043c93c43f9895611a420b92a1098a132c03288a90b86172c79e8e032462188c0ac8929203a498c4c78173025e3c4c07c8589058a3f541648f571e6209662d986b507661cac38b8d5e80f31c9c44c40038126004c03c8e7b00f209640018093084211b4775811d1bf637fc3388455079e181c32280950892143c25391eb22521c8c3898f4f102a3fa42cf883910763c441de87af07f218b42028c64884301e4049800304b23bac7a48671190620e43e890871dfe0ef430384a70a2a21140a6841d084121167758671190620e43e890871dfe21043ee83bd0ada047430381a10a2a129c20e84211e9e056c1d98f2e87f3112425383f923d501e60018065104201e412c800300ca11a433884550026)))) (q (q (ReplayFast.packedGroup 6 0x228631d8f350c060a4c3138b648e6b14e43018bbd05260e141ce839f0c7615cc26c89a90e6a2f1c5e588a11e692f2e1b1834f17452f1e5e38363069e34fa5e3c63b1e6a3ccc79c8bc7198215346c94bc78ed218ac6d047358c761cd46d48da30c560d8c79a473597aa2dec5d28bd717961df409b834f0c4a1cd24d4c9a91e612ef681a86029213314c163468588e61b7436982d111860adc301447388e61a12461c2130c0207a414f468586323b0c10992d88c932f1c5de854d16e511ce18c8ec3042646ac4638e5312120b5c47e8c91203a03a4156828d016a398c29c8a530c92137c6a2847317b646443a280af21a20e141cf8701135e174c3428c0f181a31c44618c788d0b1a14982875582a2459a342cd01044a34ca324d1ab118e357c52992cd06320b5c0748ec3055a180c300859b140a14dc2168ddb1bf6019437b866713c911ce6af8a530a72084c27a8d4517b646443a280af21a20e141cf8701135e199c2e9864908e6062c3428755180f3cd44508f308eab054474b8efd08123bfa342cd051b2a34ec6cd8d8d0c9e0fbc1a7900088e711cc79a8f311e72440433d8cba88e726a43428473069e32ba342c34f1959192604c8271181e33b434288c3180e30546098c091822074c32487548d0b31ec6198c7d254e1ddc3424ced987e32161128c60918702641388c8511861f5a642cc87186a33b4642864b0eab1ddc3aa48c390a6230c3ab80930006406a731d2cd09e2136430186011a8a46442cd82f1073e173c502846f25363e7a729c319025a0b5a484c31905ae03a44638ec323560ab42268e5318d214dc8c884d9091a2422729c59d23220bd45028e53161d31de64f8ca30ee23292605c32d02ca302a629cc7706a2314a65fccbf0316365a729c4d91635222631f842f111138e61ce8e3880d702b41fd806a9c9f123439086b48def1bb41cf8fd483ef0c4437b81f683d30e6c37781e91fa938e664b817a9c334a240af4e11846a3cb2705cc5718ba1dcc6304c97a5fa050a62ccc9706a231626fdc1e51bf538261a882c69bf707ac0ef4c9187324642645c0b10d723f6c37a4c0f981e322c642854d1921322e2a385451915303e6088c0f0a8630626f6c1071bd70c444ac4de38c9248826edd00b241d077e07791d883b7077c0ed4dd590c61ae4382832384661cb2111c323056e020c111480f8e1622e4122912c8fdf203c3f74dd18cba09a21cac457079646f43a583949b934144402809b0a0245026e1c16d25cd37060b68b449b73045c27e4db584a23ac223bc4571036207c8288825107642ec8bd854508ed076e0ed802a9b631c643af4daf843234826d5c09508de41b249dc5730a1e131c24e893b1676019c84f4d9f9e5a3b4c77d8f2f08ae059490f90d92175357e21890f2822323541d5817d03061c6c08881488af715ec0d746ad8d421ab42d949b1821a23062ac817e8d0b192c3a9868511162302476c3ef1d7d22fe85d90d925e518c639b86310e7a473a383c81d220d04e68a281388c9b01344d8439582ca115c061814f0ada421c4569249237a23b43e987d50e0e0e5432687bd033644b47c1811f0f9222fa68ac4a923d505e60bc899e989b0244046805d208509961328a7e8e6b1c14396914d0ff11cc60e98273211d0c5e18b917c8d231cc4348873493e30c6c4f84c41873a060a1aecc4106920d7c1ae8c5e9883313462083631a2931361a8834f1899353621b84390e412a6e103907d1536359269ad1b521b23e0a573cf8321b2320a3e7c1670f9d081e3a38ae682d7081c92640e1879a038202ac16b00a92cae1e68b2a8ce7118c3394d25819241ea160c6cb05810e5e288839687b714741ed4d1f8622466a687c0411cc532360f5916c97cf161c5f34c6588be32325ffd26b17fd314638c8446988b011c128915a9887414441292d6984305945fd46fb88321bea600c4570cf205b464190d9215d2fee22b804721b646223e7d0870ada053c08e87ce97e712e43534bed822e22ea5eec05f20a92dae2118f6a96af00bc0f9807481f3165c07c4b5388f243547504add80621ebc40f8add209926c6228840b13612d461db8f38969f10e431c4b4d88122d025a2c463215d06460c8917a96071974581428b8022006404641dd8516077259eca9b20fa2bbe54d8aee95cf2cf483e8a9b15cd2cf63b887790ed6359a577c7851b552a6e3c5877515352b9e3b887691ac52a6e3c08da8952f3cec0298ed48a3f3d0478f82391e1d055e28f8156815700b40554a6b898a0ff252fc061016d293e28d809707a2478a4eed04b045112b6256912893ab05d42b149b98cf2115423d499f80b2484a4aec165217524f60818c6317b9249615e90fd03f90b0618280dd0581245637385772209242617a82eb1689234668788d118820d0c62148d186aa0d2462848a9915223446ab87791b3d23463bb878f1ad122a63c587890ee2356a450c67b1e71211633c906b21b211f2417d073074e02a2084c03b03920c5c0848a2d24e9209e02391b8904301047294767a20647ba393c39f07321c82353c06508d20ffa2d1c22b1c71167e20b85c70c0112ce206918721b22ab2210c617089a444a137c01300c101061378041045e3842177c08100fa00aa176c99f03390b263438bb0858b40f430042b1806247b2137c04104de08b46f5426f85d60b840208271055e) (ReplayFast.packedGroup 6 0x62c0de802106e60dc4272834f063206bc1e28059073602ba0d7c07d004206f405c842d06e60dc427290a907d22d8419f8319025a13bc2788967078a0b641788385073e0e6c35286b70d4603440d782ef0c061a3c28fc64501721714850851f04e610422e2cb9b17322e5c3b4872e88670e745688c40858f145428880d0840b0c6409684ef12f106f6010837306e201f4272873516c20d9c18c82ad026613bc07482cb059e13c426c81bd040a0f1417a839f053e180c2ff85c10d1d0a7e5028e4e840b0ab418c802100fa0dcc1b884e509de04cc07482cb130e13c426c88350ae60d9c0de82cf0e6a2d841dc86030bfe4ac488e8fd51bf6171421e8e4e837b24c41dc8295208a17e203ec02106e20dcc18c853901e204cc010837106e614e445e803b00fa0426102829e80fb00841b883730a7222f401d80f1093e13ac2748109088610f428a851301a201f4163410980420dc41b98539063203c427484eb093e129c26986f7117a2d841b382ad0a7610ac219842d0862157439081bd0292051c00c802513920e740c183fd1952042415b907500c2395c72a8e510ada2f0a0dec03b004203440de82c7858e2ffa0dec42d086601f601d807d03792d964d78957015e42425b0c02106e20dcc90c92dd089a139429d4ad180260f12529c0b900f602ba4bcc95705b1259e10c8957935e4152484c6eb0de2079c71a8e6b11c224244ab813716c61dfc5b4495797461dfc5cf490996e61dfc5bc48e196ce2e8409b8b76871f10b421f8640865f0e3c19748cb886a3eba463cb610d7a2d9a053c059014d230e1398b5891431af43618ca28fcb3f6c3aac31103a607f2354c62b1e811a1618887308c9309cc24e45ab9e623ab42058ffa89bb328c60b8c29191237b46404473a1ee07f2010c021078510465c38b8507b22e0a1b1c5150a690d6e1ce8ea8869f10ac20842d7810617fa0f3c64903ce2dec2a18b7083cf15142a38bc083571a8c0d7418b873a05fa097c39b03ce3f52010c021231a0b5c1b140ad98ee1df43b48ca081471dfc64f402197b6028c097812d0042137427784730de606c407482d7031602b41388c912356084c2d5841721ce0d6c1a781df03561bdc60785611e060cb47058f5c86b70a3414781e90bf6232c80540a3842626bc8fc812f025a008426e84ef08e61bcc0d882d7015a09c48d580a3073a0e7c607856106b60a6405a85d50cc616947ac80031eb5028e8d580ad05ae06c42398c91025e04b401084dd09de1bcc07486850d52028c71c46a9816a018c37b8fd5181e1584706468584e20d6a2d5c95312d216ac35e81e90fb207544bc45ab92ae254c058896888e70b5c0568021192213cc8c88c5d073610ee1128c3a869f259c4bf89510162255216bc18b01d6057a0c5cc91025e03ac5ed91b6825f008418c834e815b05340978299192211cc01085e717b60b5c21d89870d1a176c14791ab063226a40c5853914a645f405689af09ba100c3aa866d1b3d10ee2778ad085af46dc0a189c91f010a7e0d581c8825f0c64239843b241e1b74097818b0d5216940a691ab0e8a14e2097c31908e610ec36e82d7241e166c0df812f029a00848d582ad140a16ac14f839b1faa079c0ef842d21fd16ae156831908e610ec907859b0dba281416b8c91203a03a40d880210b4a17ac097814d04e246ac146808509de14dc05a89a9085a402c05187551e724c1479a867b197e361c68280b119dd11ce0a680212356084c18b92b88877008421d84f30bf510ee0f4829f0632008404284ef029a46ac529853922fa02d44d78bdb015d0d8e01091ab25710d3e2118132831713bc010412f804213bc22184332356053429b4021a3560c64097843b002e00842198443088a40140c58293051a0a6429e8537259a1b648be84f1146a4644178839f1f3e311c4f2418b825e46ac2199005088614dc09791ab0866401464888e10316110c18c853d22fa13c4461418b851e1f92097c363192211cc1478319025e3b0c463829903620a5413891ab17b616ac278818b16ba08945ad418b8d0a062c1a78b6c8d0b0d3c5cf45ab86b616ac34288a101620d3c5ce48a1869e2e82342c34f171916ae1a78b7e893b074c3ec435b96b22d845ad8b670163074c05883110d7a0d6a1b1c363063204bc16b80ef192211cc76188c705320a543368f310d1a1a2c2d58bdb1e723cd48db8f2d1df63cdc2b880031da6367c6108d731ced0d8e18c812f05ae03a46488473051e3b0c14c829523560eb41568a35135e06ac0d686f705a22f6c50283631e7219b434585ff1e62173c24e8f33260a114c23d8685107e136442c848d07fa1ad46a687230f2a1d2c79b4685972208945cf436389be13c42b08f33260a1922168c6eb058f1bbc2ff412f8dba11cc14a8299063204bc7c089af20b204ca097c6dd235645cc36986d90d4611cc14a828f053219b464880ef01d60b4480e8bd923220bc40d7812f0d1617fc4d485cf07a235cc89181df127601141638bcb1e660d8c2068e7686c72b9c7bf42c7858e0d3c1b18d36825f24240978685058d1cd621892e88d0b31641ec8b64825f04bc7a04473992246ac15684730d3e1adc36c86d30dba1a147c080d301d6407439a88a1193a31d463e8c93193e0f6424b88f1113a1bd43b49191073e3282450c8a10c060a4c5ae835116d12d9662a83511901)) (q (ReplayFast.packedGroup 6 0x1ae438587711b15077e18c81df09ba13bc010837109b201f4849813306e6139405690a9025e0b1c36e8367067e0ab439a834f0ae610cc754859b0c024b340f48a050a7a10b414f80d10d5e2a1c333841106461a0c2e24323844a0c8a208ccd319b233743be84108d073c24781874b1e0d0a7e36e82ad20160a7c1cf8a2c8b370c6426e807d0b36424a26ec4ef09b9147e47e85b289bb00841b9837100fa1b7416384e505961cd447e90032545077e0108367063222240ef857516fe08945be44958d1a16ca191ccc7026e329a0efc31911121394010837106ce0dcc099834f0ae610cc24d81df16fd08fe2d2868e83d70ee434181e3a642053c6e941df826622241128b7d05320f141ce8698825f0b1c010836706e6077c67b8cdb025e089466441df80fa078c2e881de83cb174403e41df80fa078c19181df09ca0b1c010836706e60c6426e83c51faa09c40f29093026606c403681d1067e07ec3f087eb03d608fc31484951a8107ae28f8d3c83cb07ac0f2807d0af21b74010837106e603bc07482cb00fe15f48548dfa8afb0f3c216863f0b6513760ef8021073a0ee42be84dd09ca00841b88373063204cc34cc34f14a515f61cf82f109de01f40f185790646077c27286dd00420dc41b3837306320ab426c857d212604cc0e1808d0516017c0d585cf0e6a3e7a2bec4d90af21b7415682cb11fa16cc2178b1a83c713bc0ef82c700420d9c0f1857d0c01078e163860100420d9c0ef831900fa424c0e1813306460b1c15686830b4a0f141ce81e300f602e453f868e8d070ee414c8c4c8afb078c2bac29909bb04b405e449b8532294a1f4c73520050c8e16383190dde0bd41e2832309de0a64300432383be0b1c010836703c72e5c1128ba083bf0b1c0108373063222f45e9812f83be0fa47128319117a0b1c4828907025d077e18c88bd11120b1c5e6412f86320e6c1e288bd00fa3f5409781e303be0c8a1f4c319117a0b1c3b583e90dda2f521f4c31907360f1445e888909ca01f401083731faa04bc0f18323059603a436e82ad09b206141f481de86470c64849813309de4162056c49b015a00841b882c7063222f45b340ad858e00841b8831909362224272836706e60cfc40780ad1852307c612877d116a1a62056c02106e60dc416384e5101e0c6424d888906ce0c8c62f8c9f09ba02b465291a70dea226a26ec39b078a13643a98fdf0a821372191c31100420dcc1b882c709ca203c18c839b078a09c444481e906ce0cfc15685750dda1bdc26c87531fbe096c0e885410ec21c04191877d18fa321c3d08c1486470c44138833f234e228c44e90f710c60c8c0fc45758622203c05691a70afa228c44e90f710c61a6464c81d51baa07e224dc02106e21a0c60d849b09de30c224dc02106e60dc461e8367185e1c141638c3b0d720cfc18c8835113a218c24d8271078a0e7c61f822f0ed21cb224dc4e500420dc461982c718760dcc61e86b9106a227443188f1114643dc44d908d06221b8c1b38c2f0e0a0a9c03e86dd067e0c6444590c703f201b40d8813309b2034c61a8481111e126c2ba83d7081216cc425862318121cb43a98769187d222e1b98371187a07440ea86f7187230fc37787691faa0ee4795468389ca0b1c010837106ce0dcc18c8682901f228435c8c808d071a0c1128b5c8d071a0c1e2839f11c209cc6138c29183e30ac44586b9101e27e2470cf2b11c2222e4bc876919091a0e19f827107720a64445868312f3089462f4967913620d2341c68311c3089462e46838d06089460f46838d06347a445cc9d193e309438588350d071ae4451889d1116218c1128c5b0efa18a42be872d0d061c043228760917b0e6c14683c491130e6c14783c4906b0c4437c4753873e156421987630316055c099472f80fa04b4810470b8d7a1ae46c446f58e160e4445c82250ea630f432381e919351a6638286290e5a228435c8c7e8afb316c62f8c6118aa31743148703114222d4396451f844a341a24ac2251a19104666e8cdb19b218a436186f521f61a421f4c3cf07aa10b444485b285df315c1128c36858f00841b8837309d613c429c410980760422102c22f2141076e05e826f0171029e1ce839b014d06f644e86f8835f228c44e886d11e2164c34c8494835710dc21c8e4e8103115c5a9407f888a34aa015c443087a00aa03ec1bd025a06bc28a850f031610f4010837306e201f427290a9037a0d3c27882c709de02042ff81e900fe0164057407f8632008403e84ef09e20d9c1b9837109ca06f485481af087a0b1c0408603069e1454287818b0bfe07a45b282d90d461adc2898a8709b20fa40368b6103b6003403f83fd0356074417883c504e210420d5c1e90dde0dcc19f81ab1fa9076e18c802100fa13bc278837306e213940de90a9035e10f416380810c060d3c28a850f031617fc0f48b6505b21a8c35b857d0dde144c54383e916c20cfc646802b1faa017c0d5c3850772147c2e740818632020410c81db05de06ac16c41af837a01f4010837106ce0c640d781470ae610ca0d7c07d0ae600841b9807d09ca0dc429e81bd07d201b45b08367031613bc27881af04e20ee410f86030bfe0a643778967040a3f5435b81d1082110ee21d8c5c8b8b337c1128cca882317148638b8b170e104435445c597a62e245e488e10c5606dc7e041af80fa) (q (ReplayFast.packedGroup 6 0x62a396c117251d1a4e556824708c641e22e6c7b7209916462c886930b29081610285cc8def188c10246f5860a2bca355c6f122e11a5634a893a8d33091451f43e98e86400c20883e88d07365c6cc87811aa9195e1d2833c8c6f15ac4dc457f8d0e442a003d0510c0e2014003906a8a274904921849f1fe112c637886ef07f50ffe5238be887c711242888513148e0f8c2588437088228142e1857f00360ffa317c2e705c6060a2e2c0df0f95107e19f841f11a1166e3a183e888871444221843701f1165e18a831d039515ee0148015039115d621f842d094a18fa2b0c43f085a18f2295d0ab2101147e278808e89d313b453c44dd887e10b4346863e894b1ce439f8948893707643278884892b074c13c81f889171d2c51f8657084e16d42a784b7255d122628d8144890f017c20d808e87cf09441f3427b808e115c018840d04f510ee203881b103e2f8c41d856925e510ce2628d448197032c01f815d0596129407e441188823d9481943e7881a011c56e87bb22b50d6e417817e86b300c4558904c869f0a941c5905d053d0c8e1cc836b07810bbe29591d6858f294c05e42b38d7a1204435429f8d8a0d6415e41f786361b4c51a8fb683d714642ae41e986e2481a0f3c6d32019079607583710da640fa0f1c86d0ff50496082848101ba12fc74d812483bf36c44c5863e8387115c22a8ede837f1024552413d855e0acc28d813c83571d2c8de4195883634620a1c207167a35aa097c0411c05042e5c88b970ee62e6a078c40d1a2503be48780e98eea241a068c4530ad611ec0858550817f156c1d581130ec61abc26640b3902e003420a8abd0862187c1f283e7090e291a053c40d0062011c22b862708f2445c0408d13106e074c18790510e62026c3ef80a38726040c4f6407f881a020203ec047115501ae17a83c480bb227c37c4021801e01ac010837106e60c6429c80f1026500ae1178f1e801f0084035837106e6496402e802100fa03a4165800f0b4a3bc2007c02b002600841dc800f01d21cbc035807d0b020dc41b38117055a053c4e8807f161e46cc6eb407f9e823c1401a83e1192e1f1c05f405d80ba00ac009829900420ee41b380e9063222f400782cb00fa06fc397806b0b020dc41b981170c1a028c7038f571dda3b647ea80b3029e3c0464b80cf1d524a7428a807f030610c485287210b923d1c3a38f5500a619bc6da40a381463bd40a78f09192e14e42538f45006a02fc3e383e0814715c433d8d3b044a341203fc6dd055a42f4059402b80ba01ec18c802101d20b2c035807d06e20d9c1b983c505ea0e7c015853909120d6c068402b838606fc03f802b2159017601080e900d601f41b88373055a017417a839d073e0ee429c8b0f09a615840f38f59010b08bc792405d8632029c010837101d2003c165807d03861cbc035836706e60ab402e8c970032211a02ec53909d20234626805d03c5003e18c802101d201f40e1872f00d60dc41b38373055a021426984e9001e029c046828b1c7201740a186f70ac2303c05183b912123132051c3c507363c944618b5a801f0c6401080e9010a13a403e81c3037e1cbc03582c706e20dcc45e807b01de00ac097900b12a225540518273001d028e1b88373130625444bf81b104e20ee414c92cd1faa07440518c8a825f10b429d40a38f46028c4b8900a81df0d9c45e82cb036201b41b8848901a20d6c07783c48147028c6518783193903be138837106ce0dcc21d82ef025e30f435c80ee825f10ec177812f044a1ae462f40858632008407481b10e5e01ac163807d06e20d9c0d588bd010a13d40ef839d077206540f2407f838606fc36e82ad201601fc01580ac83cb01ec05c8a5312ca267c21a84cd0916402a0efc8bd00da0dc41e2827103be323c63d8c23016230da0efc37106ce10ec1b8837306ce203c09780ee81471e2405141ab81d201f40e1872f00d60b1c15681ab0736108c27a86f1189906ae01080e903621cbc036806b058e0dc41b981aa814f004c05383c481df0dc41b98c3d1836222c077412f844a317c0978c1e83572d6c5ac8b69118e2d9c5b18273025f074c077c77f03ed03a603e8319025a424a059c2ad1faa28b40f640ad8e422522035c07d00d64084096807d00d60c640e0893104160c64035802100fa070449883b9204213bc05686dd1faa1aac28f40ad80420dcc1b884e500fa01ac2f483e880d713bc0ef831900420dcc27280b3111204bc0778575015a0b2c074836700fa18bc36e82ad03ca0f1483082f1073a15ec2cb85d109b204b472781ab00d600aa0f2c0b30d1a02b20efc31900421394059812f01de0b2c03e80ad0c6e1b7417a86ab078a13bc1f28494825f01f405683190b4a424a056c3190166222409780ad09ca01f436e802106e20d9c1b98735069e077c165901d0aea13bc2b988fd031616cc3568579150e19ac8bc81e517462f5c5bc81370d0507963b48b9b044a2e920efc02106ce0c64059888909ca0dcc1b88735069e02b403e82ad212604cc0f281c309de15cc219849b1d52023402e86f703d619ac34740b3825e077c18884e5058e01f436e802106e20d9c1b98319055a137484984d9026642a40d8806d09de1cd41a785730b3610cc7548601259a07a4502853d085a0a7c14580d114a61abc13883b9150e08047ea87e703a2229c3ec80b30d7a) (ReplayFast.packedGroup 6 0xf444f98b790d0e2df44f787690efe27dc4ef839f0ec245bc38e898d13960a9c83082e505fe0c7c18a85cf1232271c4f38f6d11361cd413489c296fb11dc2518b79087e10b42f2864096f327cc4f5877d0ed627bc48689f696db2dc45b689f296e327ac18e8a9091971e043c38b049187279c1e7801d086a0e6c1cf839d138627dc46580af0c9e230a5b6c77d13dd2da64f9876f13ed2d9e3768b658e22252214fc301053d2d8e21f8435113e0c74444866a96c3242c483878111cd2d765598ab70ed22aea3fec7fd14052d4e5a989f2811313cc0444b5b8bda07125acca1b143e1df45114b3d967a2cb25a9c9cf0f0227ba59ecb290f022a32597ca7915661e0455b44a3887e1a3480184a2963728d459f8b350eea2a42251c68d08ee10fc1e7843509460ba417a86eb0dda39548a38e5b0cea2cfc59a877507822a42587c9eb0372292253fc43f085a29fa251c3cf086a10b441083d5087e128a579c43d085a13ac27885348e4f10fc21e83210e4e0f024bcc97916722cd43c08a9095cb02d426e890295b32b645828b090efa2c0256ec98512fa1df44c04ad995b22ce43c48b4295b31e0c3bf8b3495a328d459f8775166929fe1ea8023086a2c4a51aca350ef21e2c5a34a6794ce1de43c28b4a94cf2cfc3b78b38946b2a743b88a94930f01bc4a3497992f22a643be8a9492f31e2c3c28b428a571e2c58244dd920e1df44854477879e3d14295843f085a0f5401184351c4238947b0898709ba11dc7428409006214ac7b08029002a19b434686871ec602f47ab845b11d647fc2fa85e71a2206dc4bc452b8a560f3c01480151e8a28d42c0858914ce3c6a51ac3cf1e8a137423b8e85081200c41ef88230f6a137423b8e85009a0f3c7a284090062188c0149179046a3ce487780751dea07bc3cf44dd87a23d3a23bc3d108ee3d3a251c0231626137223bca7f1e7211dc009822d1e5511de23b8ef51eae3b841e78f45080e014c69a8f5d1c4a29fc79c8041004610d425182351ec111de7ab8ee1079e3d1420380531a6a3d7453f8a351e5611dc228843f087a10b40148435006a0f7c2c0857319522f8c78d883723c2487c5728f6094ff3d5c1e78f45080e38942288041087e10b41ea83d3004e4c3c7f88ef514fe1ee441c92f3243e15a4336929d20063c24137895d1dc129fe1e78f45006a3894020842d07aa009c3e8881d07ba123c85a8a7f1eba421c7844ab1863a1a4253fc42d07aa0f4c7f891e894a7414441292c283c307842e74a4791fe191c4874a359e7209c41d883c30172239a4c3c63d130e18fa295c22f1e550d8621e802712c60d842958a988e0f1ee438387ba93fb40ec53e49f986860d4454c49d986860d2451749d5844a288a4e6c34906be29c248dc43f086a1bbc17a82f90dda246a4cfc7370c7d261e2d089cc930700a400a8ad892ff19e490f497983923c6a4aac0a30fbe07e223bc3d11e9e10f421a847708763d724a8c96314b20d4c54c48dd85ce237249dc05f25c924c62b6890998923d9c41b490584a24562352c449094e462a2a4c6a50a9123f601390aa886f003400884c5091a10dc1fe48e19fea230e1218f848a43148429790aa916b1c444ec48a181ba201244fc31d052a4182445c373062a0a3c5f847fd94461e0450f42bb8a3611b44ea4223821a0eac2ac817f11aa40720f1c6bd0df104a60948bf90642088c0f185f30bda17846bf8d771af21a4468191a9057621d46c28e8706e60dac6938d39060a46ba348c39b050e0f1215dc6c10c4e07646f181bb0d21078e5dd812917f233ac187832103c6088c45e8d03057636143cc86918d22349a3ccc6c5036a1e6415e42bb861e0dd41b98c791a4e03640da82bb0f3343f44314691844a0d9c69c422391160f020f1c33f02522fe41909017078232e41cc8187031e34e463c8d7506a222d2094c4f103c6349c0f2802109d604a44e0853883c71a441118ceb0606078c19084eb0782137c6b6833f1ade1b2c3e58697a1361ff2348c22319d60c0c2788d7507360e741cc8d03197234e40e984eb09be230c6b68d6f235a1ba43cc42238be635fc2788d75064213ac2f685e109be35b46bb8d791ade088c44f83c484470e6c1ce8d0319724b548d441e389d6034c2788d751ada037c63c81e306ea137c5ed919105aa0f0c6b78cb907360e6410f86e9118646b46818d3919d621540e9830318c5078e06983211b0a078c1818ceb17760a4c46e82b683c7034c0f18d770d222eec0d886970446228234bc29311411a462f28d7f09e235d43c18d6d0d960d7c314869083c7078c6b646918d22453c15e41e38d961a5c675835f0be617846bf8d790c4a06ec15e81e320711a5e36580d3037223f403688e103aa35e41af85d9057a35fc3fd87a70c4a21b445b858f0d2e1cca47ec6cb0642137c09984f11ade04346ba82d519720cfc8d682bd0f4e2152470c1b906be2492463cb2f0aa5230e081810717f2137c6b748b58a5e3612450c1b519d5227e1498bba91170e6c1cc8d03044a34e2431c273233120be37482df10a6130240bcfd1015d203e0378752900b0c148cb47eb81be036c49047c7a0ba465a3d1c95312b606e44ba473f8e7e3ba23a9c6c90372249239fc14f1df91ce6743889d1ed91cd637381d901450e261c481d306123eb2398c6170d0e1982397c4ff09ee1bf44fe418b821a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25244f085d10e0229c459e82a7070e27e40ea81f90fbe0afc4f687f9044a1ff40b1865d22de26ea5ddc3d5079e06d40db8a51163a1b742d9447584fa0f3c23a4985803a10d405490730cba45ba4a7c3d5079e1b3c2d9482187aa0f3c2d985ed24290efe323896308ee10f41ea83cf07a6007421a8027130a0efc4c0878d0eea1e2c4b8898912fa1bb488f90530e2204bc0578145129e3fc44a489c50db2257c4ad83411f8e05947bf43bf8c8e258c4c2827d08ee0f541e986eb077e25c43bd8989025e3fc445a43bf8c8e258c4c286cd0dd60f541e7801507a6009c29384f101ee25a448988211fe225240f3871712b60efc4af498588ee10f4216853b130a14f43c084e313012e9659a8b3f0ed22ce24c1c7731669230e7148ff08f3f138c07b4647918609f4323898317460f3c3cf821308e91e7e1e7879f173e11d23cfc43d079e00a4013836706e205244be84750f3e1cfa5d1c27d079e29da5d0c2cb08eb11d47a04b9f842648525cec43f086a2e6e1cd92d293072e6c13e8982973711dc33d83cf1e7919f6271853c8c8f230c13e8477087e0f541e7801d086a0f445cd83c505e20e6c1cf839d0cce02bc2d585cf1436289c50b86471fea19f48074b9b878609f401480151fba08125cbca51216e2d0a5c8c9df141e28f43cc8b08971b15cc0bf4b8b87aa0f4c7f848c384fa2de41e78f4105320a3c14a88db14ee11d490a836711852de61e7865a96d3156446a4b65802a009c07a84e501f929de7088f4093070f3c7a0465b80563d02251c4a30cb62c343b48b088cb71dcc3bf8b4a89472d0c5a3876d160909f6251827d03de260c11583cf1e1d0b761ea83d10cb629da100c9870bd6249c53f808f00de3aca09bc1371f8d07ee10082dd03f52b460da81b7148129fe54c847712f22a442e98783151a28d654283ef09ae2a02251c3cf09463c7a4c3ca79130e17ac4bc49db930e25e42f58aae930f179c2f28b2e9197261c55b47cd8b42169400a801d0bce023c1bd837f063203ac16c464b8c962d2c3bd8b088c971e1c3b78b0c8b471e1c3c68b428ac3232c5a1878d16110c5e01480150b4a072a13ec3cf062e09f441088e0877f0d0406e8fa884fb0c5c13e843f085a0efc2b0911f0c7916362708ace8ac30efc2d1831704fa188c23b843d085a0f54011843507a21584097868714ee16344f78b290bea2acc31883cf07a21bc472883ef15d91636186877516422cc435d8577231e16321dfc5a3062e0efc23b863515a20c5c1e783d30dda1c44410847e8b470c5c13e83bf094611dc21f842d079e0f4c4e787cd0c961bb488f87110c7a16942d1847e8c972a543118a35153a2a443b986350bea17745428a8914f22a3435d85770b1a21a442d88e9113a192a4e5c3132325192e35d86f905ba0c4c625892707de1364540431793960c5a1aacb470ede2d0a18bc27d077e188c23b83d507a2273c4f98b5316d21e143c3903d13d6277c4f386870be217948b7916b13a6278c4c685410aae1b042bb89db0b1a0fbc0838869211a130213ec3bf094611dc1e7801d086a0c5c4e789c304fa27cc5b487850f0e27ac4ef868722de29fa13ec47709460efc18b89cf16f21bac4e183cf0d9a0d544f5877904fa27dc7228b6486ab11dc25183bf062e273c5bc86eb079e00a400a812f0c6a190c25281f70c960d544e34b799386273c1e7801d086a2d4c4f7878d0eea1e2c4ef89f713d6414c3438a7f815e16aa470c6eb14fd1f5e84687d6862f0efc23b831716f2280c5c588e10ff92e2e23b8b8b144e1bb409784a497171de43ba8a1b0be6287a5bcc317077e128c23b843f079e10d45bc8b8d17161bac2f984a50cce39141228e5897170f3c51a8b8b15222a7409786870bba1294546864f1cb52e361e786ed104212925c5c3cf025e129413a8e4697130eac5454b79877e128c23b83cf003a10d45bc88e10b5602bc5c28b8716861e343ba8b0922de2d2a5c3c47711961e043b7916f168d2e1623b8a99152a1da43bf8a9d22de2a1218bc3171395238621f842d0be617b431c45ab91c209441228f76862f11dc25183bf0b560f3c00e8435062e0abc45988670e2e0bd41d18949015e1b3451a8b8507662a445018a9d0d0e1774470864f15192e161e7864a862f16ac25183bf062e0f3c3258b6193b229641aa8a2a8c973fbc1158fd68b570efc25185ab0b4a086423b843f085a007421a8b850c7217cc5b0864a970b0abc21f842d07aa008c21a886716ff0bd458945ab877e128c2d2843f085a16ac31e4b7d87660edc7f745ab84320f3c1e885f516fa02dc47388e311d60d0c2d54b7d803a10d45b0c0bd20e5192e05b8b60877f192c1df89ca96f310fc21684350d0e19942eb8638939710fc216863f0bd20e3a1dfc64b063a128c1e78029002a272c1df837316fa04bc31a84a5039a2de25bec43f085a0f3c31e85a516fa12942d1c5a31c892df61e78b799c8e08ac71d47cd887e10b43e649cb89460bd41758b7891870894471464b89460f541e78029002a0f444e58b7d0c9604bc343863513c607248c689c703763f4c71d84a5077e0bc42e788c28c972dfc4fb8b7d09460f3c00e843513d62e141cd839d2196270c057864b11c12e1625183c496ff2df44e584a3079e0054376839f077e129472292c90b452df64e584a305d20b845bcc4a50785272e251847707aa) (ReplayFast.packedGroup 6 0xafc255829e86c310f4216853d030e139449343558c1a014c40642cf8dbe14f209bc0a5029a11dc0b1856103020afc74582cf02c602940a6864706fa04da167c0a5029a11dc0b1856103020afc323829f059e0dfc09bc0a5029a11dc0b1856103020afc3238979079e04dc8b7868b16f904de1e783550f0229b409b89b686ab0f3c538813713750b3e1ea83d3138a0b3c4f042bf887a009c0a48b69028906061aa87810eea2d2a0b1c163030206be0d78027014a053421e827d0382052414fc3cf0e7d06be13e81c1014a009c0a6843d02920f3c5d083cf035e054477e41af879e3cb20c0c0a5029a00540138181035d08063768711025e25220d7c647040228bc23b8647014a04bc0a683cf053e2a743b98a850a4e29f406f81af1f520d2c1b08a58853f1c44376814d087a10b41ea83cf07a6009c7f889490dae29f429b80df20a63ea40a2834b138a2962100c47707aa1dd410085270d921bb4388812f12210806052814d08ee10f421683cf0a6e0a7c10083b31f5108060a6843d079e009c1009053028a271415f81371456037c52e4137868a04da15fc99501be268a14fc3d507a606bc10086ed025e3fc2100cadb01be29520d7c3d5079e0f4c71588c282c702940a6864708ee0f541e7801507a6009c54a81630a4e2b4c0d78a4d01fa0d5c06f8e2b1c520a7a0d7c477014a191c54a81630a4e2b4c13e83d5079e0f4c15681c114da0d140d782011286036c715829f9fe23ea2100c6d9055a0f541e783d3207e37dc7f841c18db21c5c1b78744835f0f3c53683451e5a0f3c5d04163829a10f421686c90dda1c4409789490dae14da052c64708ee0f54014801507a60efc1008475014a058c0e0852f0d921bb438881af160a1fec0978ff112c207320d7c4770c8e0efc1008475014a058c0e0852f0d921c44376853303620f541e9830d0f1a1e2c5808ac3025e1af47f8896106f606bc37c41c183621584294921512f217a42ee8b3d038221c442d87a7113a0afc526829f16850afe3c08f6d14a107060e0878115ae2c742bb86bd0b25070658c8b430d8216520b1c1c108ea00a400a81630dba07220e0c27d079e11dc05283bf04020ddc7a08475038227e43c0862b1631058e13e83cf08ee029432383bf04020ddc4bc8f4108ea06c41ea83d316a60c242bd85d10b462cf43c0872b0e4a1b9c0ea835513c209fc53681f9054e0e1c3ef82bf13da08943fc87fd02c619745c389b6892f18943c78779161902965d18475014a00a400a8b5b0399029624b83bf0dd611d4323827d087e10f4216801d055a1b4c1b68af312922f0c45d872116f2084c14e82a310da02d48f58573014a1344868486d887e0f5421a83d104260a74151903d22d628e405a437788ee14bc1bb86d921921b22295c7fb0a562c023fdc78f0f1a2cd2364c6c9161a1dd458246c98f1a1dec5a346a993be1e344f74625967e1dec58044978dd60f541e783d306690dee57c878d16310806323827d08ee0f541e7820106f616cc4a786d50dba2a5454c8979145e3d042f4872b216e273a1bdc201077e191c23b83d507a62a241bd812f0c4a2a642978533150a29f43638497139e17cc54a8773153a1bb47f886a9145e3db40dd81ae892f191c5448625153209f41e78f41025e08041df83d507a6125c4368ff115a238ea24bc647077e189454c853314fa1b1c2978a8504021aa451781b90d92125c54a46c9879e0804323862515320efc2978a850d5228bc0dc8fd704fa1b343a2871713b22962354c64704fa11dc36c8fb70e8a2a5438887731539189613e83cf0d510dee10083bf0c8e09f423b83cf07a22a441bd8a9912f218948048fe30d9206dc4e746c98c8e28d423b437b87aa0f3c1e9852f150a1ddc3c48a9d152a1bb445a83359be63fc2100c3bf00520054100837b0d920cd41bb81cc8d930efc100837b067e191c544827d079e3d044368a2f0d921fec5e18a9490db0ddc3158a9886f7191c1008a8904fa0f3c1bd86a915311fee54481b10052005451781cb224e17743fd8a8d10da16562bb8592866b191c1008a8915321b040d883bf08ee2a444bc87830c4a2a1426b8529150229f42408595066a21ba1bdc201077e191c13e84770a5e14cc5428a7d06f62a443bb8789153a22d454a4497835e3db21bdc64715121b1c0d8827d08ee0dec54a8773153a06bc3888f6d0e8a1b64517437b95121b1c0d88029002a17cc2ec81cb151a079c2bb80d30b263f2c24b4201877e191c13e847706f6080429786d50e8a2a143888a9d0eee1dcc54885e5152908063238477079e005400e83d1178e25e42f68af30402273a5e3c647153209f423b83d5079e0f4c1e88f410e561ca47fd8e4d0b52261c2f485e50ba2273c54a8a8d0ed21dfc18881d507de2a745428a8113c202fc26c8bc714b10dee1df815b0c8e09f423b83cf07a22f2454c837b0382273c4c3865b04e22f2c5488a7f0c5240225e5c1b1079e3d045e185d10e522a549598a8c86f72a6423b8029002a0dec0e285ed152a1da47458a9c97930f3c1bb8b9f0cb528d62f985e10bee2a445468a790f0628d25e3c99d127a249a5e1c029002a17942f981c897830fbc26b8ae293f309f41e785a30426196a0eec3a90cba07722d1c1b108ee2d0c3ba8b4b0dda0c34371864712f204bc2d18b0907aa00a400a83d313e607240e2827f0dba)) (q (ReplayFast.packedGroup 6 0x10fc21e8015004e13c436989490e420e641b3912501ee079a141c5770dca21f434e849b054a0a9c5038a3314b60a3c1b38bf0835f1d1c07680a508ee2a640d7876b09c62a4453e82758bca13b4544818187b229e2076c0a508ee0eb407687470ede06bc0c08a6709da138c2f28197956e04de56b83d9163903b60768b4b08ee04dc1d68b43061a065c58e86bb04ea21e4111427581da2d2c23b81370ac20eb45a1830d032e2c7413a8b2f09aa2bc435d86e322de420c4dd8a7107160a9c08390e908ee25e413685f516a509d65a180a508ee0f6456b91931136229c474908d044645bc4dd908314e209d42678af084eb1b8c0838c6303a311dc1ea83d103a2173c59e81d907de1ff4260854122d5088e4bc86450cba19643fe8b3d03ff0764442419783fe11dc1d6813701da2d2c4bc85d1167a15845a1830d032e088c5a9826d165e0ea432e8b030eca45bc38e85410aae26ec5388af107160a9c1f78107105d07fe23b83ad026e03b45a589791686065c1118b5304da2cbc05287fd04f20c341e8827503fe1254206840903622eec3468ff684eb0c343f388a70df20f541e986b7044a2784538426d92f207540e98b3d05ba1ff2111c4770bd225e20cbc13708ee0eb42f38978826f03b45a5847707aa0f4c09b85ed0d9e174c2f289f313c22cb41bb8b3906120a0c0ea8a710dce135c27882a7070e2bc44a3810513da1f7c0ff84ed119504de07680a508ee2c7409b819706ed04de0768b1d014a04dc584819789da2adc1ec84e315ad04de0768b1d014a17c455b83d915ae13ac0cb894681e71b4407940ed88ee0f541e88787026e03b4136822312e2192c1bb903d1606179457e86a10e3a2be42f98a6113be0d1c18481d50be22a9c2bd84eb126601bc3a98a3d01e70c6c0798bc305b1088e136813701da02942718275044613b416e830109ae0ea432e8b0322de1d94380871d0a8213c42f982b703ba0e2c1b689d7159624b455f833514b90db61ec89e3162224dc5718a63066b0c240ea810507de0a9c41742b793a62a84554892b1546296c555830903aa1b0c08286e909020a9c1c38d16844709d423b8785014a09f4111427588ee1e141d683d507a617b436785d309e217945338acf13d624fc59284d713c20c2437381d515d229a42408105054e0e1c16f8853097e0fbc4ed426d826e03b423b8785014a09b415b84e3066a09d453384ed0bca0c0213ac4770f0a029421f843509ae2da48b785950e0213c427682750ba6179433242758c8a09d455789d315422aa45518a5b0cb21b0c24082a7069f2454555427584fa19641a783d91426278c588893715c609d4531434f9412275c565892d157e297413ac2790dce01bc0828274866b13b42f98335155d0c0655d8b2107b22b6a15bc4770f0e0f443258377141e02fc56f85f308ee0ddc4ef830903a609e42ec85e50be22bf457c8aa70af60fbc2758c4b126621f43f3919c84db04dc07684770f0e09b41bb8a0f135617cc4ef827908ee0ddc32583d507a617642f88afd154e1b9c2bd84eb0da224cc4f0810300de298413ac2a7071109b609b80ed04da17cc09b80ed09c609b42f284ed014a176415b8ac7142626b455489e31622135c13a830903a62b8c083848107de12fc2788851126e43dc8ce42b78d8218ac15b83d906010ade4e98a07056e2aaa180ca0913ae2b2c15bc2750612074c0db90f884db03b423b8785136613c40c6893e844713b455741dd935a0f644d140ed88ee1e041d6801d086a26044bc8561030203b44db822303ba29b438e88d5074a2c0c2ab87610ffa02bc5768659020e2cf40ec83ad030225e43c088b306da2934180834f120e06d41448b5283bb11dc3c0834708ee0adc195826d08ee06041d68979014a10fc21681dd16a609fc483829104d6018478e86410f9a02f2136c3ad04d90ade0c083ad12f21974136c2250ff9088e23b897907aa0f4437386e9167a2bb432c85cf0aae0bc43b240ed88ee06042b083ad12f21e041e883ab170e2da42ac80bf223a191432e8a6d15da2cf453787fd19f20a9c382834703b203b411189430616041416f880b10a609b42948ad284db04143c08785075a1b0c240869d097e15dc1f789db1631088e23b83ad12f215840c085590756447459e81d90b46043409a81830ff202644c28813056e1fcc5a9827904ad03b60ec83ab0ab211dc3c08b6914da0d1c1538b870cba33e41e880bf223a29bc57680ed044611dc3c08ad30d86034c0ec82a712860c2c082826d0f3503b606980ed01e6250c53d8a4d020a1f1a2d1c3ab136116561d590468b2710f4216853c8af7029423b8377158617941dfc3d915f10cd605285ed0be609f658a83d9159d04de0a683bf08ee1e040a684770ac210f4216853d09ca064c4a140fd8fd628dc06c892c814b02940a6813701fa0efa0d7c64b153a2a643b68a8482a7125c54e8777152103f609b86eb07aa0f3c1e98335026e1b3407e80a5029a09f421e83cf004e1d1438b81491dd23cb40a98efc81fb06bc09b80a5029a005401380fc88eb005401384f10f3d06be0d784748a6f13c429b40fda34603f223ac0a5029a04dc1dfc43d085a19f429d437786ee2ce43c78b0886ef1e143c38b00853f1b645b341638d9226f209bc0a5029a058c21e842d0a7a02940a6864702c604dc54c8477152a1da454e877f150a) (q (ReplayFast.packedGroup 6 0x40452c834d01e6249c0c08b2f03a2220c0de41d181da2a54183884d1d0e12ec0dec4e114f906060768a95054a0c1c0808a590302214c4528f6c830303b454a81070dc611dc4bc81af153a13041f78a8d127a19640e84101820e03b454a86e308ee25e40d78a9d07aa0f4c38e89e121062c0c32286590ffa2cf41c981d910060b7c74f8853110a220c54486db14f903ce07681af153a11dc54a877f150a155c5408559133a041c2a080eb145e0c1c272895914f903ae0d780ed153a1bb423b83d507a60ab40798a950d721dfc54280eb12c606044a489e10e0229644a881bd150204042a08559133a0cbc08381871022249c42784e5110629f2080c0ed07a60f540d78a9d0302278452c82a701e62a5435c84770efe2a1407589510dda0ab44a48701057e1b8c4bc80a5044626745c283ab0b4605f4322865d0cb205fc49380990ffa2cf40808313071a076440587f1116e09c4399862300c1088e07680f3152a1ae423b877f150a03ac1b08962837b06bc0768a9d01e62a5435c84770efe2a14075896307a202fc26c899d030e249a0c0c0ed01e62a5435c84770efe2a14075843d085a0b3a075c0ed152a11dc0d78a9d0a5229f40758b2f09aa2a040c086a10dba1654544899d020e13bc493831303c6256444d854111d2088c3af4181952a2cbc26a8a810dc625e415686ed07aa0f4c4a489e10e02296415389870bea176c5448b53167a15dc18882b3037903ae076852914fa03b454a847712f20ab40d78a9d0dda02941ea83d307b22a242e886dd0bd22cf44a489e116a62964188826d106a228c87b8181124e03ac18c82d90362192489a87d9140601b4138865d212e04ca0c0c47712f217a45a9826d01da2a5418886e3079e01bc49e81fd133a06c45c286870d5903ce07680a508ee164c0798a910f062a1427184d709e213b453e8a81124e29e41ec8481020a2a242f685d314fe273c54684bf061e07544288e9f21ee16fc33b919c81e702942f285f101e60604544459381da11dc24a8a850f062a442f88a7901da029421e842d0bca2a241ec8a7d09c614ea0c0c18114f915ee2f28a89014a13ac53e83d909e629e224ac4e30b250e46481878311e90cd659f878316190a0e21e842d0a6907161cf90ec835f03b423b8747035e0a0c5d283350ed22a5424a84770ed20ea41c88399149a00a400a802707860f141b4831d063e26044f781c5128603d40da80d91dc50e4623b876914da0ea446e8a4d069a0e4436282a50e061b941e983d10c8e287c1cd82dd11122ca417282ff063a0c7c2bd826913de250c3fb864503aa22e43ab89ed0a8204142668aec8c8f11dc3b48625844a29b22bdc2ff063a0af40da89ee892b06bc0768477066a1da454a874705062e940978029002a0d9c536849506e244941e1836d052a1b741c781c91c11125618a84770ed226041d483c511ba0e7401089b7030e250a1d4c299120d0d9e18a839906ce0f0219ac477035e1d1c1418ba501da2a6419a83a906e212541e143a98b2606bc0768a9908ee1d1c1418ba50752125614c890a87531d1c09780ed15320cd436f836d062a0f121b6c43f087a0bd41cc80ac866b06bc5a180ed153211dc3a38283174a29441838335063a177459685e9163a464c44d88e909361a44511433593e60cd456b81af14a211dc3a38283174a128c1b684e113e62c745a183070bfe464c16e88a3144643dc342436d866a2b5c0d78b4314a21afc18382a508ee1d1c1418ba5094617442f38b2d16ba075437284e5099e1be44a38af1113604141f788e913da1d342df4335835e2d0c52886bf060e03b454c84770e8e0a0c5d284a3014a0db459686f9113623a41d489f303aa12542f38b5d066a1024465890b0b7e0c7c45e864f144512564f98b43060e1afc37c889d1d0e2c742ff81b909de0b044a343a988ee06bc3a38283174a02942f485f5163a0f645ae436d835e11dc3a38283174a02942e8836c87170bc4172829907890db658e83d90bb62ada19ac1af16861afc41a88a321ee0c1c0da913485071dc43b58b42835f1d1c23b81af05060cd4271836d056e0e2c52880a509ae13b42788af1156e251c1ec8305163a17b42e989f306ee2cb215bc4e3055a0ada1c5c4770ed60a0c19a84e306da029452484d709da13c45748aaf127e09f418285ed0ba627ac592837780de0fbc092436d95ae1dac5674335866a1dac3b68b00866b2ce43bb8b08850717c42f28283163a1d1c052843d002a007421a83d1156e0f6456b83350bb217cc27584d116122cb44f9808f11962bc42ae854307de3aea141c5e5025e06bc3a384770eda0a0c57c84e3056e13c42f28a4109da2aa42718ac7002a007401383d1126e03ec06e85d90be62c4404789e300de2f0474742838be211dc3b687470dca10f400a801d086a0f441418309066a2b0c27584d1126617cc56f855d0bb2277c047810515fa01bc18783ef03aa313c6db8ebb10fa1d3c4054335825e06bc3a384e3056e13c42718a37066a06e41b6433589c6135c55f85e5066a0db62f989d6866b24b40148015003a0f440f7806f0396023c74c83ef0bb22b2a184caa709c62a82141c4770eda04bc0d783210e8e029424783d9154e17642f98aab13a60adc519828309ae2a8a141c1b90606075405283d90d821c0c24082830f4e1f9c15e81f9067e09c41e142b78dd6) (ReplayFast.packedGroup 6 0x18a40de862503a30e7c38e833d06d20afa0dec8b31e6a0d44536417f87aa0f44162410d80ba11dc0d780ad0042028c1cf80ed07aa0f4435c877d155e03ac138810d07820cfc0bf89eb062206f41628b58837b1e641128a4906ce29a20bfc05d08ee06bc05680a301da1ae43be8aaf01d609c4086801d086a0496149869120e6087c572410d87aa0f4418f8b71127e44cc0e981d516b240f459240eb88ee1df402e81af015a028c1cf80ed07860f1419f831516e242dc52440a3968e1df459f4021815a01740d780a5025e008418e8295113e177434883c5168e2cc4513839d07320db437186b903b226fc53a85e906021b7c52a8307127a09b2010c0ad00ba06f401085d101d627bc4f381250d721b8c1cf906111ba0f0c0f482ff063e0c5419f89c31232271c0ec82a50df2226c44e80a31d0e2634402855901b205fc0ad895281d703ac559831111d60a6483083c303d20c5419f8a070f3228ca075c5d1073e1bb409780a5005200740e8831f09b2222483081ed04e20a6417e810d120e1ae427280eb056642344b342b3a18e102447988d3109623ba0e8c5d103a2250c18783a920c20f0c0f48315067e09d650f87991499074635c831104ea074c15990610786074419f83150f322482159c271053244cc46442758d7209d4138828f123a285c0ea913284eb41841e18315067e07a485b89fa83d34184172839f1ba100860de80ad00ba06bc23b8b4716ba27dc0108a5503d2289c1478a65078507a60d781bd08ee02b45ae89f7004229545a383110d7201740e981e9063e09d41e08283867e1e6213ac3110dc60e741cc89bf14ea136457a8835020e318c45341e993ee074c4a581d184e644ca010c1af015a2d1c35c812f00ba10fc21e831506ce1b74444872106da289c4a483c503a60bec13880212266252a0dec12f015a01740d780a508ee06f45a3830116422d744fb86b903a2222451381d303d2295436f84e506da252c1e28271226507a60dc81e904db13944a541e9939601bc3f241d196422d1c4fb831f062a252c52a89cb00de06e445185ff21ee0b743aa8a26837b02b402e81bd03a2005400e805d015a06f418f808f017a0f0c19f81bd062a241c46b88fb260e237a0e8c05d062a0bfc14c828f077622cc46b88db11be27343cc41bd9112418414c890711ae23ec46d86b9036e1922080c0f3014902b602e81af014a0c8405684e302021794276830120c20a640794101815a138c02e83210dd606bc05281010e4e0f04175839f12921b3c2768300820302b4276810082532b444f181bb138d040605684e300ba06bc0528101056e04a41808adb14aa17b42e984d709e227dc5988af512960c0c1bb410180ba02b419f832120c21bac052812f0aea040413684e3037a03cc056805d073e1b3c4109125092906f602e8321015a138c052843d085a007421a88bd016a02bc8b791c30ba614f40f481d104460f6450389d3037a28ca136c015003a147a111ca1313c606f452041d193ae28240de8a368203138c05285ed052603ce47d88eb07b223ba056c05d064206bc23b8029002a007401380ad066a41840798293072103ce02e82830da213ac080832108ee06bc05683350dd60e7c1e0812f0aea0cfc1ea83d103a203cc41085fd207a088c3c1893f13d6286c1828798844724cc1828b9083a310b421e90a683030efc561410189ce0a0a079ca3d0f062922056c05d035e10f421680ad01e6040409440f38642418414c85f111d502b602e8321080a03cc0c085e5025e1bac02e81af014a10fc21e830114aa1b441b380ac8303017421e842d073e41841e08299214e237a079c40500ba0c8444485e5035e0294079848f07b20c04509839f113e0f040e889e281e7101402e8321111217940d780a501e613ac1808a09073e227c1e081d113ad03ce02e8321111204bc37581af030217cc4a480f30e4e247448c81d1867e06f61818798830310142f2812f0dd602941ea86a10da20c043978a8681e70c1402e83211112179409786eb035e17cc4a485d90e4e0cfc0c080f30f32284a0c0c9f720c2049614c88d681e70c14037875301d7074c0ea8a1680bb06bc07680a508ee0f541e98a9d01d628bc02e80f3150a1e0c54885e50bb215ec5448a8d124e0c1409283d914fa1b444f085f314b2273c1a681d5101d0496076805d01e610f42168a790203139c29a40f380ba03b40758a2f09d203b407984d71502138c53e80a507b22a242f68a7f139e13c4181892700de0492079c4e314fa09d4052405d81da03ac51786c5054a06bc54e847707a60f444bc8a950efe0c1c54280f311aa29641a6805d150202fc26684d9133a133c179892714fa1d9488e84bb0cba2cf43fb87350ff9017623b80ed035e2a740758a2f0d8a25e454a83070efe2a1407988d514b20d34382818102022e142d1865d026a1ff41c6805d0ff104060c080ed152a11dc0d78a9d01d628bc3628979060e1dfc54280f311aa29641a68101165e02944ce84e514fa0f6454485d1167a0fbc425869b0df1060623b80ed035e2a740758a2f0d8a2a54183877f150a03cc46a8a59069a040459780a5124e36f453e8a2f07a214a4255896306fa03648fa8faa8203135454084ef09c2249c53e80dd0d2e12ea079c0ed08ee2a543bf8a8501d628bc18386c5054a06bc54e85410aae1564540899d020e)))) (q (q (ReplayFast.packedGroup 6 0x241c1a6829516cd0d3623b82870eea243a133c9070d8e0a1c06c805d0df2227474388f123620d5c133852f12d901be23b80d900de01744738903069a1e2c829890711a613c40c688c8869b11dc03788e712061de44874335855a1b6435a42e18f1a11da06cc0d908ed07fe1ea83cf0c6a16ca06cc06f03fe239c06c88f6856f14ac5428a950f122a420ffc05d0d9a07fc47b415382a6125c54242958db2237a143c06f11cd07fe03788e700ba1dec0f5c201121d03663c6890680df017403783c306d6238c06c81eb078a0e6c11288da83d70dcc174831d094a07a690a820481b301bc17082eb078901be02e812f03fe1b5c5b3890f066a10d415b8295025e01740ff86d716ce01bc23b801503d20f5401483d3004e1dcc48386eb0bca13ac26886430d6a07ac8c6812901ea232414388df119a03647d1433580de23da182c3050eee1dc4582430593062c0215bc30500de11dc15b88f6860b04bc02e81ff0dae2d9c48743038d9a2d9a037c06f11de149c02e42cf887e10b41ea8023086a2dfa15bc77712050a3e3bb847683ff01bc47741fd8dae2d9a0f4c05d00de14cc47741b9938214bc23a4101a11a220a044c7710f122c32037c10100ba0f54014801507a60074013847700de1bb438881e9011223d40dc8903025e1e2435a86cd120d06e6322805d0e221bb41ea83d3025e196435a88ff0daa1b3436c88fb120e237c2b28e131ed9022602e806f20a6234c89888f3020e0e7c88a85410e221bb408083d507a604bc35a86cd1bd6241a037c0a508ee04040f7848f087e10d41e8890f056e23dc0dc89030ee2241c278808909da135c46480f311d623cc03785d30cc223fc52388ec8373123c15b88f7014a040402e83d5079e0b0c483831103721b5431a85b30bce17440d888eb11fe07fc0ea889b114623a487b81fd081201bc2df88c90c9e0c7c44488da8373123c15b88f7014a23ec07981b911b60a3c24d85db11fd0a3e0dc88db091e0b0c483810111f621f43f386848373123c161890702021af40f7805d051e0e6c445906311be06e446482c121624a32161c0a50bca13b407942b7814a11dc3b98777120e240c2f285f101e50a1e15b82c28203123c02e88d7020207a44878287120611dc0528771120e17dc2f680f2850f17a405285f501e5040646b81010bba2d8a080c8d7091e2e74080831d0789040621f8435052a0a1c33285d70bc6040215bc5410a860adc47942c580c23c7a0dcc8d711be06e447d42c38a8e234a15ec3d507a60ab416141e187aa0f440f042b787a60f4408984cc81db03b40108a98835f00840d78b4a811b18a43138b1c8113005400e808901190ace2a28af4855706c45dd41878a22061a141c441221d054e2b4815284eb1b3c410426d80621f8a133c6bd17bd098e36585c484470c1425d420f8dbe27c2086c7790219078e18981e283ff1af441a41ed8ae6083a0b5c26302d501a60348ffc83d30e7c54540218e4600820e8c2f524e107169668e88818b0aac06241bd8a2248320dac60717cd061e3578814824b4b344f2410d8cda2bba075c4551fd102b622f86108147053c4d0405d9216008602e8477015a008456c80eb0532028a075c05d08ee02b40108ad90946227c830831507860cfc17f82e5073e3744075827513dd03ae3bf8b90814700a400a801d004e241c3bf88f48043008427780a300ba06bc07581b5129604341e1812506d2061c4c44125835e017407581b51296028c08680a514ea061c4c481bd0736222409282e500c2099a0dec225144d06d602e80a3015a00840da81e9078607440de8a6d044a287a0dec05d015a008405181b503d2418418a889f05fe1ae402e83c3067e008405185db0bce1be41c782231136227434788e91d0e19140de89e703fe270a0decad10aca0af452241b5913e09c414c828f120e235c46d85e70d7212740db88fa81d7028c056805d01d606d41cf889f057e44940de8299120e235c46f835f216d06f615f815b078506d601080a3015a01740d78b47137e04341ce83c3078a0cfc18e831513ee29542f3896f03722c820bfd30d00c103ae051805d035e03ac4df839d021a23745c6412580ba0f1417483c3025e10fc21e842d07a60da4390847f0c81043614c890e81d7028c02e80eb073e071446e81e911822644112899881d70a64469868b22dd028e01080ad00ba06bc23b801d01460e7c26a810d0dc61df457480eb04e204945248367224a29a456e82a709de24fc1898105030e26cc8b785590c8a044404c8d1d04c20a4c5ac89eb03a64312092c10d004211dc3be812509de24fa092c10d004211dc0d780ad01461df402e839f02fe0f0419f8739024905fe086802108ee1df402e831f062a24fc5248f6d113a3a1c1af812591421632086c477015a04345ac8b35035e028c02e843f085a06f2086c0ad00ba04341468906821b02b459a8477021a01b405e84dc821b02b402e8477035e028c1cf83c5062a293436283d107aa40f459480ed063a2db40ea82ff07860cfc0da8924804302b402e81af08ee0f541e8802101460e7c0868125078a0c740bf82c5143d05fe056805d08ee06bc051839f078a0c5452680ed063a2db417f8283078504960568021021a017423b801d086a05fc4f7831d024905fe0568021021a2cd423b81af0146017421f842d03de05fc5ac81bd8c7e) (ReplayFast.packedGroup 6 0x4bc23b805d02c60a6411f80611236020a079c2e900d5020e06e847702c606bc1ea83d3010501be06e806f0442062a037c06f01ba10fc21a80f30c060624558866681df017423b80ef01130c145a38089167d020e7f883c280df01bc13180830a4e078402e408381ba0884041818b82c611da041c22104c601bc36b83d507a604bc35a871701ba017421e8435004e099c269853301060c7c2ae81490c06062c14c8889058d099e110826307aa0f4c09780dd00ba10f400a801d086a0f4404784fd1fe22514179839d0ac61332110c06f0a4e098a0f0c6ef05ae1aaa083c107161a0acc4df4107820e26ac2a189a6820f151c2a68ade80df03740d7847703c2041c09780dd060201bc06f805d07aa0f443ba89fd05320e2c079868f0b9e0f0c2ff822100d61292131c0dd035d078606f810701ba0c04037805d03c227f414c868703b507863ba84768313180c0f085f8820f01bc06f80dd06020a9413e40dd820e03740c4860300ba03b4131839f05260f12131c0ed063a180a0fec1fd0812101c76041fd9d7a103480a418983fa149c23b8189020e037406f827d0f1601ba0fec28f0311077615b847683131bb43888225020e037406f81dd031229041ec8a370a4e07f423b422587aa0f4c19a41fd94921e2451e41dd820e01bc09781fc83131c4408380dd01be04bc0fe827d13fa0e7c23b8789030244bc02e82b509f64644831833f052604a44b7410781d203740c4822501da01741cf802116860c1c1318a71020e25141a481dc820f00841cf82b5087e10b419f863f04ce2a1c2ca81071375099e1e786ad242a085c10983c4820f0c1c21f83d50a82155c578810712de25640d88ad70db615f2131c02107aa0f4c38e89e111aa2da489786db0a8226ec57887a115ad089606e81bb95b211da0c4c02114a203b41cf86ed057a1c7453880dd07aa0f4423b8189207a08945ac4189862a01741e282930c01037602e812f03120a6401080dd050e2d0c13181bb14a1098e02e8299073e418c010812f050e251c1ea83d30d7e3db444e8e8703d6278436d8ad711660cfc11141eb8042273444f81dda16e27ca06ec1890042017414c839f20c603744a38b43163a0c4c4e586bb113a3a1c0ee8a51234a0cfc1e141dd80ba0a640ddc31520c1037602e818905320e7c831812f01be2d9c0fe86b70db201bc94a82c303760f6414a82671eda0c4c06e83490f5106ee51b8ac703760d244b74189825e037c0f580ed16ce07f4143905303ba01bc4fe82630a5e06244b4426381be0b7418686b707b2099c37c889d1d0e098c14f42dd8db20b841ec82dd146d0b8613382dd86ae0a7e297829e858729741ec8a62853f25a41ec897483d704bc0f5828701d907ae14780df025e2a241ec81eb14f90a3e09780df08ee15845b381fd0daa0dec1ec8ac30f1a2b4a143c6d516cd07ae0fe80ec837304bc14740df825e06e406f81eb050e0a3e18180ec850f037c0dc8a79154e0b8455941eb94f22a9c55d877b08ed06e606f829f037207ac1cf9063025e2d9c36b86cd09fd07ae0dc829f01be2a9c55d81eb025e11dc3b98ab30dd617cc2f2828706e60f0a143c029002a072c1e184a5040907ae55d80df154e0a3c55741b9853e01741468a07252a0a1a06fc0df155e06e455981eb15760a963b8847683d7037c55781eb03720a9455942a78e0a0e1c3fc42a580ba11dc3c58a7905260c7483041b983722aec0108201156d06e60f585e115561b9c19280df155e01740108ab709e224ac23b85ed09ae1de45548aa314f204141498ab103720f145038a33070a076424d82a50de907ae0f5829f80422ada0f5c1eb1566037c557805d08ee080455d877914f20c8445e8323140e0a1e1128a5a84031b34100427f81ba38ba0f5c0df0de6180c06f8aaf08ee00843b88ab7157603a636a820081bf03a44e981eb15660c440108ab701be2aa435d86f9114643dc55989d315521a1450382dd0bfd07ae4e9805d025e15a41ea801507a6007437584f10bca135c1848021011e2aa455186c7156e120436686b50e2e296c0798a7903d60a441128a0683d7008455b86eb025e0f541e986cd0d6a1c5c52d81eb094a09fc1a18f1c83d7008455b86eb025e0f541e986cd0d6a1c5c52d82a70e021794554868f0c8a17641a740f380ba03be14c80bc81d303a42f98ab281d3177402e8297025e008455b80df155203a453c831d07862d8c1e2868f05ea1292074c6bb00422adc23b812f061a1dd437c8abb113a2d9c74386d914e628ca06fc05d025e1b5431a847716ce2aec3ba8a7901b30a640ed406f81d22b4a02ec06f01b203cc06f88ef025e017436b8b67050e03bc23b40f389c60b0a074cab307b22c6206fc48f014a037c06c81eb09e203a407941eb81be036414f84d703d603a42478287014a11dc47d830107b21dd455941eb81b201741e983d10e221e92074c28708ee03a402e86d503d50a7e06f848f00de036416184fa852b24ac1ec893681bf0a1c06c84ed09aa13bc06f830b061a250a06fc05d01be0a5436a88fa852b0a1c0378477052a1dd42f38b18852b01bc097805d16ce179c59042678daa1b6452040df81b20174133829501be03742978912852b099c06c805d052a250c06d852f13010a5614384770eea0a54097805d12420a7c4a5429581b2017406d852f1199099e097805d04ce)) (q (ReplayFast.packedGroup 6 0x5427080f713820124014847709da2c6c04385e70bea0722043c6d9055a0f541e982db05b20ba47f840238a5e020c27780490046021c05d871709c225a44ad896312261b2c06e82231d0e227427689810382427205dc47702fe020c013801501ea138407e80870e2e1c0435080230ad201241e88181017613b409280df01d23e9445f8f690e6e0182074c05d052e0de490a81ff01d106065b083791e6105fe04184e1010e1c5c011804909da11dc09283b7152a28bc52c89270d7a0c1c1a587ff0445037e06f8a95145e296449386bd06960cbc8d0822281bf037c53d817f0eea06344a5417f949a29b436587cb23420cba05dc4ed1635021e0418015004e021c27780f509c202ec07e80411c5d02ee013801501ea25a44ad8913008209fa043c0bb00460124041808708ee070458d84ef09c22d942fa85e701fa0de4074412595b62b4c3ba8a7c81d300a400a81cb16c204a47d040bb855e02ec1ea83d3067a0cec17a8ff0817710f4911802702921c5c043805d028a058401185690092020c23b8b1b017603a405c817f215503a634f86ef0092017421f843507a20a4414b866b242a07fc0948e431c7a390445f80931c4d02ee21e922307aa0f4c7f8843d11f9021e37586cd1291008e21e802700464a540a44023825e020c043874300ba007421a83c3051a008c057808d884602d2011c43f085a0f540118435202e0ba4589408780ba15a40248083087e0f5400e843507a2076c14c8293051a485433381370252021c057839d09da17ec2e782f71719021e1e880ba809301740148015003a10d41e886ed0e22089404680490ad2414c043852f025e0afc14381db039a0a4c1468129015e02ee7898f111d9e3bdc0b288be810f012482986ed0e2208940138087067e2d844e2852f1505021e02487110dda089404380bb057e060205dc52f0091021e23b808d0e22049437682250e8a3cd479886d5116a19ec58a8b35149216244b74049810601242fb805d010e049404680bb0526077205dca5f00b90126074808d024a22d40c480bb00ba11dc15b8049078502ee092808d116a1bb43888225242a04dc094823501763cc20c4c08d219104de1ea83cf250902ee3768711044a485471b82871e7219ec05d41258dda1c44112808300ba04bc2fa85e70be2447c4a4847702521adc09b80e911662f8409283390311049609289d913fe19245364189947a277c85b8b04826f1bb409783d507a63fc409b41818cae0de209bc6ed0e22089404185f50bce04a490a808d00ba22cc29781e90532234478641258d52273a074c6ed025e2e2a06fc0dd12b60d1451540dd86ae0d044af40bb966a292405d896e811b020c21f842d011a17bc2fa863c811b03a404640bb961e2c52046c6ed0e22089409486ed0e22089418b843f085a0f5401184351626010471f408380de037c02e843f085a005400e83d10176008404180dd035e03b4486839f06420a4c14c83c1011e18fc59c837103fa09d404640dd810602ec037805d002a007421a80dd064222f41ba9017078602bc149808f016903760c481250176037429980ba824b02ec03785e5040211dc297815281bb14bc06e4083826e04940378327017610fc2168083025e0dd416783c0826f01bc2758477017603b436684f1025e2d9c06e85e502a5049605d8181026e0624092413780de13ac01086eb01be0f541e9812f03ca1ad413a86cd026d06260dc806e830301bc27580210176037c35886a1024a2d9c076813703ca09d2092c06f09e213ac05d81af223609d406ec1af08ee037c02e830103021ddc3bd827d13fa0dd45f040bb825e01bc06e86cd0dd60f541e986b50e7601bc06e86cd16ce062405d805d087e0f5421a83d1024a0c841e188bd05320a4c1e0866704ea0bc48f34125804e10f406e806f0dd61b341ea83d30d6a1c5c0a48b6708ee02ec06f8015003a062c0a9812509e2138c07a80fd03c2079c2f6808e83cf0f444d48407081a3a3a0f0c0df13fa09f43bc8300831703740c48027087a01bc37586cd07aa0f4c35a8717029202ec06f85f30bca107c01480150396009c1e88f31080e10347ec8eaf1f923dec3d1814f1f550626097806f11c20372092c97d12c61de44c440dd80de1bac02e80dd035e03b41cf8321121a04bc14c85750781037605d806f01be0f541e98021035e03b41cf8321078209d41c081370da2278205dc06f00ba0f541e9831b0da6008405d81af01da278445e89d514e102ee03782ad0dd60f5400a83d3004e02ec7f881e7041e03da05dc06f087a10b42758536810719042f2863e80df01bc06e805d07aa0f3c00e843508ee06bc36a8083163604bc092829315620c741e283c305ea0e7425280af017608642d9412581ba020c097806f08ee017458d81af087e10d41e892cd03120f0c1468f9f041204920c4c6d507aa0f3c014801506e61294593408380de03740d786350106076c02e408381ba06bc041852f004e01bc31a86d503fe17a40c489610e2e438c23b80df00ba0f4414c868b173e07040f081fd031626a4203840d00063afa0f0c015003a023c7cb903e838326244c0877512c5062e05a805c831306bc2978527025e01741ea83c907a6009c1e88ff105f60ba417a82f903b61a2c0a08b9f038215cc87188191c1a387470a8dd324aa4c82041c06f01ba06bc36a863503fe) (q (ReplayFast.packedGroup 6 0x2ae0f282b7080e00dc0558edf1db646d48fe8839107e20dc41d88410b16161440e888710b21f741ee856d1b96371c0d98ee081570adc01b840703ca0b3c05580131e4a37946f08f290ada46d48fe8839107e20dc41d88410b16161440e888710b21f741ee8f2b036719d43a583cd0c262cac64a80ad147e140c2dc886b111e093c42188af093201543cd811f076a06843ca81550e6502ae01b840708a20f3411b80931e4a37946f08e75236a47f40268839106e20ec2c585851e56207441287af24122fbc3e181b301550b3e11582b6858f223c4578732846f3a0c7ad856d04cd079615b81e5046e3b74161d1c11da908de2b9850f08da248c04a8041057a3d7c7a080930892129c20e8be91e4e0f942cc8237002242d479a41e5880e01042b981e505863b7476f84231dc215c433a8bb71f7a35c2161c09508da0af413741e58082079404a846d057a0b0614a8f5e857b15cc28782b59246113415a41e58a823b7c73681e501d63b8215bc0411e2e3c6476780931e160adc78a8f17057a0afe8e08f0e857b15b433c8dd91bba1144203897f047e20e441f88371ce620744438833057a3b8c01a915323fe124c248860f0d323c6a15ecf7d1dee25cc78d42b7812a11346ef850f08da0ad60a98187889a098c0c342b38cbe1f0a157c67f24e50ab611a8f32810700c40418d10810303ec30384510ce2101c8e4883f110e4a7c119803105520202155c03500a6101c877811d0f5a1eac45589f5103a310c8a941fd8112162c20380531a6a0794979914b14a61eac40d90ef23e22fbc08d818f03f9078601a80fb080e014c87781e101b10a961e18ba6851f08c47994089806e101c044828e853f101c0298d35006e22fc979802302d220e441b881d20a220941ee83df151e45ec2c2829783b2220c75c85ba852b024c030428f88a2101c01b91fe83bb077479583b31e390a1e875853484ff15c42b68f9084fb2d5c33c8f8684eb15c42b6902c84cf00bc026840b08a2193401192f3023a20e441b883b03ca207441287af23fa2fbc42b87c284c71cf468a4187830e2d2211fc04d0816114401892f30046193441c8837023a20744128bef07be4a4c1f942258cf63c6a106c67b1dc1045618a82d2819b4194821820d0992033408a422388a2101c6f342218dce1ba41f8420f823a370a104c615100d0806203804d006219348f78075143a0f7a0ffc82d031e01f20fed0bb1f861eec0fbc8292275020602991c90ce220dc88b9051010242ea0f5c42303d20114029926f1d9507a641c8837103a20941ef8a3107e9079e08e888083cb00c4026840708a220e441b883b103a20943d78bef07be1f0c8f890ef0b164b020f0ca530f5507761d88b50839b1a047a241cb823a19320e4c681202107063408ee083773b3c0298d35168211ac78a4015802a0bba0dcc0151bb506be00a8daa832f005421040f9802a03e20c5c0152479062600a8f9c8303005459b417f802a30720b1c0150e25054e00a84468283146c97b8488826f185c57041298432049405c8d20824b016494b4107802a1a1c2268dab088631a207ec67901f903ee22b80fa81cf481407381408203426486c91c881fb091c88b40fb916243644bf40f795820f7a07ac6ef255103be2b98be281db266c261855c81031d9c0ec840b1a220204187895481d3114420583cd112a1d9c8ff84251a2220e441b883b0aee161c2b28ab5104a1ebc43a887b09061f0c136886b10a6041496540df88de1bf437f81d101bb409440b40d988a2102c8ff842522961d9c68885770d8e20ec0ea87af21ea0c3c13640ab815602b410a40bb8b4a2bea052d1ff24f61092044c3df14a6206a041c4510816452c8ff84250ece20dc41d86c70aee075441287af0b1e4884916826d10d20414080407f808e115c41b883b20a21ebc04e809b209a3a84126824902062882037c6db1369017686c8dc080931134751874324ad00a600a871b18a21d8a013c40b1d2d00762288be3209d00560528015003a03b2011c45125e6434c1fa4021806201fa00ec021003a00540118b4309ce020a011c01d09521bcc00a843d004610b429d8a2914a2009c1ea83d308ee128c4f081ea804f1bcc0138023803a138c270806e803b0eb400a801d073e00a40248023078a0f0c23b8021062a0c745b6833f172d009e00a81ba8047012400a805d05260a34013802100462d0a024c015003a008448692b7009213cc041404980ba009c14989f305560a345118ad7087a10b44a3830f10c61f8474382c114a20dc429e4029803a005402e8299004200a42f285f1032d00a60108015087e10b40378b430bea179c320868f0cba008a013c05d087e10b414c863e804727cc56b8a2305561af4324401d835e005604180490046005405d8476802b036402e8375003a2f8400a401d81b20dd48ca805c802b03641ba83c3025e03641ba805d004601240418405087a10b40148015003a10d4013828d252a11dc04486eb0d9a0c8426d84e709e6108c2f590170aba44440e481f7029602bc08380dd1d3a3dd407d8fbf20e23e8a06ec1b1026e463409440d981b2008c0248083087a10b423b90f10111036604185f101ba008c024805d08ee03640b140dd81ba020c011804908ee058c21180ee81bb04bc47040bb82a617c40b140879eaa024c7a340238046009c297808309de) (ReplayFast.packedGroup 6 0x55e0dd8015045e0b12065c0cb243a055c25a41bb802a007c0d88edd059e3d0400981bb047e15c40f541c19a6a3d6200ec50f0ae600720d7ce7f109239c20cbc0d51cf1005600f844d0c2e005404c85a515d64b8c05c81dd078623940cb82c90cda18e40d7856d02da2eac45f852704fa2c2c0e641af9e4a1a0416e40158c2e113400f85a515d60b243368639002a07047684015889a1694575861725c60f0c0ee8041012a11bc0d78197002a148c182830b0ada319a164c01f089a1694575861725c60f0c0ee804107da0c0c1648305060e0c242b68167061606743ed883d08fa102c09282e086170c1c30b85a525c605446f78b16859302e41644309803e185c2d292e3089a2bac02083050ada0c1c184847d25e610145088df7162d0c260b3883910821f443ee90871dca265c7734307889a06bc28a8dd7162d0c167068b16860711342878197035e02e434389008603024c16d42098a0a0822162c2c51da10b3e1678f4085f3123c25591511de504060808e6c804f0fb401342f7a17e007a17ac605003e169487080411e8a094433a8eb10e96061c79f40d9803e06c476a8ee1006219d406c41b39cf203ec73a40a58c4606cc0528f6285e300448bf42e9910e09f41748f4483e7186c0f942ef8c264992174c6130d310b8620285af1d2d0b760cb8f5c85370eb414d42db9d06004c76f42d993a23c7a16bc40b0f561ebc52992d085a719ec7ae4033818600ca10ec32b028d082e236820b043a0372167c0611db90b2e28885348587470474042c18cf61c520ebc5b50cc103de0b2895d0f721f4446785090a161eec414853f0dce414441b91c9103a00d41ef8ac50b06075c07b427b8c3a144a0eac1dd07863382052c681014900ce0199094820b206c41291ef0062013441187b500ea07548ae84510f86041413d8a5310ed0afe1178e8c846f08ac7f1421788d608da0f9c51902a5029601887671a2207cc052408982f63d7c7a08f2701f63b72035c01f0082169403580891cea08b473b406b8e86476c971815d240a0b2c1c18411042e01aa044c01f0b4a02f40d8808883eb0f0c0ee8ba68113010425583c303ba2ea44728bad0d8e022415b8573175615c47b18ee11e5603ec7a2408984ea07d413e80891e4907d62058ba70cf22ec42f885db0bea2ecc5d78b810b6e07d48c7858e84eb06cc13a823e857b11b450641c98cf2072215bc46d05790ace3768019145a1d741d292871e0502462118091176e13c42ff42a58846313214fc03500a634d4228911708f210948ff8249106e310c2c19051104a008c2dd8d2924da45ea074c03101d1099e5169064846f146430f8152844b19c404080d51dd107f677e80811ce1039e10980e683cb3d0c11f8e8282f70b047a040ab81560182083c03123f90296018840b08a234440ea80a4811315b411f403785f60bd40bd8566805f05843a38554803f022400f8037046600ba03cca971daa2b9c33d8f44805f08940fe401f806e01040f2807908a2010400f8e151e823b7422484a713a210747d98be91d020f9477885990b4e102c0178011023a2b246e181611eb215cc8f590b5112d007e161801f0d0e185c8e08f451e7e15c40b692db0f7a1f6c0838e79046e400c7964237876606740a881551dfa3df4774410780a6102c69a401f832e11348e08f45003e15fa03cc46f012a11440838e151e82112425389d1083a3ecc5f48e8107ca3bc42cc85a7081601340088079140a1eac89488250566266a083c46f020d079615f8f16806f00dc0f2857122e9079631184070c8a4bcc41c8837103a20948f081e51d9e014c69a88bf22f63c540b084b70a1e11ac2b9855e83cb4bcc41d87af106e209441c881d04de018473980ab84e2080201bc407008202ac01b81e50ae215b47ae850f08d607ac770843b07be160457d8f6083233f0c0c841eb812a065c7b041e5808202ac01b84070c8a1144979829f04ce20e440e83df0b02079411b8edd089a185c34384230c723b843a18ed307660a3c10f860303d63edc15c81b719990a3e05c82a4846f11bc13781078c2e1a1c8a3810683cb3a047368db3020d06ee7408e6d012a065a055c4071e2e377c30b86871e3615c49798837020e06ea044c08901560794338823303f9088e41f80ea83fb3c3c22489d11f6639cc06a8ee283cb3d0c22489d11f663a0c7798a4b01a902ae20380ab0202079478c40ab8c4602ac14a81e784663b3a055cf191496088a044c089015607f411b8f171e8211244e88fb31d023bc4205802f03cd08de04481fd0156010415f822b04fa08dc8e08f3f25b61efc44391c10c2609447a28675147d08de8e08df70d1a061c80187c483fb06cc7af4089811202aa0f4cef912523b92046cf0712523bca044c053080e34d40468f5f1e2e3d640fe80fb011215cc7408f270846087c7b08571036e339a046c053080e34d40468f151eb603ec0448f250b02485c147408d811a0794044858101f607f401b84070132114411b82b70d1a485c10f81e925be489a0f4c053084607a215bc0b90ae6108c7958571176d08de73a92172549079614f85711ec5023620380991e3203ec2b98f0b1e361a342b88675178a02346b840ab8156079415b82cf1ebe3b747a08f59012627442b68f271d02102c11b42cf858606cc049822b04fb470478f4237809a09f20d9d1c11e85))))) (q (q (q (ReplayFast.packedGroup 6 0x12442c085831dc21d2c51f86510496093c10485b510d617f404885ff0f360a64278811f076a2fd202bc023079a005476d8ed5080e46d441b800f1dbe00ac303927f1d9a20ec3d78839103a007c0318ecb007e3df40648159039900ae0158271001e008c76f8edd003e03648fd8e6c8057003c0118ed51dba005476d84070ada010400f81b107da08fc7368ed11dc20edc2118079051d008e00a802300ae003c7a180930055015e311800f003e06c4203829500c23d6c180856d015646d2011c015001e05ec0118f431e7e024c0078f431e3e19e47a282e90445008e007817b002a007c0d88023012609d41804023880e003c0bd801f0362114493492f3047e20fc420888710b21f74011806b01de015c33a8e8280af39d473f85a524d2113403a8245089e28fc39186050c81008e020801f0b4a101c00781b107da00ec10c842300b2023c03c81dd078607546a384f109ca17fc6a58d430b6a0c4435e86f90046228c02b847280f3108c2d2821905a211343a1819925c6042490c89c9059a186c30c803d1222173c246853509ae17fa03ad2691e520be47ad8f631d060edc01d8219024a108c02c8ef3011e479408b8f07034200740aa8f36803b11348f94015802a1504007801f08a215cc00e8ed51dbe101c33891c9107220dc41d881d104a1ebc03c80851d9612ac03a8423252e04b402280fe810b007c1098271001e3b7c20391c9107e21643388dc71b9606c4228803522a2035416491ff09261244736858308463b842b88bb719ce0a440fd8d010fbe02c4315888f0e921e4203cc00f1dbe101c8e4883b0f5e20dc4128839103a19c400f84510172018c7658daf00eb39b40188bef0f8647c48ff86c72219018e05c800f1dbe101c338862301aa39b42118126803b15cc00a86230a1e003c020801f08a211b4491801d1e8619c404982c500ea12ac09280271cf202f48e4883f106e221c41287c3096e43442ae8747144a0904839801900c625048124075801e3d0c04986710ae6188c00f8ee901aa39e401d821908460164047884702621a3c7a28571076e355483188bd02f10076311800f052a01841808a4b001e385c70d80e8802b003c020801f036200547708dcd1dba3b542b8844d0b4a061c203823f25c62b5473681dd08460a3a00ac5730a1e02540bd846d0569003e17b80150082007c22883cd07da00740078407004e3d0479f8079043200ec79f8df71e8205ac02c812520ca3ba4132860d02e619a2007c01d002a003c02981c11a6a3cfc03a80851dde0b4c00f845108f208d441c8f33103a039a042c0531a6a1914169829e80eb014c69a8084801f0074020801f08a2033400780751daa37dc79f846f002625dc8da860d1cf220dc41d804d104a03843d78aa51dfa43bc2da8ee9123e032c218818880eb033400e801500ea19ec06f80150c8a007c0d892691dc23a1497980ab907220dc41d881d104a1ebc05540efa4d23a1477a80310395037e1378ee080eb1144066847910761ebc41b88251072207400f800f04e2007400a8645036249a4100807501ce04fc13782b080eb0074934801f001e084c3458271019a114423c8837104a088441d87af1072207400a8645003e06c41e6820100ea09bc2118dc71db63b2c6748209156a00d48a881fb0a0647f424987df0b06223a03ac479107239fc7378dad006a454410491fd092612442c1888f0fbe226c0fd8cef19d213bc2768beb03c633c2007c0cd003a0054162800f00560332007c0150c8a01840ed8edb0cfe3b841db800f1d96114423c883b0f5e20dc4128839103a007c6d78e6d009a00c408387670f862fbc03a8587081d003e00f803501aa47f47368423108e2dac2c08219174e016c0078fb0819b007400a801f03623b741678f411eb2004c2b6823f1d01007600a8041003e143c23580df003a102c20380271e8237d46f882190ae60334138868b1e8a19ec00f81b108a20b042b8883f106e33bc42c905103f62a3c85d8d290fbe0934124838902c227b42b183110e8e1e5a066c219007637dc04c846b01723c7c1528b6b0eba224c1d3855d09be3d14121810a803b037c235850f002a007c07780cd003a19fc33d8f2b1e8a10ec073827c819b005423580df01de143c2a086450082007c0ab801d0cda19ec77a8f451c4a387c155803501ee10ec4bb82131d0a0f7c7848573084600ec2c086030bfa1bf437f85b50b9214fc41587c1217605842b18893056603320abc01508d6037c07782af003b11ac00e80de81df143c7a08f610ae24bcc077883681bf010400f80df080e009c76a8df702d600ec10c805924c2419206fc1bb02ae065c06f8ed5041a007c22884791072207407382b1846a3b4a073c15d01cd037e00f80df008207ac00a827d846a301a06fc2610026007c00a804108a211e434581eb027e29dc00f816b05621bac06f419782ae06ec16e81570376065c336867b1e8a007c109816b002611ac287804108a23bd401a8e85009a43bc08e87ab1156193441285810ad22a943e190e10b6a12dc2fd92bb0abd065e0ab801304fa06ec2288479106e209411082e1032e3ba2170c0130c8a0b8406a813e85c3373c0748e6e84fb055c0dd827d05bb3b2c3458573041a0b2606a8e6d084635c42b88ee084fb010400f81eb84c211ac345816b04260a741dd83b901ea03720e6c7511cd9) (ReplayFast.packedGroup 6 0x6320cac44d0e9615ac00b81df08a611ec41f885903c23b4c1d987950e4618fc901819483c31d2c0b681e903c20ecc6f441b9889a005c3a190032406077c0cac60508a6003c23d8bd1107e02d444386550ca216d412881951dad0236229856b1dbe11ec573816d107221040228001008e20743ee8e8303c63cdc1d98073033e05340aa8151022e3bcc0468f0700722a4c31792eb019203960dc8d9101c9078e70e83cb2006078c09f860502b608520eacf1f002e3d0c0c281d5012607f6229856b040e3cea0eac0171e8606143a584530ad63b540b681d51e5a0ecc0e281e1223245bc65941e1998602046b241d5a00618141288d1b1209061600b86751e863ca433a8041030a02c604c84530ad6005c16d8031081a462408381fd1082160479b87dd076602c478392eb1de604749294185802e15ac33a844d0082387476f800f02da3d345fd8e830836087c0ea8185258e3cdc77983b302aa06743ea88ad03c23c1a10acef324923c1a106c3c303ba35520c6cd9b038a1d9458391190ebe262c1d983af075634ec38080e71976059c0c687f9001e2ff440884df09d6213c6c6884b1b0d081e23d808f88d201943a584530ad620dc0478c65106609042da89652286100a100c3db08d207fe07c810e83fb003c0098095002e1d0c90092030b02041c8fe8ebf1b8a10140328a6b01f107d622687432402056c0de80f883d3114c2b5847b106e20cc828800f0e962b9c0b68d2900a2330c8ac85530aaa18bc80b82550a061ba425f8d6510aa0ed440541e582da28020f1d20121ca166a0f0c3db0366168423f8b49133d06ce2fe86030b861bf40c086b50e6e06ca0eac74320064804901861b08fe131449d41d181722f12047c46900ca19d42b5845f0e9620fc41b8c65110e20cc2da8a3f0806109c04741cf845a3cda0e6c26b1729072e48b8aac838b366c88c8d5483773eec432913c81ff35741ec8d4e81ab22a406a80ff0f1a1dec6d340ff81aa22a46b287731ac1036620b80d901fd051e26283fa81f705140a3836f01f506d66bd8d7f0ed235f20d9c42b169d0666918929081d31c7c0744107881a041a09fc1cf027d01be378806e832f10341ac40a988d202a20c8c44d04c5063e255929882ff117c245417b8ada0e520bcc6e90429055e0978630828709e41c4413f82ba0fa209bc4170389049e918898e824b1b9c0da40bb882a0f8a00bc0bb002d047e46a83a10cc5046605c8956821b358c63583531a59042e0b68f7081ef365c07b8d9881df1e0c0774105806200d47374101979a2f443b48bce81ff1ec485c82fc81f7004481b40f78ed2366a077c7890f1e359a074c8b322720f1a073c68301ce36743c58d5881cf1e143c1877d1aad00a61d5802881bf05cc13240d98de248ba06ac8a920fe365c3ba8d54819b081c0a18a9b021a1df46b440cb87020dfc18a9092813b011c230904d0f6e0272058d1b522422122055c0471a6902a603286a709aa100a03ac3ab2229018e0228402802f018c03a80171e2101d6031801700ea018c257931a802f171c23387310d0e185c439817f002e422a052c045211502462ad8402811f12dc2a74089a116019c3d890350dfe167a042c35b0151020e02f86fa810318bc80b407982ca3bfa03ac22b1e4101ae98d8f1080c701ac09b806280d7018c30b8689200601aa039c56f247d01ae00785b080c7003c791800f0c2e1a1c801915480af1244249886a805708b476940278e8627a2011c46b03a1007e235855f0ac6130c4d2400f803e42fc007401582c207a2007c023002a02640158027001e472441b9051217625740b081fd12520894080400f80ae00ac0138023002a014c007801f0426018c7a0844d15aa1a3417a4063802a014c0078041003e06c469a8063047e00c40f082d7010615c40ff8073020a046c0c78bef21761b1c0c840639b663a0473f844d030e2b5202bc02b004e008c00a80530366018c040805680c700ac0138015004606cc029800f003e06c4044806b00ae03ec0f08ee480af3c7c7a28571108900ae011801f08a201b401580570422108c031840700ea414441b82c11e8901d600a90990045018e138801500a619c4573800f003e06c422883cd2392497488b883720a220944ae8d2922f614fc242864f097a214442690f7101207ec3868ceb2106334202bc0150056007c0368099017236bc10c842300ae101c11782d880af005404c80b900a6008c3388ae7003e06c422891c901fa2e0c41b8f1f1dca07ec828882522a21f7c85d87d722f500ae00f8023005647ec7a09323002a354c8a5402b802a02640078041003e0fb405c808900f2108c13583c303ba07d45c784070b55008e0078f430056003c7a18023003e06c47b1857103c9008e00780231ebe00ae525800f002a101c8a5883720a242ec4ae8161053e0232011c02323f6007a011c407001e3ca40158f5f00460294741402b801e3ca408c80148047005404c80b9001e010400f83ed00f2108c0fa401585ee008c00a80571cd9005601183cd002a3b6c76a8407236a20dc0078edf0056181c93f8ecd0ce220ec3d78839103a007c8f880d517de045c765848f200d015e00f8023002a3b6c0078edf0056015c10983cd1daa101c8da88370c0e49fc7668671107e221c41d88390ada371c6e5845108463df4765803522a2021402a91ff0926)) (q (ReplayFast.packedGroup 6 0x4bc22484a714ae416c20986a514220044006843704963b6c7658ecf0f9e3b3411e81451da5092e2098a1103aa08cc78a41d583aa474c828883724d211ec6248a4a849319c4573410b8de2042a021c0432382060e9918f5e808709247f98042828b14540ad91e9028a438c1d1818305f6044c7f885790801010e82d80431dba3d7c7ac8f17008e094430992ad233d09268e08f350462473478b42439e56023e0758675011d08fe3a58f2a84773ca40478f24836f19b433d81b6844b003c75f422384a228fa110c0031d0108567828ef10f9e3d62106c047106e20ec42090510f5e1f748ad80710342090414d40b3825e119c20984b10d16171c05988730111081e7c580171f1108068ea820082930944309851b091205240b0832b13ba2412100c467023e105c258411f8d16171c233908b0112006412f811f10e6198c22083ea812309844b2806508de1a2c2e380910cc507fe0138f4483fb003c8dd8f3a83eb11448a441d588a607520f4c00f1e21079622b84531db507362d581cc83c708e476741e1a09207420efd0a51e9d07760078f4c83ab115c7c741b9801e3d3a063c159018d06de04e8f2a815702ac7684137801e3c82085c6ef080104060ad8515036d027604e81371e890276030822f1f2a06e411781d5001e343c0858ec9203e00c420684b3205e090c115809d02023fb2078c03101e1075611780611f2a06e4007822f0216407c2b6805d209240ba0e8c00f1dad06e61179026836f24a469291f71d55065e10c8486818f286469280c70305065665b89b880bb01744dc418d88ce08ea0c2c00f1e75059e8248f62800f059c0034137826e3d820bfce8123a63b720b3c6730a962d1209bc13704723c6a09bcf57001e47347a7410b82163caa087c4170b8e043c2cf411588362f72087c5f903de16040cb410b845e40aa080c1ef026d039625c8e0e810f02f494040818dde1bac2fc406f817646fc23484ac80734704013c0810072009c799822d1e49009e04080391e4a08ac0138f14807302047a88081002e040404b806f1e663cfc7ad8087029a055477780c925d624a40b085810cea115479983b30ae2003c0758f4910821f740cf811701e639fc009803900be18bc07240f3806203ca043c081002e04040378f330ae20ecc7ad800f01d63d2442087dd0342067408b816112523bbc08e8e7f0832004c02f808b0f2501be09787432006480400e80872406186c30c806f0dde4c341fd800f1cbd021e0978086820304bc040801702023ccc79f8f5b02160544781410b8cea115479983b31e06042c08a8edb0026043c73f41158ae2059417680ea821f3834018840d001e10948ff8f49091e16046348b1f021d042e78186751e660ecc0af8c6b021625340098c1502ca3b6a085c6751e660ecc63582d517ca3bbc08e8e7e8203005c0408f3f240216047ad810b0026024c080813f2462397a085c0eb106e3c0c76d905102ca2412080c67508aa041473f80f3881a47fa046c44d0e86400c21782868103020404681850e96040407983c303ba113400b81df021503ce8d9801d09c60fe43a1844d002e077c04380f3019904060468081030a1d2c226801703be04041e181dd0217359433b8f228203117c3a5856f0371021e2268743003a056c801863b037a1b6c5a44081811a05fc0408101012a005c0978e070402021a080c18d1352005c7988f550e960ecc226856f0202024c22f874b031a3cc41d983cb025e15bc00b810b089a077c0b381b703a218144a6863f0a5e31ba085c0951c663f3c2348065082e0ff40ca84c5021d040600b81df1ab6253465e81671e01020604681010216005c0c68f311eaa1d2c1d9844d03be3b640b68115016a2ed40408b7a822b113400b81df1e6247ec7be8f131dda0ae408a862f2616405c6914115996a0454655410b802e06347988f550e9626a4085817d03a311340ef8c190a5e18fc662871f06a232c20e2c4b70b6a1002080c017031a3cc47aa874b076611342b781df1ab6040476c41b99c0e3c0409f91bd1dd906de2838167118d06567198fcf01f2105c219418d8ade06143a5818508be400c2228743240604bc703813f03ea3bb48de8f00830b005c7aa417f811a3cf2080c16d010232f207fc4171a8a13140ff40f7a4623982058c83f106e221c419817e811b023434084530202320c41f888701621d2c17740b18d02320c42087dd106e20cc13883b701620254007844d08a615ac00b8f4d08d203dc0c283c31e6e2ec492380bd1e0e106428a8d451a92054c26b84cf01fe36c431980cc830b02a422680170e8644fc05e84191a8a12dc267924b23d23c1a07bc1c5041a35543a38743236603dc783832102ce0f141ce8cba820302341388681002e0edc058800f03fa3d0a058c56b002e074405c8bb111ba0f0c88c8c410e8604045e88b7509ae15345df408d830a023400b8f290e96063405884530ad6003c23d808f1e4102c676880b903c902360c281d5011a004c04c8195008202c404981b9002e11340ef874b0766359400984530ad611ec5e88839107e023c149828d103a216473d8cf51a162fbc3ca8797020e074c36181b70fb106e6229856b040e3cba0cac4530ad6010400b90032402186c30c8581020e0b6c6d9874b027e39bc8de8911003a39c2046c1d5030a15ac00b808d0e9606e40ca418d8ad6) (q (ReplayFast.packedGroup 6 0x4bc844807f1cda115c03881ed0e8e05847418e8104a224143389077144901fe2268a4f0c32119404b807107b6064437681808013002400a8e77002e01fa004c015011e39dc7388e831cda054419681650011023e0108015001a023c0488e77002e0f2c73881af1cfe3a0428387d30c1a114c2144091801e024473d408f812a003c0108015001a04bc055846d014e057c0568dbb2082023a056d089015702640d0802f87ae00ba053c00f0042005409790890246023a031c5b500c5023e11280031d7900263098251120a1ee43e887e9001204ea03fc2351d0101f674083cb23bd00be34680271d09008673a8015805e0034206801500c2023c006802f002a01847958f270cf601f48ea802080fb003c7bc81f51c96392403f402180c23ca479380211da100560178015001a103403e808f81563c9203ec02f001e3c840178015001a005c2068f2b1e52005c33a823b25bd0056017800d0062103403e8ed11e5615c44fa8bfb1842047400a4089889a01c40f684ab021d01f6017800f00963c82017c07d001a04bc0178089011e003c1eb81631e9d023e2349231012a03fa044c01700ef025415b404b802e0512017c07d001a04bc044800f005e3d2c0078031081a000c7a48dff1bfa37e47a68453020e46d4130846f0b0216242c38583107220ec788881d24361ebc0b583dd0a06141c282888f1dfe210c0f98045015e282c9088258805f003403e8089005e3d648dd8f5f011e3d82017c12f014e000c032840d015a114c8da856d106e20cc02582610d1606342e38965096e00bc331404b881a00c48da8839103a0f7441d87af020e160c2c3858908a6000c234806524620f2c0978ef31c36385c08e87cf21de124430680771e0e012c7078417100e172c6a2850509961a740bb87e705fe07e2056d08b1eb5029e8dd8003006210341e58f5b020e46d42c48839106e3c6440e860d07ba48ac24781271e0d022603e812f001e029c0448f4b001e000c7a6826103d602b491b88b30ae60aea056ceff00063d3423681eb0d163cbc074832d0ae63d3c33d85711a75029e0078089010e3d2a044d08900fb01f40068089016a029c76e83d70241029e76d8107081a00c48da8839103a0f74363883f110e20dc0078ed71b96371c0f283cb0b06105c770867b17721a2c76f860724ba02b43a58a3f0a0621ac32881d910ea16f2044c07d001a011c206808903821a341eb8027008e103469a8f5c8113011c206812f004234d40078f4901123d6a02bc0570f3501fe05380f280fb01f4097807f02063b72087cb8923d5040e0078ed7002e02ea03fc00f00fa0034097807f028e005c044806e80ff003c03e800d00621034097807f0c8a040c05dc44d08ca143c20b80bb149e1a52081ce15021d01fe6fe8df907ce01fc96f8f4e80fb003c03e8ed7020607f68ea8ede80fb0034018800f0206103403e81b103fa37f46fc807f25063d3a0fec12f001a040c0078089028f38747a6810f80e215cc0f68aff098e105c1d581610f622fdc37f8db880fb003c097810f00fa0224788410f80fa3c62081c00d0062103422a8671001e08cc8e480f3107616043d780211dae3b3c91c8afe8043181c3388455081a472441f8887253e20dc8288233008e03c401082a9222e25ec081830f04aa094c4c940898b8e119c3458417021e12c40a386fd249e022203ec457081a1624837807d1036207c828883b0e1d07ce877849883ab009c7b141218d1a009c7704087801e08cc788400d801a39d4043800d1e3d021e043800d0242086c09b4087801a04dc8e68121001a1bdc043800f23823fe2043c415010d04860068121238e04da090c00d1da242fc090800d03aa470444841d583aa3c92090c00d001e048479041a582da24c2006c1a5001a39e20d2c00d034a07be0078e7a834b00340d282c2838f184c11141a5801a47340e341a19cda05be1108e8282c71a3401340d1842e248c021c4a70892128428b83fe801b003402181fd001a010c76a812f001e3cec23380171e8208042e391d5082e3bf41fd8f3f1e8a141c25b816f0cf60342021c0430436003c0b190bf1e21058e00b800f016708cc7a54043802e02cc03780b5001e3b5c02380431e922b9c065c67b1e9d010e22b800f0a1e15cc49c814d21663bac016811d1e9e15c410682c0801b00340658042828b1134234814481ff1a3407f4145812a143c0f981530ae6131c14140cb9e86000c7a0868d03fe024c8448f3a808700340978042817715cc491818681371d1c038c5731b1d010e76a81c31e8602d40078f3b008e37dc0218f410d1a184c62282510f721eec3de87e90f5e1f6c20b809b1dd20d94016811d1e1e01c40d2823103de08a479682a306561d0c90b808d075a032c2b4814d0341026e20b84ab00923d1434a80268087003c79d80470c0e19c45738f3f082e15cc26381ed15722cec0b085b50e8e026c83b8650801b003402191c1001e3d2c0018f4c80df003c7a54043801a04bc02191cb082a1a9c2e18469012a48c405d91291a8a01bc52b84491ebe3d6410a8ef1023a18840b187190d4a129c0c185d11ec20d8c3a584d91805010e8e6800304663c62006c00d03a2010c0078f4b14863fcc0354043801e011c7a6867104a208cc88b88f91e210036090800d00860744023800f1e9a09247a44043801e47047a5400d8086) (ReplayFast.packedGroup 6 0xed403487c905be4194408885306621fe425f8cd709b2335203fc00f1bfe3d34065868b02da15b4004812f043e2b9c6418045108222ec3ee8117025604c40cf825b075a0a72006c009034a003433d8167001a19ec0dc400d801e05b42b6800915ce320c0228841252e22ec3ee8117033600348248f3702aa3bca03ec009000e09bc0f3805d80fa08cc02e407d834a001203cc1e105b5019632881c50aa9017600481e920923c62002c0090002001c13781e507963b6c1568009001e3d248248f5b04a219c4303926908f604e441c88370a021fa4828890522b605840b280051e0608a40ad821c805711ec12880b0800f000402580091e7e114c01581b71e3e320c007883f106e3cec443904908363d0c0038bf31da900ae025856d0012004c76a805d02da41244848f428003000400490a5001e4942006cf2f02aa3baa000c009214a0034004802b042200040d8801304e211ac020850f0a8201b42b98923001e3b5c22b868b12ee3d3c33d82c10ae220e441b884119de207482887dd03f634a43ef908d098208d46c68f2f09862ccc0328ff11dd6366429c80350c56433a015c009214a021a006c009214a0172000c009214a0024015800d009607740078f211e7637e46fe806103b63b5c0008247080a4154022915b20a220dc0758f4e8057003400490a5001e496a006c00900c6003401580090026070c85286710c0e0024108801300ba003c76b8b330ae63bac01a8f4f058215c441c883710820ef440e90510fba019403e8581195227240d18905029201e203ec62d24be0f82032c14d02b63bfc0b290d7033601145f64063a14a0772015c009214a00aa006c00d001e096202ec18500972744004402f947e3d3a015c00f01663c4200ac3bb259d00368528008800f4144003400980120034117802b001e00547a5402ba382005400780091e75005600a802b239a0054004800d045639ca015c0091cf100560158015001200348e68271040900ae8e0801580120034138865b00120034138802b002e16ac7a186790c26005476a8f3f008e3ac43a58f44802b0024006802b002e3d0c13880b70cf2073430985ab04d600541f684651daa011c8ad86931d621efc3fa8df711b206c42d28b931e8a164443488e9089a143c6278157050a1dbc5cc402b8012003401582710cb500ae00b80091e8600ac004800d2112115470785b51b7e221c41f8f3f0c6e3d12015c017001207240064015801200340158237001200bc7b980171fca003433c86130d2616d400a8417157100be004822b001900ae004800d046e00240068271002e383c05e913e8043486429a4015839231cc7b98fe11fca3f9c2b581ca801300541178008802b0084004800f002a00bc0158ec71d7a0174762804b014a2b9a02ec0150056003c75e802f23aa3b1a010c02b001209c40308015057d002600481ef002b0054010802b002a09c4030800f14be017433f80631dae0184206841717721a3c84585c7157a011413f8031081a11f44008bb71076160426b87af164617fa031c01504e200ac030802f03fa074202ec01504e200ac030800f081a00bc1038f9323aa3e348da883720a205fa025c2710cda1a0404e402f805e00ac007804b04e219e40308e7b1d0239b402e8b450f7e414444388370ce6320c3a380711cfd01760b0816d03da39fa000c2470cf2003c22a83cb230e03f492e927d107e0004028888723fe109433985870b06312c2418a9e8097003c01780091cf500be322802b081a005425982710cf2003c05e80611f8a3b5a015c02f005607ba017c02b002e3a0c0048271017a00ac00b8455089a00bc41b804b106639dc3a180631cfe15b402e8e6d08d2019444c913f0806058425b81130aa20214280815b0651018e004802f107e221c33c845501360bba017c02b001219e40209187190610140178e7e809708b4004402f80fe1a52015c02b002a11340078031081a005c1e58f4d08aa19e48c38425106e123c1168f2f0e86007477f8613245647ac7a4402b805e00ac20680171dbe011c0258d351eb5012e00b800f0082051a017c04b005e0194234802b002a09c420680171eb602f489191b5107220745f79097091e0074042402f8056005c79b822d002900ae00a82710062103400b86230796115433c9187096603cc2128839107e1b1c443802f00560cfc3a1826b016e371c6e582450c260bbc6df8807173215dc2418709058d00ae0178015096600aa017c01508aa10348c3883f110e19e407240218062103422b802122ae03c441b827325c1008613b82810b9a25aa004c021002a00341e5812f001200bc6d98e811cfe018c73680a70c1a422c08f8045101a39c2031c56d08a6026403181a10a0e08047384063813206847f5807c801300240108015001a04bc8ea808d00e21d1c2b984c7079642247408e830342070c303867100c60b04742406388ca20fc41b88871b92018c328408d80e21bb42b9850f002e01fc22687430096023404486950a6a19b40828405091e070c2124009801e005473d808f001200840978200811f003c00a8e7b025e00540108009011e02440b78e6d014f3a0c74081a51cfd02460488e831cda39fc0b6890520a220dc0758e848123113423481890a2a025c0a9861b0c3248c41ed891103021cf4914868d082e03e437e81b3199e1b82047c009002a)))) (q (q (ReplayFast.packedGroup 6 0x2dcc406924b0c12182c25b81790d7a161c5bb882d09da2af4022405b820202ca02ac01700a9015e96382890105015604c800b0956015403e806b00f201fc02b83cb06a9015e824804480ab027403e400b802e0034005807e809711ac20480dc8017019402a804b0016475492885410c8a102422e8031023a4bfc56487ad0f5605a440e9051104a0f7c1ee8a8f227606fc2c1829680ab1a2c02580550015013e235804e80ab11ac2b991d5023a0114027c40904da03743d5404b845e0154097800b00ae012c034805d08c2013c3dc91d2809f018c1e580ab185a013a02bc055025e002c004806b008a001c0238f830f721f4484380ab00f10156005805500d2017c204845d00620f2c0b691d3105a1ee43dd85870b06207441483dd227608240bc4055801600c4204820f00d5002e03e800b001900ee065815b04f5002e0058014803f030c0a79184803708b4047401580fe08bc004400b80fe019407180b3006a04bc01d8211000e011422e80530d1625dc00a800b08d6143c2b9801b0b0216a400f816121761ee43dd881d10520f842478055096e130c05f83f71336075a02ac03b0422006c235842309ea157427b86ff0ba61d74095807b2086096c842401f8ae6143c00f401b88d6108c34585fd0c06172437f86fd04ce097c3ae80ed0ccd002e21189770d16014c22e860d000e084409783cb013201ac7c1880d0f7601e44148515001616042fe860300ee16d437e83f7096e0e5c35a899b003605340aa808f257a3fc419981110e41006e2b780531f061ef43ed816d00e6006c047400b80a63e0c3de87db0f7601541e5845d0f72082440e816d08461a2c0468085000e00d41f08235011e01dc2b7801b01b6035c0cf800b076a0ebc0d381a900ad006e0298f830f7a1f6c0b68211025e0264058819d022e0eb4045829d0036016c7ff825a802b108c3458007042200ec09782a5108e0a2c12f80150542023c1ce839902aa38645418c0b00f1038e824807c81bb2f8c2208b4c8197025c28a8152818f123c07140bb847a023a05bc235011d02ce119800e81633e6485d40af82820a72056c677038d02ae8ea811e814f147444640a588da0372011c2eb0045027628a80c6813705840b2892900f10246118808e800300044d4408f80023cc2046c0011c01021e0008f54810b0004702407f80023d4a03ec0011cf901e60008f0080ef00047ab406f80023992035c0011ea101a60008fb880cb00047764063800238c202fc0011c5901760008fa680a30004814404f80023e6a025c0011f6901160008f468083000472e402f80024062007c0011e2500360008f3c8013000479140078002381a002ced9000300240068001000e010400b8005012a003c07b8423056e00bc23486a71a8a4c4c7ad85c3096e13142b6818109523d8c340847b106e20cc9258f07003a073a017c001002e001c0ee400d801200040038017000a004c7944005800e001400080171dbd001e00386790012108c006802f0d4e16d422a80010082005c05d9269032900be004800704e2003400280b9022a08ac767400d800e19e40078001000a3b5c00b8041012a0adc7a48c83107e221c3098245005d001e0048007001a004c792800f04863c82006c001000a012c0908ed0800f001c0008041002e0024852857300ee0024211800500023b4476b8ee10d1a101c33a85711ae1001e004800700260b62003c00500963b52002c009000a086400085a5000e02642118118800f00240028001042216943468af7195206b400085a5135e0024084803b002e108c89b40058002001c002866d002e012c0ea80090002001c00b8062800f001433a86791e56001c00080050cea19b400780410012003478d8f4f1eba38947118e1f0846087c9638ef502f63c2404b83db036603e421c9003244d0036002867500963d12003c0050cea003c0ef8008800b0034002800708ae000400b8f5b02da320c4628836800b001c0028001002e3ca2006c007001e000400b8009214a3d32003c00d0456001a006c005001207a4852800c800f001422b8009026e017c85284191e4a15b40b68c83047e001a006cf0b18023c52002c0050012000400b804b03ba429434681d4800b002400084570096003423d883720a20114852868d004e00147ae40458002003c0208017009637fc035868d20063d3c015c187004d003600780090ae2077c9344007907e20dc4438833263a0192000c009000e09bc0008edd0012000403790a51eb215b4000800900be422c7af90a51eb2106422b818300563d82003c00100963d02002c16d12090006004800704de00140ed800f00023b4476b811503c500060048005000e003c0ed8001036e003402e8115026e320c573816d108201143ee8acd0e5a3d3a006c00f00123c947a4811524cd0016004800704de0004036800500fa00340278078802b0054151404f801200340278051084615b410f81e50796181c0e8805f258e3b2c6249249107e20dc09c8ecd110e20cc280815b1dc21d2c64a80650b6a058468c840101f610ac1944051801201b43388078809f0ac4006c009007615b4097821f03ca0f2c036816d001e003419f81a5084601fc02f90490216065c9638e171c36045c779860d24923c1c7b1867b05822b9c41c88371082013c0288ab5041241443ee8503013e067c120824d0286) (ReplayFast.packedGroup 6 0x1401e812f04c21a2c07a846f0086145403b800b003a10c43338a3b11aa17242e985df00b205cc01f401d800a09843458077001603d4237812f0196187c30e801d00230014130868b01ea04bc26b86fd072e011a005c005007a098434580f508de04bc00580110196187c54386630b9200941cc833707760102012c0050d16098401e800b08de0044065861f150e198c2e4861d0a2a04bc07a804300b205cc5058fd50776023c012891100ae00a4025800d1422008a02bc00504c21a2c07a812f09aa17541cb86e1008d012e0098409008900a60da80291b0a1dc46c040298ed61df46c14025800a11bc065861d0c3e04bc00ec91106c50046002803d001604bc130868b01ea11bc02180170a2a10c43338a3b1736235454385c900b2012c7ea80bf07760c7c00e80110a6213e2008c08f063e438c008802509fa17542cb8202803b0eec047852d06b9002e002803704e204bc130868b01ea11bc02186450a2a04d402b80cd11aa01640b98595005240d4380804b0a5a149417f801d00b633fc6a88d6719ca34c435e800a80b70bfc02d878b0e1634fc6798d0900171be41c681d311361fb4005405b9a82328c0c98345180a023c18c837c803b016c3c0878519f2341c6788d3d03a60d1c00e82a680b7016c3be86b90df234b40868cfb0182226a02dccfd18da34bc671838d06a6074c00e87f880b348d4002403d800a0984345846f0a2a05d42b98935057a224c3ac80190079015e07380ef00ae1e1c3bf8d6080af03bc6b1878d1b4900ce0198004805f024c0174053800a04bc171825d0331012e0028719025e11bc51d875b0b920102023c0050d6a266c2e08a3a8087001417382f302e2205a020c0051416205a019c033012601ba01fc081202500f600281750a36052c2368567027a082c0578336806f0254002402b910e0bba00ec7ef0015004e00e800f00fa0014009803e803b01f4002818b003a00ac0478007006e127c25485a5007900de03e800504de274400640358d1609840b58213053a0eec1dc80a4805700ac03e4033a4620102015c00500260172005c00b04ad00764e88005003a005c137800c803b001400980090456003c00289d1001a09bc0098021003a01e40028013025e016404a812911760adc0328117014601aa00ec00513a20034137801d0035008600483b700ed007e3a5845f0ade46f2002c005001700ac004800b0042015c0228043001a007c069809b0066087c0258f6e8067118c029802100fa00c4204882d12f600dc97c401f80ee011c021800d00ca00d40108057008a0f34029806b00660234042800b0c0e118c337805b10fe1eac40d80630f721efc3dd87d1100e221c033807d04a2194c32a85b70e12007c2c08587018a1e740d18ca8803f008401a805325560f843948491018a20c43ce850d044e007a033c40925fd018e02b80452132002a02dc00b00ae428c0224047808e003a021c05300d6001c0978021094e112485f804323d6003c39d80ba80af014c0358021214a01f40f6816100e21d1c005860708c625ec3df8887082e2ae42da80570ca1002e005808680af19bc03b405380ee008400580870cde05b4230825100ce027a023c233004100ae1178021804201fc015803f84560022019c04700a6016a015c05700f20594015804500a60f3400580870362094405080230f72023c01f806b0ae6013c0198064807f002c0438463000e01dc01f80650d1a04fa02bc02b089a001c097800b013202443a191b302b600742b981bd095211c45a480ca8057024422680070016021c04c874300ee00ac03c806300ca013c09f80890ad2015c03581bb00f9018e005808708c600fc03590a523d6031c03e402b80ee46cc00e8573094e058a010c00f00fe1134003812f00560024034808f0e86018c03985730042169430d92e280e7002c043806b1b821efc44380ad00ed01a602e802b800e002c09780771486113456a868d0055008648882cb122216b401040678f7a217c3df888708c61d2c2b7816d263a28fa031c6b30d46167401e405f85ce0bcc03380d880b701f4852804480ab482c37f8bbc809f1d0c0c7403f8ade06aa001c07f0006021a016c08701260112011c231001d002e097802d007e005c011800b0ae6143c03f89390097057405b403f804611ac00585730a1e248c28785731272112425391eb02be1cec021402d825e008c28d809708d6002c224857301a1008e00590b30016005c4e8806500fa01ac03f802d041e101450880b28017003400b804f0062008c02a83cb0016034c03f8085011a00248ea804508ba102401f807902ca417c41691690f721eec2c3858303e2207441483dd037e44ec2408fcd024a201a01fc00b00fe00248ea804520d2003c01f80c901360564025404f8046002c04c80b900fa01fc6d780b2806f1ee43dd85870236207401b404b808e102438390ba8047008c02a800b01a601fc04d8573006215048ea868b008a012c204804f105a42ec40d811b0b0e1eec01bc3dd1f8607da011c055025e002c04c805b0d1611ac2878573095600dc03e812d0846087c27f84f71f2e1bfc37e84c9145a096c011405b80163df403e4055802e015402d405d845a002202dc0b700fd015602a800b0956011c03683cb01a6026405a806b00fe023403b809b08c2209c2b787bd10be016c0be807916de)) (q (ReplayFast.packedGroup 4 0x8cc01a800e8007001400c91bb0005006603b80170022002c03c8087003a01ac00c856f08be1d2c00f866d125e019442e88610fa2221c4248c95011e16d400280a9009d007600280172112004200cc017010e01ac013801f0896415c0324011805a0012005c00b00221a3401140118016004400c812f003a008e0018004803b00dc00282b700710066002802f00a1004601b8005025e383c2e5846900a6002c02f841707b600cc008803f01f2000a008c00500161a34001400b800a46ec002868b04c2145401e800b003a198c2e480f5025e006402c8a0b08de199c30f8017002228541dd802880230014130868b01ea145401e800b003a198c2e0846f0cce187c09789110086006402c8173206a17245058011002e00947ea83bb063e023c2a484cd09f214841788022804b0014130868b01ea04bc23780430a2a006402c8173206a0a7200cc0050d1609842378515007a002c00e86670c3e198c2e085c901ea04bc94a8911004a00a401d874110ce148400c80de80770014297861f025e098434580f508de010c00b899b0e8a033c05383311506135402a40298bae0a72012c0050d1600f428a82610016007400880d500ed0046002868b04c211bc28a803d00160074333861f086203d400b812f0d9a004401d8744803b235403a80588017) (q (ReplayFast.packedGroup 3 0x1b400c400780020192002c017000d000e00b841700da006400240018012000486f800f0002437411c807e800308ac007800d003e004c03680190b4a006c255804923b6000c005800116bd006e0ae801a8007000c010401580060052002c0032502001200fc0050006018200ec003212d006600180bc8023000c134400b80060f0a004c0030011001e01b82b70009000e0018045000e01ac22c800b00f2004c1e6801900fe1834008800d0062102411980e1046a4924007881b011e4b140324011803201fc3068003008a001c0358459001601e41e690b324920192003c01900fe000c00880b7000a006403f8007025e) (ReplayFast.packedGroup 2 0xa80130002005c0438003008a116c0268077000e0024097866d000a4704035800d0e961024877802b0f65000600b8009000201dc04380070026002c33b8245023a2e545aa8011003a003a005c00b0025004617282e30021003e03681328017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35719 : (runProg 6 (evenMask 217) (s35719,get4 s35719 0) p35719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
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
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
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
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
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
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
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
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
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
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h22 h38 h46 h52 h70 h80 h85 h104 h108 h110 h116 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7703,(R u1 Z3 1)⟩,⟨(R Z1015 u52 52),Z4378,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1815,Z5051,Z1815,Z1815⟩,⟨(R u116 Z2698 116),(R (R (R Z6069 u6 6) u70 70) u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z181,Z3811,Z181,Z181⟩,⟨(R u22 Z1214 22),Z4524,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u57 Z2067 57),Z5163,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2879,(R (R Z6728 u6 6) u70 70),Z2879,Z2879⟩⟩,⟨⟨Z512,(R Z4034 u8 8),Z512,Z512⟩,⟨(R u27 Z1395 27),Z4660,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,Z5544,Z2276,Z2276⟩,⟨Z3105,(R (R (R Z6924 u6 6) u70 70) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z774 u80 80),Z4180,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1551 u86 86),(R Z4788 u8 8),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2541,Z5786,Z2541,Z2541⟩,⟨Z3277,Z7125,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R Z7809 u104 104),(R u65 Z29 65)⟩,⟨(R u116 Z1035 116),Z4414,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1860 116),Z5077,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2748 u85 85),(R (R (R Z6098 u6 6) u70 70) u128 128),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z326 u5 5),Z3861,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1252,Z4556,Z1252,Z1252⟩,⟨(R u108 Z2145 108),Z5189,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2931 121),Z6820,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z579,Z4072,Z579,Z579⟩,⟨(R u91 Z1427 91),Z4692,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 Z2358 110),Z5605,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨Z3155,(R (R Z6973 u6 6) u70 70),Z3155,Z3155⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4218,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1590 91),(R Z4846 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2578 116),Z5857,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3331,Z7204,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,Z4448,Z1148,Z1148⟩,⟨(R u101 Z1901 101),Z5115,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2804 u86 86),(R Z6372 u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u1 Z408 1),Z3884,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1331,Z4594,Z1331,Z1331⟩,⟨(R Z2195 u44 44),Z5308,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2951 57),(R Z6860 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z645,Z4110,Z645,Z645⟩,⟨Z1501,Z4722,Z1501,Z1501⟩,⟨Z2382,Z5705,Z2382,Z2382⟩,⟨(R u110 Z3203 110),(R (R Z6998 u6 6) u70 70),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z924,Z4258,Z924,Z924⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z4882 u8 8),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2621 116),Z6010,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3390,Z7317,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3755,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1184,Z4488,Z1184,Z1184⟩,⟨(R u37 Z1973 37),Z5137,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2853,Z6596,Z2853,Z2853⟩⟩,⟨⟨Z480,(R Z4002 u8 8),Z480,Z480⟩,⟨(R u91 Z1378 91),Z4626,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2260 108),Z5363,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2998,(R (R (R Z6900 u6 6) u70 70) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z724,Z4146,Z724,Z724⟩,⟨Z1519,(R Z4759 u8 8),Z1519,Z1519⟩,⟨Z2431,Z5747,Z2431,Z2431⟩,⟨(R Z3259 u128 128),(R (R (R Z7035 u6 6) u70 70) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u91 Z971 91),Z4290,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1737 u38 38),Z4912,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2682 116),(R (R Z6053 u6 6) u70 70),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3509,Z7526,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3578,Z7738,(R u1 Z15 1)⟩,⟨Z1021,Z4388,Z1021,Z1021⟩,⟨Z1822,Z5059,Z1822,Z1822⟩,⟨(R u37 Z2706 37),(R (R Z6081 u6 6) u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z188,Z3828,Z188,Z188⟩,⟨Z1233,Z4532,Z1233,Z1233⟩,⟨(R u121 Z2100 121),Z5170,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2889,Z6739,Z2889,Z2889⟩⟩,⟨⟨Z534,(R Z4042 u8 8),Z534,Z534⟩,⟨(R u27 Z1399 27),Z4668,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2294 37),Z5582,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3117 57),(R (R (R Z6931 u6 6) u70 70) u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u16 Z780 16),Z4188,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1558 27),(R Z4796 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2560,Z5812,Z2560,Z2560⟩,⟨Z3281,Z7142,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R (R Z7817 u104 104) u128 128),(R u65 Z33 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4422,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5086,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u22 Z2768 22),Z6194,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z348,Z3866,Z348,Z348⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4568,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z5236,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u121 Z2935 121),Z6827,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4082,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1446,Z4700,Z1446,Z1446⟩,⟨(R u110 Z2368 110),Z5619,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3169,(R (R Z6980 u6 6) u70 70),Z3169,Z3169⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4226,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1597 91),(R Z4850 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2582 116),Z5871,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3341,Z7238,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3713,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1160 21),Z4456,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z5123,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2813,Z6457,Z2813,Z2813⟩⟩,⟨⟨(R u65 Z437 65),(R Z3976 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1349,Z4602,Z1349,Z1349⟩,⟨(R u108 Z2203 108),Z5337,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2955 57),(R Z6882 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z669,Z4118,Z669,Z669⟩,⟨(R u22 Z1505 22),Z4730,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2394,Z5713,Z2394,Z2394⟩,⟨Z3213,(R (R Z7004 u6 6) u70 70),Z3213,Z3213⟩⟩,⟨⟨(R Z932 u86 86),Z4266,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1659,(R Z4891 u8 8),Z1659,Z1659⟩,⟨(R u116 Z2627 116),(R (R Z6030 u6 6) u70 70),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3425,Z7344,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3775,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1196 u85 85),Z4500,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1997 101),Z5142,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2857,Z6682,Z2857,Z2857⟩⟩,⟨⟨Z488,(R Z4010 u8 8),Z488,Z488⟩,⟨(R u91 Z1382 91),Z4636,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2264 108),Z5378,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6907 u6 6) u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z729 16),Z4156,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1529,(R Z4766 u8 8),Z1529,Z1529⟩,⟨Z2435,Z5751,Z2435,Z2435⟩,⟨Z3265,Z7041,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z980 91),Z4298,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1762,Z4920,Z1762,Z1762⟩,⟨(R u116 Z2686 116),(R (R Z6057 u6 6) u70 70),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3519,(R Z7531 u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R Z7768 u128 128),(R u65 Z21 65)⟩,⟨Z1027,Z4398,Z1027,Z1027⟩,⟨(R (R Z1844 u44 44) u52 52),Z5066,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u37 Z2714 37),(R (R Z6090 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z192,Z3835,Z192,Z192⟩,⟨Z1237,Z4540,Z1237,Z1237⟩,⟨Z2126,Z5177,Z2126,Z2126⟩,⟨(R u57 Z2915 57),Z6759,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4050,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),Z4676,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z5591,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u121 Z3132 121),(R (R Z6950 u6 6) u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4200,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1566 27),(R Z4819 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2564 u52 52),Z5829,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3285,(R Z7166 u128 128),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 (R u21 Z1100 21) 22),Z4430,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u101 Z1892 101),Z5105,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2781,(R Z6204 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z385,Z3874,Z385,Z385⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4578,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 Z2160 110),Z5257,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z2941 121),Z6836,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4094,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1476,Z4708,Z1476,Z1476⟩,⟨(R u110 Z2373 110),Z5661,(R u110 Z2373 110),(R u110 Z2373 110)⟩,⟨(R Z3182 u46 46),(R (R (R Z6984 u6 6) u70 70) u104 104),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z883,Z4238,Z883,Z883⟩,⟨(R u16 Z1620 16),(R Z4855 u8 8),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2587,(R (R Z5955 u6 6) u70 70),Z2587,Z2587⟩,⟨Z3355,Z7252,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3721,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1164 21),Z4464,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1959 37),Z5127,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2827,Z6536,Z2827,Z2827⟩⟩,⟨⟨Z455,(R Z3983 u8 8),Z455,Z455⟩,⟨Z1353,Z4610,Z1353,Z1353⟩,⟨(R u108 Z2252 108),Z5353,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2975 121),(R (R Z6889 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4126,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u22 Z1509 22),(R Z4738 u8 8),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2404,Z5723,Z2404,Z2404⟩,⟨Z3226,(R (R (R Z7011 u6 6) u70 70) u104 104),Z3226,Z3226⟩⟩,⟨⟨Z936,Z4274,Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4900 u8 8),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2674 116),(R (R Z6034 u6 6) u70 70),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3443,Z7365,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3783,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1201,Z4508,Z1201,Z1201⟩,⟨(R Z2009 u104 104),Z5148,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2862,(R (R Z6715 u6 6) u70 70),Z2862,Z2862⟩⟩,⟨⟨Z501,(R Z4018 u8 8),Z501,Z501⟩,⟨(R u91 Z1387 91),Z4644,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2268 108),Z5412,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6914 u6 6) u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z761,Z4164,Z761,Z761⟩,⟨Z1538,(R Z4776 u8 8),Z1538,Z1538⟩,⟨(R u16 Z2455 16),Z5770,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3269,(R Z7060 u104 104),Z3269,Z3269⟩⟩,⟨⟨Z995,Z4306,Z995,Z995⟩,⟨Z1786,Z4988,Z1786,Z1786⟩,⟨(R u116 Z2690 116),(R (R Z6061 u6 6) u70 70),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3539,Z7640,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R (R Z7775 u104 104) u128 128),(R u65 Z25 65)⟩,⟨(R u116 Z1031 116),Z4406,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u108 Z1853 108),Z5072,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2732 101),(R (R Z6094 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1247,Z4548,Z1247,Z1247⟩,⟨(R (R Z2140 u44 44) u46 46),Z5183,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z2926 57),Z6797,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 Z566 16),Z4060,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1423 91),Z4684,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2316 101),Z5599,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3142 121),(R (R Z6957 u6 6) u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4208,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1580 91),(R Z4824 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2570 116),Z5848,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3317,Z7178,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1108 22),Z4438,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u101 Z1896 101),Z5110,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2800,Z6362,Z2800,Z2800⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),Z3880,(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,⟨Z1324,Z4586,Z1324,Z1324⟩,⟨Z2188,Z5276,Z2188,Z2188⟩,⟨(R u57 Z2947 57),(R Z6848 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z628,Z4102,Z628,Z628⟩,⟨Z1496,Z4716,Z1496,Z1496⟩,⟨(R u110 Z2378 110),Z5671,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3193,(R (R (R Z6991 u6 6) u70 70) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z898,Z4246,Z898,Z898⟩,⟨Z1634,(R Z4864 u8 8),Z1634,Z1634⟩,⟨Z2613,Z5994,Z2613,Z2613⟩,⟨Z3384,(R Z7267 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1180,Z4472,Z1180,Z1180⟩,⟨(R u37 Z1969 37),Z5132,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2837,Z6562,Z2837,Z2837⟩⟩,⟨⟨Z471,(R Z3994 u8 8),Z471,Z471⟩,⟨Z1357,Z4618,Z1357,Z1357⟩,⟨(R u108 Z2256 108),Z5359,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2979 121),(R (R (R Z6893 u6 6) u70 70) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u110 Z704 110),Z4138,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1513,(R Z4752 u8 8),Z1513,Z1513⟩,⟨Z2418,Z5736,Z2418,Z2418⟩,⟨Z3251,(R (R Z7028 u6 6) u70 70),Z3251,Z3251⟩⟩,⟨⟨(R u27 Z954 27),Z4282,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1726,Z4905,Z1726,Z1726⟩,⟨(R u116 Z2678 116),(R (R Z6045 u6 6) u70 70),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3471,Z7513,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3789,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1206,Z4516,Z1206,Z1206⟩,⟨(R (R Z2034 u8 8) u38 38),Z5156,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2869,(R (R Z6721 u6 6) u70 70),Z2869,Z2869⟩⟩,⟨⟨Z508,(R Z4026 u8 8),Z508,Z508⟩,⟨(R u91 Z1391 91),Z4652,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2272 108),Z5529,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z6920 u6 6) u70 70),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z770,Z4172,Z770,Z770⟩,⟨(R Z1547 u86 86),(R Z4782 u8 8),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u121 Z2516 121),Z5782,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3273,Z7109,Z3273,Z3273⟩⟩,⟨⟨(R Z1011 u52 52),Z4370,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1799,Z5020,Z1799,Z1799⟩,⟨(R u116 Z2694 116),(R (R Z6065 u6 6) u70 70),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3564,Z7657,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R Z7709 u104 104),(R u1 Z9 1)⟩,⟨Z1016,Z4380,Z1016,Z1016⟩,⟨Z1817,Z5053,Z1817,Z1817⟩,⟨(R u116 Z2699 116),(R (R (R Z6070 u6 6) u70 70) u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z184,Z3818,Z184,Z184⟩,⟨Z1219,Z4526,Z1219,Z1219⟩,⟨(R u57 Z2070 57),Z5164,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2881 u52 52),(R (R Z6729 u6 6) u70 70),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4036 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1396 27),Z4662,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2287 37),Z5550,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3106 57),(R (R Z6927 u6 6) u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z775 u80 80),Z4182,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1552 u86 86),(R Z4789 u8 8),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2547,Z5787,Z2547,Z2547⟩,⟨Z3278,Z7128,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7810 u104 104),(R u65 Z30 65)⟩,⟨Z1036,Z4416,Z1036,Z1036⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5081,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2753,(R (R (R Z6099 u6 6) u70 70) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z331,Z3862,Z331,Z331⟩,⟨(R Z1253 u86 86),Z4560,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u108 Z2147 108),Z5190,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2932 121),(R Z6821 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4074,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1428 91),Z4694,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 Z2365 110),Z5607,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3158,(R (R (R Z6974 u6 6) u70 70) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z830,Z4220,Z830,Z830⟩,⟨(R u91 Z1591 91),(R Z4847 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2579 116),Z5859,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3335,Z7210,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1151 21),Z4450,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1902 101),Z5116,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2805 u86 86),Z6396,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u1 Z411 1),Z3885,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1344,Z4596,Z1344,Z1344⟩,⟨(R u108 Z2197 108),Z5309,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2952 57),(R Z6861 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z665,Z4112,Z665,Z665⟩,⟨(R u22 Z1502 22),Z4724,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2388,Z5708,Z2388,Z2388⟩,⟨(R u110 Z3204 110),(R (R Z6999 u6 6) u70 70),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z929,Z4260,Z929,Z929⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z4884 u8 8),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2623 116),Z6022,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3412,Z7338,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,Z4492,Z1193,Z1193⟩,⟨(R u37 Z1974 37),Z5138,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2854,(R Z6618 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z481,(R Z4004 u8 8),Z481,Z481⟩,⟨(R u91 Z1379 91),Z4628,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2261 108),Z5370,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6903 u6 6) u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z725 16),Z4148,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u22 Z1520 22),(R Z4761 u8 8),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2432,Z5748,Z2432,Z2432⟩,⟨(R Z3260 u128 128),(R (R (R Z7036 u6 6) u70 70) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u91 Z973 91),Z4292,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1759,Z4915,Z1759,Z1759⟩,⟨(R u116 Z2683 116),(R (R Z6054 u6 6) u70 70),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3512,Z7528,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3579,Z7739,(R (R u1 Z18 1) u5 5)⟩,⟨(R u116 Z1022 116),Z4390,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1825,Z5061,Z1825,Z1825⟩,⟨(R u37 Z2708 37),(R (R Z6082 u6 6) u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z189,Z3829,Z189,Z189⟩,⟨Z1234,Z4534,Z1234,Z1234⟩,⟨(R u121 Z2106 121),Z5171,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u116 Z2892 116),(R Z6740 u104 104),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4044 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1400 27),Z4670,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2296 37),Z5583,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3118 57),(R (R Z6947 u6 6) u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z781 16),Z4190,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1559 27),(R Z4797 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2561,Z5816,Z2561,Z2561⟩,⟨Z3282,Z7143,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R Z7847 u128 128),(R u65 Z34 65)⟩,⟨(R u22 (R u21 Z1096 21) 22),Z4424,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u101 Z1889 101),Z5087,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u22 Z2771 22),Z6196,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z349,Z3868,Z349,Z349⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4572,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z5246,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 Z2936 121),(R Z6828 u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4084,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1447,Z4702,Z1447,Z1447⟩,⟨(R u110 Z2369 110),Z5649,(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨Z3173,(R (R (R Z6981 u6 6) u70 70) u128 128),Z3173,Z3173⟩⟩,⟨⟨(R u65 Z859 65),Z4228,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),(R Z4852 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2583 116),Z5872,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3351,Z7239,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1161 21),Z4458,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1937 101),Z5124,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2815,Z6459,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z441 65),(R Z3978 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,Z4604,Z1350,Z1350⟩,⟨(R u108 Z2205 108),Z5339,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2956 57),(R (R Z6884 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z670,Z4120,Z670,Z670⟩,⟨Z1506,Z4732,Z1506,Z1506⟩,⟨Z2398,Z5714,Z2398,Z2398⟩,⟨Z3219,(R (R Z7006 u6 6) u70 70),Z3219,Z3219⟩⟩,⟨⟨Z933,Z4268,Z933,Z933⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4893 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2630 116),(R (R Z6031 u6 6) u70 70),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3432,Z7348,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3776,Z139,Z139⟩,⟨(R Z1197 u85 85),Z4502,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1998 101),Z5144,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,(R Z6688 u128 128),Z2858,Z2858⟩⟩,⟨⟨Z497,(R Z4012 u8 8),Z497,Z497⟩,⟨(R u91 Z1383 91),Z4638,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2265 108),Z5381,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6908 u6 6) u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z731 16),Z4158,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1530,(R Z4770 u8 8),Z1530,Z1530⟩,⟨Z2443,Z5752,Z2443,Z2443⟩,⟨Z3266,Z7043,Z3266,Z3266⟩⟩,⟨⟨(R u91 Z982 91),Z4300,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1763,Z4948,Z1763,Z1763⟩,⟨(R u116 Z2687 116),(R (R Z6058 u6 6) u70 70),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3528,(R Z7543 u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R Z7771 u104 104),(R u65 Z22 65)⟩,⟨(R u116 Z1028 116),Z4400,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u108 Z1846 108),Z5068,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6091 u6 6) u70 70),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z193,Z3839,Z193,Z193⟩,⟨Z1244,Z4542,Z1244,Z1244⟩,⟨Z2137,Z5179,Z2137,Z2137⟩,⟨(R u57 Z2916 57),(R Z6763 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4052,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1404 27),Z4678,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z5595,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u121 Z3136 121),(R (R (R Z6951 u6 6) u70 70) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4202,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1570 27),(R Z4820 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2565 u52 52),Z5833,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3287,Z7170,Z3287,Z3287⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 (R u21 Z1102 21) 22),Z4432,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u101 Z1893 101),Z5106,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2784,(R Z6264 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3875,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4580,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 Z2161 110),Z5264,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 Z2942 121),Z6839,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4096,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1483,Z4710,Z1483,Z1483⟩,⟨(R u110 Z2374 110),Z5665,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R Z3183 u46 46),(R (R Z6987 u6 6) u70 70),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z887,Z4240,Z887,Z887⟩,⟨(R u16 Z1622 16),(R Z4856 u8 8),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2592,(R (R Z5956 u6 6) u70 70),Z2592,Z2592⟩,⟨Z3357,Z7255,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,Z4466,Z1167,Z1167⟩,⟨(R u37 Z1960 37),Z5128,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2829,(R Z6538 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z459,(R Z3984 u8 8),Z459,Z459⟩,⟨Z1354,Z4612,Z1354,Z1354⟩,⟨(R u108 Z2253 108),Z5354,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2976 121),(R (R Z6890 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z677,Z4128,Z677,Z677⟩,⟨Z1510,(R Z4739 u8 8),Z1510,Z1510⟩,⟨Z2406,Z5732,Z2406,Z2406⟩,⟨Z3233,(R (R (R Z7013 u6 6) u70 70) u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u27 Z941 27),Z4276,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4901 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2675 116),(R (R Z6036 u6 6) u70 70),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3446,Z7502,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3784,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u22 Z1202 22),Z4510,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2028,Z5150,Z2028,Z2028⟩,⟨Z2863,(R (R Z6717 u6 6) u70 70),Z2863,Z2863⟩⟩,⟨⟨Z504,(R Z4020 u8 8),Z504,Z504⟩,⟨(R u91 Z1388 91),Z4646,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2269 108),Z5413,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3052,(R (R Z6915 u6 6) u70 70),Z3052,Z3052⟩⟩,⟨⟨Z764,Z4166,Z764,Z764⟩,⟨Z1539,(R Z4777 u8 8),Z1539,Z1539⟩,⟨(R u110 (R u108 Z2462 108) 110),Z5771,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3270,Z7085,Z3270,Z3270⟩⟩,⟨⟨Z1001,Z4308,Z1001,Z1001⟩,⟨Z1787,Z4990,Z1787,Z1787⟩,⟨(R u116 Z2691 116),(R (R Z6062 u6 6) u70 70),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3540,Z7643,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7788,(R u65 Z26 65)⟩,⟨Z1032,Z4408,Z1032,Z1032⟩,⟨(R u116 Z1854 116),Z5074,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u101 Z2734 101),(R (R Z6095 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3858,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1248 u86 86),Z4550,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R Z2141 u44 44),Z5185,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2927 57),(R Z6798 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u16 Z570 16),Z4066,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1424 91),Z4686,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2317 101),Z5601,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3143 121),(R (R (R Z6958 u6 6) u70 70) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4210,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1584 91),(R Z4825 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2571 116),Z5849,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3319,(R Z7180 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1110 22),Z4442,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u101 Z1897 101),Z5112,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2801 u86 86),Z6364,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3881,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1328,Z4588,Z1328,Z1328⟩,⟨(R Z2191 u44 44),Z5294,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2948 57),Z6851,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4106,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1498 u85 85),Z4718,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u110 Z2379 110),Z5689,(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨(R u110 Z3194 110),(R (R Z6992 u6 6) u70 70),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R u22 Z901 22),Z4248,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1643,(R Z4867 u8 8),Z1643,Z1643⟩,⟨(R Z2616 u52 52),Z5996,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3385,Z7284,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3750,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,Z4476,Z1181,Z1181⟩,⟨(R u37 Z1970 37),Z5134,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2839,Z6564,Z2839,Z2839⟩⟩,⟨⟨Z472,(R Z3996 u8 8),Z472,Z472⟩,⟨Z1358,Z4620,Z1358,Z1358⟩,⟨(R u108 Z2257 108),Z5360,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2980 121),(R (R Z6896 u6 6) u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u110 Z707 110),Z4140,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u22 Z1514 22),(R Z4754 u8 8),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2427,Z5737,Z2427,Z2427⟩,⟨Z3252,(R (R Z7029 u6 6) u70 70),Z3252,Z3252⟩⟩,⟨⟨(R u91 Z964 91),Z4284,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1733 u38 38),Z4907,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2679 116),(R (R Z6046 u6 6) u70 70),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3472,(R Z7514 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z172,Z3791,Z172,Z172⟩,⟨Z1208,Z4518,Z1208,Z1208⟩,⟨(R (R Z2035 u8 8) u38 38),Z5158,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2873,(R (R Z6722 u6 6) u70 70),Z2873,Z2873⟩⟩,⟨⟨Z509,(R Z4028 u8 8),Z509,Z509⟩,⟨(R u91 Z1392 91),Z4654,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2273 108),Z5538,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z6921 u6 6) u70 70),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z771 u80 80),Z4174,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1548 u86 86),(R Z4783 u8 8),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u121 Z2523 121),Z5783,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3274,Z7113,Z3274,Z3274⟩⟩,⟨⟨(R Z1012 u52 52),Z4372,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1812,Z5025,Z1812,Z1812⟩,⟨(R u116 Z2695 116),(R (R Z6066 u6 6) u70 70),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3568,Z7688,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3575,Z7724,(R u1 Z10 1)⟩,⟨Z1018,Z4382,Z1018,Z1018⟩,⟨Z1818,Z5054,Z1818,Z1818⟩,⟨Z2700,(R (R (R Z6071 u6 6) u70 70) u104 104),Z2700,Z2700⟩⟩,⟨⟨Z185,Z3823,Z185,Z185⟩,⟨(R Z1226 u8 8),Z4528,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u57 Z2076 57),Z5165,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2884 u52 52),(R (R (R Z6730 u6 6) u70 70) u128 128),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4038 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),Z4664,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2290 37),Z5568,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3112 57),(R (R Z6929 u6 6) u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z776,Z4184,Z776,Z776⟩,⟨Z1553,(R Z4790 u8 8),Z1553,Z1553⟩,⟨Z2551,Z5788,Z2551,Z2551⟩,⟨Z3279,Z7135,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7815 u104 104),(R u65 Z31 65)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z4418,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u37 Z1879 37),Z5084,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2764,(R (R (R Z6100 u6 6) u70 70) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4562,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 Z2150 110),Z5192,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u121 Z2933 121),Z6824,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4078,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1429 91),Z4696,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u110 Z2366 110),Z5613,(R u110 Z2366 110),(R u110 Z2366 110)⟩,⟨Z3160,(R (R Z6977 u6 6) u70 70),Z3160,Z3160⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4222,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1592 91),(R Z4848 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2580 116),Z5869,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3337,Z7229,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,⟨(R u21 Z1152 21),Z4452,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1903 101),Z5120,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2806,Z6454,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z415 1),Z3891,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1345,Z4598,Z1345,Z1345⟩,⟨(R u108 Z2198 108),Z5312,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2953 57),Z6875,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z666,Z4114,Z666,Z666⟩,⟨Z1503,Z4726,Z1503,Z1503⟩,⟨Z2389,Z5709,Z2389,Z2389⟩,⟨(R Z3206 u128 128),(R (R (R Z7000 u6 6) u70 70) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z930 u86 86),Z4262,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z4885 u8 8),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2624 116),Z6024,(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3413,(R Z7342 u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3757,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1194,Z4494,Z1194,Z1194⟩,⟨(R u101 Z1995 101),Z5139,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2855,(R Z6624 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z483,(R Z4006 u8 8),Z483,Z483⟩,⟨(R u91 Z1380 91),Z4630,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2262 108),Z5371,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6905 u6 6) u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z726 16),Z4150,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1523,(R Z4762 u8 8),Z1523,Z1523⟩,⟨Z2433,Z5749,Z2433,Z2433⟩,⟨(R Z3262 u128 128),Z7037,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u91 Z977 91),Z4294,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1760,Z4917,Z1760,Z1760⟩,⟨(R u116 Z2684 116),(R (R Z6055 u6 6) u70 70),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3514,Z7529,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7761,(R u65 Z19 65)⟩,⟨(R u116 Z1025 116),Z4394,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1831,Z5063,Z1831,Z1831⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6084 u6 6) u70 70),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z190,Z3830,Z190,Z190⟩,⟨Z1235,Z4536,Z1235,Z1235⟩,⟨Z2112,Z5172,Z2112,Z2112⟩,⟨(R u116 Z2898 116),Z6745,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4046 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),Z4672,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2299 u46 46),Z5584,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R u57 Z3124 57),(R (R Z6948 u6 6) u70 70),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u16 Z783 16),Z4192,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1564 27),(R Z4814 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2562 u52 52),Z5819,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3283,Z7164,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3658,(R Z7848 u128 128),(R u1 Z37 1)⟩,⟨(R u22 (R u21 Z1097 21) 22),Z4426,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u101 Z1890 101),Z5102,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2774 u38 38),(R Z6201 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z350,Z3870,Z350,Z350⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4574,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2157 108),Z5251,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2939 121),Z6829,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4088,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u21 Z1455 21),Z4704,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u110 Z2370 110),Z5659,(R u110 Z2370 110),(R u110 Z2370 110)⟩,⟨Z3180,(R (R Z6982 u6 6) u70 70),Z3180,Z3180⟩⟩,⟨⟨(R u65 Z866 65),Z4232,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,(R Z4853 u8 8),Z1606,Z1606⟩,⟨Z2585,(R (R Z5953 u6 6) u70 70),Z2585,Z2585⟩,⟨Z3352,Z7243,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1162 21),Z4460,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z5125,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2821,Z6495,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z443 65),(R Z3980 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1351,Z4606,Z1351,Z1351⟩,⟨Z2222,Z5342,Z2222,Z2222⟩,⟨(R u121 Z2973 121),(R (R Z6885 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,⟨Z1507,(R Z4734 u8 8),Z1507,Z1507⟩,⟨Z2401,Z5718,Z2401,Z2401⟩,⟨Z3220,(R (R Z7007 u6 6) u70 70),Z3220,Z3220⟩⟩,⟨⟨(R Z934 u86 86),Z4270,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4898 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,(R (R Z6032 u6 6) u70 70),Z2639,Z2639⟩,⟨Z3437,Z7357,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3780,Z141,Z141⟩,⟨(R Z1198 u85 85),Z4504,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1999 101),Z5145,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2859,(R (R Z6713 u6 6) u70 70),Z2859,Z2859⟩⟩,⟨⟨Z498,(R Z4014 u8 8),Z498,Z498⟩,⟨(R u91 Z1384 91),Z4640,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2266 108),Z5392,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z6909 u6 6) u70 70) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4160,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1532,(R Z4772 u8 8),Z1532,Z1532⟩,⟨(R u16 Z2444 16),Z5760,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3267,Z7051,Z3267,Z3267⟩⟩,⟨⟨Z985,Z4302,Z985,Z985⟩,⟨Z1765,Z4951,Z1765,Z1765⟩,⟨(R u116 Z2688 116),(R (R Z6059 u6 6) u70 70),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3536,(R Z7565 u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3599,(R Z7773 u104 104),(R u65 Z23 65)⟩,⟨Z1029,Z4402,Z1029,Z1029⟩,⟨(R u116 Z1847 116),Z5069,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6092 u6 6) u70 70),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3840,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1245,Z4544,Z1245,Z1245⟩,⟨(R (R Z2138 u44 44) u46 46),Z5180,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u57 Z2917 57),Z6774,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z560,Z4054,Z560,Z560⟩,⟨(R u91 Z1421 91),Z4680,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z5596,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u121 Z3137 121),(R (R Z6954 u6 6) u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z790 16),Z4204,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1571 27),(R Z4822 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2567 u52 52),Z5843,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3288,(R Z7171 u128 128),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 (R u21 Z1104 21) 22),Z4434,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u101 Z1894 101),Z5107,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2790,Z6276,Z2790,Z2790⟩⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),Z3876,(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨Z1307,Z4582,Z1307,Z1307⟩,⟨(R u110 Z2162 110),Z5267,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u121 Z2945 121),Z6843,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z618,Z4098,Z618,Z618⟩,⟨(R Z1494 u85 85),Z4712,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u110 Z2376 110),Z5668,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R Z3184 u46 46),(R (R Z6989 u6 6) u70 70),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨(R u22 Z894 22),Z4242,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u16 Z1625 16),(R Z4858 u8 8),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2594,Z5990,Z2594,Z2594⟩,⟨Z3359,(R Z7257 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1168,Z4468,Z1168,Z1168⟩,⟨(R u37 Z1961 37),Z5129,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2830,(R Z6540 u104 104),Z2830,Z2830⟩⟩,⟨⟨Z463,(R Z3986 u8 8),Z463,Z463⟩,⟨Z1355,Z4614,Z1355,Z1355⟩,⟨(R u108 Z2254 108),Z5355,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2977 121),(R (R Z6891 u6 6) u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z683 16),Z4134,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u22 Z1511 22),(R Z4747 u8 8),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2407,Z5734,Z2407,Z2407⟩,⟨Z3236,(R (R (R Z7014 u6 6) u70 70) u104 104),Z3236,Z3236⟩⟩,⟨⟨(R u27 Z945 27),Z4278,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4902 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2676 116),(R (R Z6038 u6 6) u70 70),(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3469,Z7509,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3786,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u22 Z1203 22),Z4512,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R Z2032 u38 38),Z5153,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2867,(R (R Z6719 u6 6) u70 70),Z2867,Z2867⟩⟩,⟨⟨Z506,(R Z4022 u8 8),Z506,Z506⟩,⟨(R u91 Z1389 91),Z4648,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2270 108),Z5414,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R (R Z6916 u6 6) u70 70) u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z765,Z4168,Z765,Z765⟩,⟨Z1542,(R Z4780 u8 8),Z1542,Z1542⟩,⟨Z2488,Z5773,Z2488,Z2488⟩,⟨Z3271,Z7090,Z3271,Z3271⟩⟩,⟨⟨Z1006,Z4310,Z1006,Z1006⟩,⟨Z1788,Z5002,Z1788,Z1788⟩,⟨(R u116 Z2692 116),(R (R Z6063 u6 6) u70 70),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3550,Z7650,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,Z7789,(R u65 Z27 65)⟩,⟨(R u116 Z1033 116),Z4410,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5075,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u101 Z2738 101),(R (R Z6096 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3859,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1249 u86 86),Z4552,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R (R Z2143 u44 44) u46 46),Z5187,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u57 Z2929 57),Z6801,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 Z576 16),Z4068,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1425 91),Z4688,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),Z5602,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3144 121),(R (R Z6971 u6 6) u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4212,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1585 91),(R Z4840 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2574,Z5850,Z2574,Z2574⟩,⟨Z3321,Z7185,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3692,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1113 22),Z4444,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u101 Z1898 101),Z5113,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2802 u86 86),Z6368,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),Z3882,(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨Z1329,Z4590,Z1329,Z1329⟩,⟨(R Z2193 u44 44),Z5297,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2949 57),Z6853,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4107,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),Z4719,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u110 Z2380 110),Z5702,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u110 Z3201 110),(R (R (R Z6993 u6 6) u70 70) u104 104),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z911,Z4250,Z911,Z911⟩,⟨(R Z1653 u80 80),(R Z4876 u8 8),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2618 u52 52),(R Z5998 u104 104),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3386,Z7285,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3752,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1182,Z4480,Z1182,Z1182⟩,⟨(R u37 Z1971 37),Z5135,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2841,(R Z6572 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z475,(R Z3998 u8 8),Z475,Z475⟩,⟨(R u27 Z1364 27),Z4622,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2258 108),Z5361,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2981 121),(R (R Z6898 u6 6) u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u110 Z716 110),Z4142,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u22 Z1517 22),(R Z4756 u8 8),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2429,Z5739,Z2429,Z2429⟩,⟨Z3257,(R (R (R Z7030 u6 6) u70 70) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u91 Z967 91),Z4286,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1734 u38 38),Z4908,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2680 116),(R (R Z6047 u6 6) u70 70),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3475,Z7519,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z175,Z3792,Z175,Z175⟩,⟨Z1210,Z4520,Z1210,Z1210⟩,⟨(R (R Z2037 u8 8) u38 38),Z5161,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2874,(R (R (R Z6723 u6 6) u70 70) u104 104),Z2874,Z2874⟩⟩,⟨⟨Z510,(R Z4030 u8 8),Z510,Z510⟩,⟨(R u91 Z1393 91),Z4656,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2274 108),Z5539,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z6922 u6 6) u70 70),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z772 u80 80),Z4176,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1549,(R Z4785 u8 8),Z1549,Z1549⟩,⟨(R u121 Z2529 121),Z5784,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3275,(R Z7117 u128 128),Z3275,Z3275⟩⟩,⟨⟨(R Z1013 u52 52),Z4374,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1813,Z5038,Z1813,Z1813⟩,⟨(R u116 Z2696 116),(R (R Z6067 u6 6) u70 70),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3569,Z7694,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3577,Z7736,(R u1 Z11 1)⟩,⟨(R u116 Z1019 116),Z4384,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1819,Z5057,Z1819,Z1819⟩,⟨(R u37 Z2703 37),(R (R (R Z6072 u6 6) u70 70) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z186,Z3824,Z186,Z186⟩,⟨Z1232,Z4530,Z1232,Z1232⟩,⟨(R u121 Z2093 121),Z5168,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u116 Z2886 116),Z6738,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4040 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1398 27),Z4666,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),Z5581,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3116 57),(R (R Z6930 u6 6) u70 70),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u16 Z778 16),Z4186,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1554 27),(R Z4793 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2558,Z5798,Z2558,Z2558⟩,⟨Z3280,(R Z7137 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R (R Z7816 u104 104) u128 128),(R u65 Z32 65)⟩,⟨(R u22 (R u21 Z1047 21) 22),Z4420,(R u22 (R u21 Z1047 21) 22),(R u22 (R u21 Z1047 21) 22)⟩,⟨(R u37 Z1885 37),Z5085,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u22 Z2766 22),Z6116,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z347,Z3864,Z347,Z347⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4564,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z5194,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u121 Z2934 121),Z6826,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z593,Z4080,Z593,Z593⟩,⟨(R u91 Z1430 91),Z4698,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u110 Z2367 110),Z5616,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3167,(R (R Z6979 u6 6) u70 70),Z3167,Z3167⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4224,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1596 91),(R Z4849 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2581 116),Z5870,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3339,(R Z7230 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,Z4454,Z1158,Z1158⟩,⟨(R u101 Z1904 101),Z5121,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2811,Z6456,Z2811,Z2811⟩⟩,⟨⟨(R u65 Z434 65),(R Z3974 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z4600,Z1347,Z1347⟩,⟨(R u108 Z2201 108),Z5328,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2954 57),Z6881,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z668,Z4116,Z668,Z668⟩,⟨Z1504,Z4728,Z1504,Z1504⟩,⟨Z2392,Z5710,Z2392,Z2392⟩,⟨Z3211,(R (R (R Z7001 u6 6) u70 70) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z931 u86 86),Z4264,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z4888 u8 8),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2626 116),(R (R Z6029 u6 6) u70 70),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3417,Z7343,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1195 u85 85),Z4498,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1996 101),Z5141,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2856,Z6678,Z2856,Z2856⟩⟩,⟨⟨Z485,(R Z4008 u8 8),Z485,Z485⟩,⟨(R u91 Z1381 91),Z4634,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2263 108),Z5375,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6906 u6 6) u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4154,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1527,(R Z4765 u8 8),Z1527,Z1527⟩,⟨Z2434,Z5750,Z2434,Z2434⟩,⟨Z3263,Z7039,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z979 91),Z4296,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1761,Z4918,Z1761,Z1761⟩,⟨(R u116 Z2685 116),(R (R Z6056 u6 6) u70 70),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3515,(R Z7530 u128 128),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7766,(R u65 Z20 65)⟩,⟨Z1026,Z4396,Z1026,Z1026⟩,⟨(R (R Z1843 u44 44) u52 52),Z5065,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u37 Z2712 37),(R (R Z6089 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z191,Z3833,Z191,Z191⟩,⟨Z1236,Z4538,Z1236,Z1236⟩,⟨Z2117,Z5175,Z2117,Z2117⟩,⟨(R (R Z2909 u104 104) u128 128),Z6755,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4048 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1402 27),Z4674,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z5587,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3129,(R (R Z6949 u6 6) u70 70),Z3129,Z3129⟩⟩,⟨⟨(R u16 Z784 16),Z4198,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1565 27),(R Z4815 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2563 u52 52),Z5820,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3284,Z7165,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R Z7852 u128 128),(R u1 Z38 1)⟩,⟨(R u22 (R u21 Z1099 21) 22),Z4428,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R u101 Z1891 101),Z5103,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2780,(R Z6202 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z352,Z3873,Z352,Z352⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4576,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2158 108),Z5254,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2940 121),Z6830,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4090,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1470,Z4706,Z1470,Z1470⟩,⟨(R u110 Z2371 110),Z5660,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨(R Z3181 u46 46),(R (R Z6983 u6 6) u70 70),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R Z878 u85 85),Z4234,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u16 Z1616 16),(R Z4854 u8 8),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2586,(R (R Z5954 u6 6) u70 70),Z2586,Z2586⟩,⟨Z3353,Z7245,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1163 21),Z4462,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1958,Z5126,Z1958,Z1958⟩,⟨Z2824,Z6534,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z450 65),(R Z3982 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1352,Z4608,Z1352,Z1352⟩,⟨(R u108 Z2250 108),Z5343,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2974 121),(R (R Z6887 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4124,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u22 Z1508 22),(R Z4737 u8 8),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2403,Z5721,Z2403,Z2403⟩,⟨Z3221,(R (R (R Z7008 u6 6) u70 70) u128 128),Z3221,Z3221⟩⟩,⟨⟨(R Z935 u86 86),Z4272,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4899 u8 8),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2646,(R (R Z6033 u6 6) u70 70),Z2646,Z2646⟩,⟨Z3441,(R Z7362 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z161,Z3782,Z161,Z161⟩,⟨(R Z1200 u85 85),Z4506,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2000 101),Z5147,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2861,(R (R Z6714 u6 6) u70 70),Z2861,Z2861⟩⟩,⟨⟨Z499,(R Z4016 u8 8),Z499,Z499⟩,⟨(R u91 Z1385 91),Z4642,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2267 108),Z5399,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6912 u6 6) u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z739,Z4162,Z739,Z739⟩,⟨Z1533,(R Z4775 u8 8),Z1533,Z1533⟩,⟨(R u16 Z2445 16),Z5767,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3268,Z7056,Z3268,Z3268⟩⟩,⟨⟨Z989,Z4304,Z989,Z989⟩,⟨Z1773,Z4980,Z1773,Z1773⟩,⟨(R u116 Z2689 116),(R (R Z6060 u6 6) u70 70),(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3538,Z7633,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7774 u104 104),(R u65 Z24 65)⟩,⟨(R u116 Z1030 116),Z4404,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5071,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u101 Z2729 101),(R (R Z6093 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3841,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1246,Z4546,Z1246,Z1246⟩,⟨(R (R Z2139 u44 44) u46 46),Z5181,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u57 Z2923 57),Z6796,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z565,Z4058,Z565,Z565⟩,⟨(R u91 Z1422 91),Z4682,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2313 101),Z5598,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3138 121),(R (R Z6956 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z796 16),Z4206,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1572 27),(R Z4823 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2568 116),Z5847,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3289,Z7174,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1106 22),Z4436,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u101 Z1895 101),Z5108,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2791,Z6358,Z2791,Z2791⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3879,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1319,Z4584,Z1319,Z1319⟩,⟨Z2170,Z5270,Z2170,Z2170⟩,⟨Z2946,Z6846,Z2946,Z2946⟩⟩,⟨⟨Z621,Z4100,Z621,Z621⟩,⟨(R Z1495 u85 85),Z4714,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u110 Z2377 110),Z5670,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u110 Z3192 110),(R (R Z6990 u6 6) u70 70),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R u22 Z896 22),Z4244,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u16 Z1626 16),(R Z4861 u8 8),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2606,Z5993,Z2606,Z2606⟩,⟨Z3382,Z7263,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1173,Z4470,Z1173,Z1173⟩,⟨(R u37 Z1962 37),Z5131,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2831,Z6552,Z2831,Z2831⟩⟩,⟨⟨Z466,(R Z3988 u8 8),Z466,Z466⟩,⟨Z1356,Z4616,Z1356,Z1356⟩,⟨(R u108 Z2255 108),Z5356,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2978 121),(R (R Z6892 u6 6) u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z703,Z4136,Z703,Z703⟩,⟨Z1512,(R Z4751 u8 8),Z1512,Z1512⟩,⟨Z2414,Z5735,Z2414,Z2414⟩,⟨Z3237,(R (R (R (R Z7015 u6 6) u70 70) u104 104) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u27 Z951 27),Z4280,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1712,(R Z4903 u8 8),Z1712,Z1712⟩,⟨(R u116 Z2677 116),(R (R Z6040 u6 6) u70 70),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3470,Z7512,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3787,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u22 Z1205 22),Z4514,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5155,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2868,(R (R Z6720 u6 6) u70 70),Z2868,Z2868⟩⟩,⟨⟨Z507,(R Z4024 u8 8),Z507,Z507⟩,⟨(R u91 Z1390 91),Z4650,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2271 108),Z5415,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3074 u52 52),(R (R Z6918 u6 6) u70 70),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z768,Z4170,Z768,Z768⟩,⟨Z1545,(R Z4781 u8 8),Z1545,Z1545⟩,⟨(R u57 Z2490 57),Z5778,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3272,Z7108,Z3272,Z3272⟩⟩,⟨⟨Z1010,Z4312,Z1010,Z1010⟩,⟨Z1791,Z5003,Z1791,Z1791⟩,⟨(R u116 Z2693 116),(R (R Z6064 u6 6) u70 70),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3563,(R Z7652 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R Z7795 u128 128),(R u65 Z28 65)⟩,⟨(R u116 Z1034 116),Z4412,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z1859 108),Z5076,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2740 101),(R (R (R Z6097 u6 6) u70 70) u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3860,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1250 u86 86),Z4554,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z5188,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u121 Z2930 121),Z6819,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 Z577 16),Z4070,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1426 91),Z4690,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),Z5604,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3149 121),(R (R Z6972 u6 6) u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4214,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1586 91),(R Z4842 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2577,Z5851,Z2577,Z2577⟩,⟨Z3327,Z7186,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3694,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 (R Z1121 u6 6) 22),Z4446,(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨(R u101 Z1899 101),Z5114,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2803 u86 86),(R Z6370 u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1330,Z4592,Z1330,Z1330⟩,⟨(R Z2194 u44 44),Z5307,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2950 57),Z6854,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4108,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,Z4720,Z1500,Z1500⟩,⟨(R u110 Z2381 110),Z5703,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3202,(R (R Z6996 u6 6) u70 70),Z3202,Z3202⟩⟩,⟨⟨Z918,Z4252,Z918,Z918⟩,⟨(R Z1654 u128 128),(R Z4879 u8 8),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2619 u52 52),(R Z6000 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3388,Z7315,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3754,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1183,Z4486,Z1183,Z1183⟩,⟨(R u37 Z1972 37),Z5136,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,Z6584,Z2850,Z2850⟩⟩,⟨⟨Z478,(R Z4000 u8 8),Z478,Z478⟩,⟨(R u27 Z1377 27),Z4624,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2259 108),Z5362,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2982 121),(R (R Z6899 u6 6) u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4144,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u22 Z1518 22),(R Z4757 u8 8),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2430,Z5741,Z2430,Z2430⟩,⟨(R Z3258 u128 128),(R (R Z7034 u6 6) u70 70),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u91 Z970 91),Z4288,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1735 u38 38),Z4910,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2681 116),(R (R Z6048 u6 6) u70 70),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3508,(R Z7523 u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z178,Z3810,Z178,Z178⟩,⟨(R u22 Z1212 22),Z4522,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2064,Z5162,Z2064,Z2064⟩,⟨Z2875,(R (R Z6726 u6 6) u70 70),Z2875,Z2875⟩⟩,⟨⟨Z511,(R Z4032 u8 8),Z511,Z511⟩,⟨Z1394,Z4658,Z1394,Z1394⟩,⟨(R u108 Z2275 108),Z5540,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z6923 u6 6) u70 70),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z773 u80 80),Z4178,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1550 u86 86),(R Z4787 u8 8),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2537,Z5785,Z2537,Z2537⟩,⟨Z3276,Z7118,Z3276,Z3276⟩⟩,⟨⟨(R Z1014 u52 52),Z4376,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1814,Z5039,Z1814,Z1814⟩,⟨(R u116 Z2697 116),(R (R Z6068 u6 6) u70 70),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3570,Z7702,Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35719 ok35719)
