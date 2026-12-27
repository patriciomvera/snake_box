import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s35102 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138551888470140) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 1116998268758130752) (lf 101716168319113) (lf 101716168319113)) (node (lf 123159329734856) (lf 7674485120582419595272) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007219) (lf 8117504244514963456060) (lf 2007219) (lf 2007219))) (node (node (lf 2953019405) (lf 13423296570) (lf 2953019405) (lf 2953019405)) (node (lf 1482931) (lf 135804450734131) (lf 1482931) (lf 1482931)) (node (lf 123709890928797) (lf 8190993956846249820172) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889492573) (lf 8781695136252470034526) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 405355854179819538) (lf 8264852999531353325596) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 35738222026797) (lf 738668407637180430) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 8191048001141289992206) (lf 1876069) (lf 1876069)) (lf 70926084087873)) (node (node (lf 123158188490904) (lf 900822191598682156) (lf 123158188490904) (lf 123158188490904)) (node (lf 2105537) (lf 1071960072789655603) (lf 2105537) (lf 2105537)) (node (lf 1117020816129196200) (lf 8191246166121964421146) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 12483387450))) (node (node (node (lf 1597587) (lf 1144037463741677664) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1026943873765376096) (lf 1417261) (lf 1417261)) (node (lf 16376365269) (lf 6936714436824497684488) (lf 16376365269) (lf 16376365269)) (node (lf 8389566565) (lf 9445777904215524180028) (lf 8389566565) (lf 8389566565))) (node (node (lf 783713206178758790) (lf 15436677222) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516135) (lf 1112497968739041288) (lf 516135) (lf 516135)) (node (lf 69825364451359) (lf 7305649320498383061004) (lf 69825364451359) (lf 69825364451359)) (lf 141304224522429)) (node (node (lf 6241361933) (lf 9297996768450533867548) (lf 6241361933) (lf 6241361933)) (node (lf 68723570810925) (lf 846761396367941658) (lf 68723570810925) (lf 68723570810925)) (node (lf 1062977070778040484) (lf 8191201123528620867598) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 1157563659344150720)) (node (node (lf 450384154677518370) (lf 1144008871808729132) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 128106595147913) (lf 999913478498795600) (lf 128106595147913) (lf 128106595147913)) (node (lf 558507933760831588) (lf 8707863086577828479002) (lf 558507933760831588) (lf 558507933760831588)) (lf 116558434230296))) (node (node (node (lf 11208302727) (lf 13423050780) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 117661972168790) (lf 15906218125) (lf 15906218125)) (node (lf 6443155480) (lf 9445579717244617195528) (lf 6443155480) (lf 6443155480)) (node (lf 2089207) (lf 8707863110767084290118) (lf 2089207) (lf 2089207))) (node (node (lf 3557007385) (lf 136354475212896) (lf 3557007385) (lf 3557007385)) (node (lf 9076653869361316282518) (lf 806222408020246540) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465621446814) (lf 7674737324360576057356) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304358985967)) (node (node (lf 10551960982613777367054) (lf 1035913683719208988) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9298023808194401632412) (lf 936847139790258212) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407143297191) (lf 8560280120191559106574) (lf 131407143297191) (lf 131407143297191)) (lf 3522881)) (node (node (lf 6641602578041397330052) (lf 1026919678603984948) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794243) (lf 1071977664975962163) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 7674737337554715590692) (lf 1957999) (lf 1957999)) (lf 1144000076588236828))) (node (node (node (lf 92919001325701) (lf 13423181868) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176664227982) (lf 1144037459111051360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967070931) (lf 8781641045777941495816) (lf 14967070931) (lf 14967070931)) (node (lf 8389615707) (lf 9445732879214366670928) (lf 8389615707) (lf 8389615707))) (node (node (lf 7895918115861830975622) (lf 954862087250018328) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 1112510063635562508) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490641) (lf 8781641047976964751372) (lf 141302345490641) (lf 141302345490641)) (lf 70927023841345)) (node (node (lf 8191210140077751713934) (lf 1117002670025932840) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 891816085010481203) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642281) (lf 8117306067439661121562) (lf 66528037642281) (lf 66528037642281)) (lf 3449251)) (node (node (lf 8486285992611741450374) (lf 1144016568390123578) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465167) (lf 1153051258992459884) (lf 5436465167) (lf 5436465167)) (node (lf 62129856913489) (lf 8707863092075386617892) (lf 62129856913489) (lf 62129856913489)) (lf 109964250529850)))) (node (node (node (node (lf 1106053) (lf 125358554243172) (lf 1106053) (lf 1106053)) (node (lf 15637881001) (lf 9372062987713613070400) (lf 15637881001) (lf 15637881001)) (node (lf 49483795292178) (lf 8707502788712033533960) (lf 49483795292178) (lf 49483795292178)) (node (lf 2023603) (lf 8781587031169715273788) (lf 2023603) (lf 2023603))) (node (node (lf 774704907278172292) (lf 12483166266) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482805) (lf 630578718045208584) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811344076) (lf 9445372553860781031436) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68726792364093) (lf 8781713156148537688168) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8043492070650799079562) (lf 756690506821730332) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504349) (lf 936847138313863182) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930430971941) (lf 6936714440123032567822) (lf 59930430971941) (lf 59930430971941)) (lf 141304359002305)) (node (node (lf 11208532131) (lf 8412580083304722071596) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1153057306910392380) (lf 1630279) (lf 1630279)) (node (lf 893035) (lf 8117504225823265783834) (lf 893035) (lf 893035)) (lf 1638595))) (node (node (node (lf 11074084997) (lf 138551552344176) (lf 11074084997) (lf 11074084997)) (node (lf 4094009357) (lf 125357748256868) (lf 4094009357) (lf 4094009357)) (node (lf 118211661586583) (lf 8191093033839028895752) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114389) (lf 8117504250012521594950) (lf 16712114389) (lf 16712114389))) (node (node (lf 783713206178758790) (lf 17047289982) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515687) (lf 990890333439754248) (lf 1515687) (lf 1515687)) (node (lf 4649011904371877330974) (lf 8560027917512914272268) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 139104127525053)) (node (node (lf 12684861595) (lf 109961632677916) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472891) (lf 990890334647713818) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 9445579720543152078862) (lf 1892455) (lf 1892455)) (lf 3375401)) (node (node (lf 99517145063587) (lf 8264979113515059462196) (lf 99517145063587) (lf 99517145063587)) (node (lf 1044949476249747592) (lf 1112518864292118608) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 558507933760782380) (lf 9445777885523826507802) (lf 558507933760782380) (lf 558507933760782380)) (lf 810733704162213916))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884109) (lf 123159530307680) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376104027) (lf 8707754990291166740488) (lf 6376104027) (lf 6376104027)) (node (lf 8658034793) (lf 9445777909713082318918) (lf 8658034793) (lf 8658034793))) (node (node (lf 3489890322) (lf 15301738596) (lf 3489890322) (lf 3489890322)) (node (lf 4362543145) (lf 1112473779751305228) (lf 4362543145) (lf 4362543145)) (node (lf 53332690051153) (lf 8707754992490189996044) (lf 53332690051153) (lf 53332690051153)) (lf 141304358756543)) (node (node (lf 14966579355) (lf 9298275991627431346204) (lf 14966579355) (lf 14966579355)) (node (lf 4362592315) (lf 999897534573559844) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266164902) (lf 8560289127390813863950) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391845)) (node (node (lf 8412526040113556504708) (lf 864793390553235514) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925259) (lf 1044957166320730163) (lf 1925259) (lf 1925259)) (node (lf 4649083970763082022958) (lf 8707755005684329529380) (lf 4649083970763082022958) (lf 4649083970763082022958)) (lf 1026927928699289640))) (node (node (node (lf 756688309476966532) (lf 136351119769646) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12953428137) (lf 9150621013826612281444) (lf 12953428137) (lf 12953428137)) (node (lf 16846119067) (lf 8781650052977196253192) (lf 16846119067) (lf 16846119067)) (node (lf 16980599003) (lf 8781713142954398154832) (lf 16980599003) (lf 16980599003))) (node (node (lf 204809) (lf 1008916277895102488) (lf 204809) (lf 204809)) (node (lf 1531963) (lf 1044933529236733964) (lf 1531963) (lf 1531963)) (node (lf 15101305041) (lf 8781650055176219508748) (lf 15101305041) (lf 15101305041)) (lf 70927023743073)) (node (node (lf 12953313433) (lf 9150611973642008690728) (lf 12953313433) (lf 12953313433)) (node (lf 1581121) (lf 990895278289027123) (lf 1581121) (lf 1581121)) (node (lf 128108608659657) (lf 8781388854094412939290) (lf 128108608659657) (lf 128108608659657)) (lf 3539325)) (node (node (lf 10920940888539839889416) (lf 1117002671636545600) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449862223) (lf 6051162634893771505672) (lf 7449862223) (lf 7449862223)) (node (lf 70926084186193) (lf 8781695104366632828964) (lf 70926084186193) (lf 70926084186193)) (lf 107215269527616)))) (node (node (node (node (lf 1597573) (lf 136353670520952) (lf 1597573) (lf 1597573)) (node (lf 3154485283) (lf 126458065911910) (lf 3154485283) (lf 3154485283)) (node (lf 14698602707) (lf 6936669400828223897608) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 8707854098070271393852) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980775231620) (lf 12885819456) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 846777897163571364) (lf 806222407751811080) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9298154428528259072156) (lf 7674539165976971395084) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139105067180253)) (node (node (lf 1286173) (lf 7084324429206577840156) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 1112510063769780238) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304280612) (lf 8191093037137563779086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304224751841)) (node (node (lf 1351717) (lf 116561655726124) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 1112510067527876678) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 8781587012478017601562) (lf 16846266603) (lf 16846266603)) (lf 15033983072))) (node (node (node (lf 1006706695) (lf 1135043458626453624) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723173) (lf 1117019164847833190) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108003719927611542) (lf 9445471630853560107016) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549813) (lf 8781587036667273412678) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812127763) (lf 16644735096) (lf 1812127763) (lf 1812127763)) (node (lf 1466535) (lf 1044933528968298504) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 7305757406889440149516) (lf 140202833862871) (lf 140202833862871)) (lf 9445872513899808129212)) (node (node (lf 121508719730843) (lf 116558702444572) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021037) (lf 1112518860668239898) (lf 139100906021037) (lf 139100906021037)) (node (lf 61029808136231) (lf 9445624756539425865742) (lf 61029808136231) (lf 61029808136231)) (lf 3440943)) (node (node (lf 95119098552453) (lf 9297996781644673400884) (lf 95119098552453) (lf 95119098552453)) (node (lf 745551) (lf 1153035865829670992) (lf 745551) (lf 745551)) (node (lf 139104127590573) (lf 7305757420083579682852) (lf 139104127590573) (lf 139104127590573)) (lf 109964250284060))) (node (node (node (lf 21991843241990) (lf 13423149096) (lf 21991843241990) (lf 21991843241990)) (node (lf 11142328850567594819598) (lf 1135032464651026532) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6376087579) (lf 8191291192222633558024) (lf 6376087579) (lf 6376087579)) (node (lf 136905641238713) (lf 8191345275000580702288) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10671562903) (lf 16643981424) (lf 10671562903) (lf 10671562903)) (node (lf 8120639513) (lf 1112492471449255948) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329681) (lf 8191291194421656813580) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099734106302)) (node (node (lf 14966579343) (lf 8412490009113151242280) (lf 14966579343) (lf 14966579343)) (node (lf 4228243487) (lf 1044925281490239524) (lf 4228243487) (lf 4228243487)) (node (lf 66527500755045) (lf 8707908115977032499214) (lf 66527500755045) (lf 66527500755045)) (lf 3482023)) (node (node (lf 6912598055) (lf 1035937877941076026) (lf 6912598055) (lf 6912598055)) (node (lf 14027432077) (lf 1062977062656868403) (lf 14027432077) (lf 14027432077)) (node (lf 131407344877742) (lf 8707800041680603316260) (lf 131407344877742) (lf 131407344877742)) (lf 116561320198190))) (node (node (node (lf 900812294652502150) (lf 14228553780) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12886327468) (lf 1135043453861691504) (lf 12886327468) (lf 12886327468)) (node (lf 68725987057693) (lf 9445795890026731372552) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816699) (lf 8781650099156684619868) (lf 17114816699) (lf 17114816699))) (node (node (lf 1269787) (lf 1135017067461705752) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 1112518859728715788) (lf 138001394393243) (lf 138001394393243)) (node (lf 6913040483) (lf 9445777877827245113356) (lf 6913040483) (lf 6913040483)) (lf 70926889590881)) (node (node (lf 15100780697) (lf 1144006672785473576) (lf 15100780697) (lf 15100780697)) (node (lf 1581247) (lf 999902483382517820) (lf 1581247) (lf 1581247)) (node (lf 128108608430249) (lf 8117414153830718210074) (lf 128108608430249) (lf 128108608430249)) (lf 3473791)) (node (node (lf 92919941079177) (lf 116561118363712) (lf 92919941079177) (lf 92919941079177)) (node (lf 61579094270030) (lf 8117197971152999383048) (lf 61579094270030) (lf 61579094270030)) (node (lf 13577380161132188991568) (lf 9445804912619148918820) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 1135014321366990912)))) (node (node (node (node (lf 1597575) (lf 123158389456992) (lf 1597575) (lf 1597575)) (node (lf 58277203640354) (lf 1008923977697722454) (lf 58277203640354) (lf 58277203640354)) (node (lf 14765695186) (lf 8191047997842755108872) (lf 14765695186) (lf 14765695186)) (node (lf 2007157) (lf 8707863105269526151228) (lf 2007157) (lf 2007157))) (node (node (lf 42884040613894) (lf 1736904) (lf 42884040613894) (lf 42884040613894)) (node (lf 1098981675319574692) (lf 738665113665699848) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 69825498701911) (lf 8707556834106585333772) (lf 69825498701911) (lf 69825498701911)) (lf 141304224719069)) (node (node (lf 33537051025421) (lf 7084360458003596869660) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221912093) (lf 1071955127135223822) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307766132901) (lf 9445471634152094990350) (lf 130307766132901) (lf 130307766132901)) (lf 1157564759124410592)) (node (node (lf 55528357437477) (lf 8412724198492798189612) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035937878814244998) (lf 1153057307581481030) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 8707854079378573721626) (lf 1941613) (lf 1941613)) (lf 1597552))) (node (node (node (lf 4764917767) (lf 139648178307096) (lf 4764917767) (lf 4764917767)) (node (lf 11611185293) (lf 1135043458961997944) (lf 11611185293) (lf 11611185293)) (node (lf 6510272537) (lf 8191201120230085984264) (lf 6510272537) (lf 6510272537)) (node (lf 991351) (lf 8707854103567829532742) (lf 991351) (lf 991351))) (node (node (lf 945853788618670227) (lf 126458199326806) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 2023615) (lf 1062924286836965384) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 8560136003903971360780) (lf 140202699579551) (lf 140202699579551)) (lf 70927023726687)) (node (node (lf 121508719730829) (lf 9371909845535072895004) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905906333) (lf 846775147242684452) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407277777095) (lf 8707800029585975410702) (lf 131407277777095) (lf 131407277777095)) (lf 3424567)) (node (node (lf 125905424130181) (lf 116561655791668) (lf 125905424130181) (lf 125905424130181)) (node (lf 1679555) (lf 1044956067815817308) (lf 1679555) (lf 1679555)) (node (lf 1067481769849749676) (lf 8560136017098110894116) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1116978478823964700))) (node (node (node (lf 2684551177) (lf 136350717116456) (lf 2684551177) (lf 2684551177)) (node (lf 16040583343) (lf 1135043459767304312) (lf 16040583343) (lf 16040583343)) (node (lf 14967087323) (lf 9445669789237164769288) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284664) (lf 9445723872015111913552) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 139654620758136) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 936847138179645452) (lf 16711622837) (lf 16711622837)) (node (lf 8657838161) (lf 9445669791436188024844) (lf 8657838161) (lf 8657838161)) (lf 2105473)) (node (node (lf 122606218076303) (lf 116561655693352) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 1071946878650048548) (lf 12953575583) (lf 12953575583)) (node (lf 66527500754985) (lf 9445795893325266255886) (lf 66527500754985) (lf 66527500754985)) (lf 3539315)) (node (node (lf 15503515811) (lf 9298167921729048674362) (lf 15503515811) (lf 15503515811)) (node (lf 1062970472298815628) (lf 1112519965414375528) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 62129856946281) (lf 8707854084876131860516) (lf 62129856946281) (lf 62129856946281)) (lf 116561320247348))) (node (node (node (lf 1269899) (lf 136351522422836) (lf 1269899) (lf 1269899)) (node (lf 434227) (lf 135800021213210) (lf 434227) (lf 434227)) (node (lf 68175962783772) (lf 6936615359831718608908) (lf 68175962783772) (lf 68175962783772)) (node (lf 2072701) (lf 9445777921807710224476) (lf 2072701) (lf 2072701))) (node (node (lf 50031738707987) (lf 116558434009112) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126003273486450842) (lf 1112519959240359948) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15772475619) (lf 6051225688587089690638) (lf 15772475619) (lf 15772475619)) (lf 70926889394241)) (node (node (lf 123155906789528) (lf 954862088592195628) (lf 123155906789528) (lf 123155906789528)) (node (lf 17248559293) (lf 1062952873400696883) (lf 17248559293) (lf 17248559293)) (node (lf 136904835670185) (lf 8781496940485470027802) (lf 136904835670185) (lf 136904835670185)) (lf 13087604776)) (node (node (lf 128104447402121) (lf 9150593972437638709312) (lf 128104447402121) (lf 128104447402121)) (node (lf 61579094270030) (lf 8781280757807751200776) (lf 61579094270030) (lf 61579094270030)) (node (lf 2023669) (lf 8560181066288524214332) (lf 2023669) (lf 2023669)) (lf 126457260105830))))) (node (node (node (node (node (lf 286727) (lf 117661972848726) (lf 286727) (lf 286727)) (node (lf 128105521160357) (lf 1135012667536048192) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027423944) (lf 8117206978352254140424) (lf 14027423944) (lf 14027423944)) (node (lf 2056439) (lf 8191291220809935880252) (lf 2056439) (lf 2056439))) (node (node (lf 2953019405) (lf 14228602938) (lf 2953019405) (lf 2953019405)) (node (lf 1532083) (lf 135805256138803) (lf 1532083) (lf 1532083)) (node (lf 139103322218701) (lf 8559928838321111941132) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889492541) (lf 9445777922907221852254) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 405355854314037266) (lf 9371657643955939688476) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 35738222026781) (lf 806234502782550030) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693667) (lf 8707556835206096961550) (lf 7315693667) (lf 7315693667)) (lf 4759818483349072904256)) (node (node (lf 1335331) (lf 8412553061706957799468) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 1071960077420576828) (lf 1630403) (lf 1630403)) (node (lf 1117020815994978472) (lf 8560181047596826542106) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 13087752250))) (node (node (node (lf 1597603) (lf 136348770959472) (lf 1597603) (lf 1597603)) (node (lf 4094009381) (lf 123158725001312) (lf 4094009381) (lf 4094009381)) (node (lf 1761367) (lf 7305649318299359805448) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 8781713131959281877052) (lf 8389566517) (lf 8389566517))) (node (node (lf 86871016292486) (lf 1638512) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104730989123072213014) (lf 936847137911209992) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364418591) (lf 7674584201973245181964) (lf 69825364418591) (lf 69825364418591)) (lf 139104664527069)) (node (node (lf 6241624093) (lf 954868684588318748) (lf 6241624093) (lf 6241624093)) (node (lf 68723570810909) (lf 846775146571595802) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099005867797004452) (lf 8560136005003482988558) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3547567)) (node (node (lf 450388552724029474) (lf 116561655742510) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 128107132035209) (lf 1112511167710609488) (lf 128107132035209) (lf 128107132035209)) (node (lf 504463088763568172) (lf 8781650062872800903194) (lf 504463088763568172) (lf 504463088763568172)) (lf 116561320017944))) (node (node (node (lf 13355786375) (lf 14228357148) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 1117010369560117334) (lf 103915460010125) (lf 103915460010125)) (node (lf 8053768216) (lf 7674737322161552801800) (lf 8053768216) (lf 8053768216)) (node (lf 2023655) (lf 8781650087062056714310) (lf 2023655) (lf 2023655))) (node (node (lf 28589181566994) (lf 138553498501216) (lf 28589181566994) (lf 28589181566994)) (node (lf 1515577) (lf 639588120886624268) (lf 1515577) (lf 1515577)) (node (lf 1144036915530088606) (lf 8117459182130410602508) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304358985951)) (node (node (lf 10671579287) (lf 9150620974244193681436) (lf 10671579287) (lf 10671579287)) (node (lf 9298010295745849426076) (lf 1112503468176310308) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870068535266394310) (lf 8707854072781503954958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567)) (node (node (lf 8412526040113757855906) (lf 9298185932829023305780) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925315) (lf 1071977669606621276) (lf 1925315) (lf 1925315)) (node (lf 69826572574823) (lf 8117459195324550135844) (lf 69826572574823) (lf 69826572574823)) (lf 837756401438113822))) (node (node (node (lf 110511187370117) (lf 14228488236) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745468585) (lf 9298276029010826690656) (lf 11745468585) (lf 11745468585)) (node (lf 16846151899) (lf 9445723832432693313544) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 8707908152260916215888) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 954865385784950808) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 999897532962947084) (lf 16711622825) (lf 16711622825)) (node (lf 15101321425) (lf 9445723834631716569100) (lf 15101321425) (lf 15101321425)) (lf 70927023808625)) (node (node (lf 10671595673) (lf 1008922876038610984) (lf 10671595673) (lf 10671595673)) (node (lf 12819226783) (lf 891816092325429308) (lf 12819226783) (lf 12819226783)) (node (lf 540493534982881380) (lf 8191093043734633545754) (lf 540493534982881380) (lf 540493534982881380)) (lf 3473785)) (node (node (lf 1384489) (lf 9372080998813587701818) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 1153057310131617900) (lf 6375989319) (lf 6375989319)) (node (lf 70926084202577) (lf 8781650068370359042084) (lf 70926084202577) (lf 70926084202577)) (lf 109964250579008)))) (node (node (node (node (lf 1138821) (lf 14228217968) (lf 1138821) (lf 1138821)) (node (lf 15637749897) (lf 117661972889686) (lf 15637749897) (lf 15637749897)) (node (lf 14430150867) (lf 8781289765007005958152) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 9445669817824467091516) (lf 2056419) (lf 2056419))) (node (node (lf 918820095354028164) (lf 138550948364346) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4094074917) (lf 806221308240166920) (lf 4094074917) (lf 4094074917)) (node (lf 8265136760400524181660) (lf 6051225687487578062860) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 114852675792889672658419772) (lf 9445795942803289505896) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043618172539944263818) (lf 9150341751067296202780) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860085) (lf 990869989521514510) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258149) (lf 7305649321597894688782) (lf 7047258149) (lf 7047258149)) (lf 141304358969569)) (node (node (lf 15235063971) (lf 864785693971841068) (lf 15235063971) (lf 15235063971)) (node (lf 56080865017927) (lf 936857586157355078) (lf 56080865017927) (lf 56080865017927)) (node (lf 909419) (lf 8191291202118238208026) (lf 909419) (lf 909419)) (lf 1736899))) (node (node (node (lf 11074117765) (lf 139647305891952) (lf 11074117765) (lf 11074117765)) (node (lf 7315365933) (lf 1117018065336205412) (lf 7315365933) (lf 7315365933)) (node (lf 122609976533143) (lf 8560027915313891016712) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 8191291226307494019142) (lf 16712114357) (lf 16712114357))) (node (node (lf 1204243) (lf 15034122336) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 990866692798906376) (lf 1515671) (lf 1515671)) (node (lf 4649011904371608895518) (lf 8707601870102859120652) (lf 4649011904371608895518) (lf 4649011904371608895518)) (lf 9445872513900345131228)) (node (node (lf 14832345243) (lf 1008922875233304604) (lf 14832345243) (lf 14832345243)) (node (lf 103916399665325) (lf 1112510064575086618) (lf 103916399665325) (lf 103916399665325)) (node (lf 61029942616163) (lf 8117459183229922230286) (lf 61029942616163) (lf 61029942616163)) (lf 3408169)) (node (node (lf 125905424130211) (lf 8412553066105004310580) (lf 125905424130211) (lf 125905424130211)) (node (lf 127556839325832) (lf 1071971067906097203) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127639781) (lf 8781713113267584204826) (lf 139104127639781) (lf 139104127639781)) (lf 837755301926486044))) (node (node (node (lf 13355901063) (lf 136350046027806) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 1117015867118256224) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6241869907) (lf 8781541966586139164680) (lf 6241869907) (lf 6241869907)) (node (lf 8121032761) (lf 8781713137456840015942) (lf 8121032761) (lf 8121032761))) (node (node (lf 3489890328) (lf 136354743648356) (lf 3489890328) (lf 3489890328)) (node (lf 8120705081) (lf 806234502648332300) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329693) (lf 8781541968785162420236) (lf 70925010329693) (lf 70925010329693)) (lf 140204578824415)) (node (node (lf 10671546511) (lf 109961766895646) (lf 10671546511) (lf 10671546511)) (node (lf 4362592287) (lf 1112511164757819428) (lf 4362592287) (lf 4362592287)) (node (lf 9076870067985174806694) (lf 8707863079980758712334) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424615)) (node (node (lf 8412526040113757855876) (lf 9298023806540972556346) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1053962173263921290) (lf 1062971569863491678) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 140203773485231) (lf 8117504231320823922724) (lf 140203773485231) (lf 140203773485231)) (lf 878304193461829676))) (node (node (node (lf 900803497552822404) (lf 102266661453876) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105564794618024) (lf 1117018059967430756) (lf 105564794618024) (lf 105564794618024)) (node (lf 9224371956933029675162) (lf 9445732839631948070920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 9445804936808404729936) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893321) (lf 1026930676404617240) (lf 10268893321) (lf 10268893321)) (node (lf 4094124059) (lf 1044912087350706188) (lf 4094124059) (lf 4094124059)) (node (lf 17248821469) (lf 9445732841830971326476) (lf 17248821469) (lf 17248821469)) (lf 70927023743041)) (node (node (lf 15100797081) (lf 1035920280788975656) (lf 15100797081) (lf 15100797081)) (node (lf 11806492703664705601592) (lf 990895284127760444) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 128108608659625) (lf 9445471640749164757018) (lf 128108608659625) (lf 128108608659625)) (lf 3359103)) (node (node (lf 10920940896786378440712) (lf 1144024269400817728) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6375989263) (lf 6936606350433440595976) (lf 6375989263) (lf 6375989263)) (node (lf 70926084153425) (lf 9445777891021384646692) (lf 70926084153425) (lf 70926084153425)) (lf 1116998270033264704)))) (node (node (node (node (lf 1138823) (lf 138552693317756) (lf 1138823) (lf 1138823)) (node (lf 7181131821) (lf 14228717680) (lf 7181131821) (lf 7181131821)) (node (lf 14430134419) (lf 7305604282303086018568) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8781641074365243818044) (lf 1859763) (lf 1859763))) (node (node (lf 1171471) (lf 136352327729216) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 806229004821676040) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9298167940976408625308) (lf 8117261023746805940236) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139105067180221)) (node (node (lf 1946378253) (lf 954857689471877148) (lf 1946378253) (lf 1946378253)) (node (lf 35738221977645) (lf 1044933529370951694) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307766132963) (lf 8560027918612425900046) (lf 130307766132963) (lf 130307766132963)) (lf 141304224751809)) (node (node (lf 24741763391523) (lf 1035937877001551916) (lf 24741763391523) (lf 24741763391523)) (node (lf 127007083520135) (lf 1112516664597741638) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943843) (lf 9445669799132769419290) (lf 16040943843) (lf 16040943843)) (lf 15301959780))) (node (node (node (lf 4764803079) (lf 1144050654123114616) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 136352864600176) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553853078) (lf 7305757404690416893960) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547861) (lf 9445669823322025230406) (lf 16443547861) (lf 16443547861))) (node (node (lf 10403111059) (lf 16913170556) (lf 10403111059) (lf 10403111059)) (node (lf 1466519) (lf 1112516660436992008) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 7674692288364302270476) (lf 123710025162911) (lf 123710025162911)) (lf 9335178535360133824700)) (node (node (lf 12684861581) (lf 1117009266290393116) (lf 12684861581) (lf 12684861581)) (node (lf 139100906021021) (lf 1071941381091909658) (lf 139100906021021) (lf 139100906021021)) (node (lf 108203214782563847118798886) (lf 8117504219226196017166) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375413)) (node (node (lf 125905692598437) (lf 8265006135112823734324) (lf 125905692598437) (lf 125905692598437)) (node (lf 876623) (lf 1153057308252569680) (lf 876623) (lf 876623)) (node (lf 130307497500845) (lf 7674692301558441803812) (lf 130307497500845) (lf 130307497500845)) (lf 116558702665756))) (node (node (node (lf 1610686470) (lf 125355600674856) (lf 1610686470) (lf 1610686470)) (node (lf 11745419407) (lf 136353669906544) (lf 11745419407) (lf 11745419407)) (node (lf 6107586587) (lf 8560226073697495678984) (lf 6107586587) (lf 6107586587)) (node (lf 141303956185273) (lf 8560280156475442823248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268893319) (lf 16912449648) (lf 10268893319) (lf 10268893319)) (node (lf 12953526453) (lf 891811141905858572) (lf 12953526453) (lf 12953526453)) (node (lf 6510321745) (lf 8560226075896518934540) (lf 6510321745) (lf 6510321745)) (lf 9445881521099733975230)) (node (node (lf 14966841503) (lf 9297933724652820332584) (lf 14966841503) (lf 14966841503)) (node (lf 8523341855) (lf 1112516662316040228) (lf 8523341855) (lf 8523341855)) (node (lf 57731273498665) (lf 8781695092272004923406) (lf 57731273498665) (lf 57731273498665)) (lf 3359091)) (node (node (lf 11745435815) (lf 109963645943866) (lf 11745435815) (lf 11745435815)) (node (lf 15906611405) (lf 1062977067421630568) (lf 15906611405) (lf 15906611405)) (node (lf 139654017663150) (lf 8781587017975575740452) (lf 139654017663150) (lf 139654017663150)) (lf 1035923581135798318))) (node (node (node (lf 900812294652502148) (lf 125356405981236) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12886327464) (lf 1144050653250650224) (lf 12886327464) (lf 12886327464)) (node (lf 68176164135002) (lf 9445804897225986129928) (lf 68176164135002) (lf 68176164135002)) (node (lf 16846250171) (lf 9445732885811436437596) (lf 16846250171) (lf 16846250171))) (node (node (lf 32437673631771) (lf 963886878691082264) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 1071933684510515212) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7181492323) (lf 8781713105571002810380) (lf 7181492323) (lf 7181492323)) (lf 70926889590849)) (node (node (lf 15101075613) (lf 6862999537914772619308) (lf 15101075613) (lf 15101075613)) (node (lf 17248559295) (lf 1112511166368432188) (lf 17248559295) (lf 17248559295)) (node (lf 136904835899593) (lf 8191201130125690634266) (lf 136904835899593) (lf 136904835899593)) (lf 10470121500)) (node (node (lf 128104447402149) (lf 1135023667215827008) (lf 128104447402149) (lf 128104447402149)) (node (lf 6443114574) (lf 8190984947447971807240) (lf 6443114574) (lf 6443114574)) (node (lf 958515) (lf 7674737350748855124028) (lf 958515) (lf 958515)) (lf 117661167542358)))) (node (node (node (node (lf 1204363) (lf 1117015862219309152) (lf 1204363) (lf 1204363)) (node (lf 58278008963116) (lf 117661166862422) (lf 58278008963116) (lf 58278008963116)) (node (lf 134155184283858) (lf 8707556831907562078216) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389599349) (lf 8781650081564498575420) (lf 8389599349) (lf 8389599349))) (node (node (lf 42884040736783) (lf 14362935382) (lf 42884040736783) (lf 42884040736783)) (node (lf 466995) (lf 846775145363636232) (lf 466995) (lf 466995)) (node (lf 53332690001951) (lf 8781343810401557757964) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719037)) (node (node (lf 51129237069837) (lf 954862087518453788) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311917) (lf 1112519959374577678) (lf 68723839311917) (lf 68723839311917)) (node (lf 134705812644005) (lf 7305757407988951777294) (lf 134705812644005) (lf 134705812644005)) (lf 1157564759124410560)) (node (node (lf 55528894308389) (lf 1008900882047959084) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575395639430) (lf 990906279244038224) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930667) (lf 8781641055673546145818) (lf 68727060930667) (lf 68727060930667)) (lf 16644595832))) (node (node (node (lf 4765048839) (lf 94568469331996) (lf 4765048839) (lf 4765048839)) (node (lf 15906218149) (lf 1144050658216755320) (lf 15906218149) (lf 15906218149)) (node (lf 8120885273) (lf 8560136001704948105224) (lf 8120885273) (lf 8120885273)) (node (lf 1040503) (lf 8781641079862801956934) (lf 1040503) (lf 1040503))) (node (node (lf 1946361875) (lf 14362214486) (lf 1946361875) (lf 1946361875)) (node (lf 1368215) (lf 1071931485487259656) (lf 1368215) (lf 1368215)) (node (lf 1144037465621479638) (lf 8707709956493916209164) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 115457138711704186634747966)) (node (node (lf 990895282651873420) (lf 1008892085954936860) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7084401006900703232156) (lf 891811143516471332) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407277777063) (lf 8781587005880947834894) (lf 131407277777063) (lf 131407277777063)) (lf 3522871)) (node (node (lf 99517413499013) (lf 1035937877538422836) (lf 99517413499013) (lf 99517413499013)) (node (lf 1794253) (lf 1112516666074136668) (lf 1794253) (lf 1794253)) (node (lf 1135037413930401964) (lf 8707709969688055742500) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 1116999920441557020))) (node (node (node (lf 92919001325703) (lf 98967589650476) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040452239) (lf 1144052858045317244) (lf 16040452239) (lf 16040452239)) (node (lf 14832853203) (lf 8191345235418162102280) (lf 14832853203) (lf 14832853203)) (node (lf 1121531563521933496) (lf 8560289163674697580624) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671546503) (lf 139654889193596) (lf 10671546503) (lf 10671546503)) (node (lf 12953526441) (lf 936825696293617676) (lf 12953526441) (lf 12953526441)) (node (lf 123710025212113) (lf 8191345237617185357836) (lf 123710025212113) (lf 123710025212113)) (lf 70927023841401)) (node (node (lf 122608365592731) (lf 1026930677478359080) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114341567) (lf 1071955128611618852) (lf 17114341567) (lf 17114341567)) (node (lf 66528037642341) (lf 9445804900524521013262) (lf 66528037642341) (lf 66528037642341)) (lf 3375481)) (node (node (lf 11745419399) (lf 9371954898024021098554) (lf 11745419399) (lf 11745419399)) (node (lf 5436465223) (lf 1153049056546455603) (lf 5436465223) (lf 5436465223)) (node (lf 70926084202605) (lf 8781641061171104284708) (lf 70926084202605) (lf 70926084202605)) (lf 1026927929504596020))) (node (node (node (lf 1155085) (lf 138550545711156) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 135802302988339) (lf 483379) (lf 483379)) (node (lf 68176164134940) (lf 7305550241306580729868) (lf 68176164134940) (lf 68176164134940)) (node (lf 70926889607277) (lf 8781713149551467921500) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 261225272941174802) (lf 1117009266021957656) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 1126004372998078618) (lf 1153019920293822476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 6936669404126758780942) (lf 15504007331) (lf 15504007331)) (lf 70926621089889)) (node (node (lf 1008911880251736216) (lf 8412526040109193527340) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 17248559293) (lf 1062952878165819452) (lf 17248559293) (lf 17248559293)) (node (lf 1117020816129425576) (lf 9445579727140221845530) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 13087637548)) (node (node (lf 12416524453) (lf 9298167925027583557696) (lf 12416524453) (lf 12416524453)) (node (lf 7516979281) (lf 9445363544462503018504) (lf 7516979281) (lf 7516979281)) (node (lf 2056437) (lf 8707755018878469062716) (lf 2056437) (lf 2056437)) (lf 13422911600))))) (node (node (node (node (node (lf 286739) (lf 123159530528864) (lf 286739) (lf 286739)) (node (lf 128104447385737) (lf 1144019866925006912) (lf 128104447385737) (lf 128104447385737)) (node (lf 15034097868) (lf 8190993954647226564616) (lf 15034097868) (lf 15034097868)) (node (lf 2023651) (lf 8560226102284798001212) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835717) (lf 125356808634426) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466531) (lf 135805658841139) (lf 1466531) (lf 1466531)) (node (lf 139103053717661) (lf 8707502790911056789516) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889361469) (lf 8781713150650979549278) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 120407060603027) (lf 954855490448588828) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723839311931) (lf 846754799298174990) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778806309) (lf 8781343811501069385742) (lf 6778806309) (lf 6778806309)) (lf 141304359002361)) (node (node (lf 303139) (lf 9297996777246626889772) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 1153024867290284083) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 8707755000186771390490) (lf 1925227) (lf 1925227)) (lf 13087801408))) (node (node (node (lf 7158066364012550996100) (lf 136352529055856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020201997) (lf 1117015866312949856) (lf 3020201997) (lf 3020201997)) (node (lf 6376054855) (lf 7674584199774221926408) (lf 6376054855) (lf 6376054855)) (node (lf 16980582645) (lf 9445795918614033694780) (lf 16980582645) (lf 16980582645))) (node (node (lf 95667109314694) (lf 16644636792) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515699) (lf 1112503466297262088) (lf 1515699) (lf 1515699)) (node (lf 4649011904371877396558) (lf 8117306059743079727116) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 139104664527037)) (node (node (lf 51131384569869) (lf 9298023790048298139676) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 936847139119169562) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099008066820260004) (lf 8707709957593427836942) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3383707)) (node (node (lf 450388552992464930) (lf 1026930677881012270) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 127557309112518) (lf 1112516665268830288) (lf 127557309112518) (lf 127557309112518)) (node (lf 558507933760831532) (lf 9445732849527552720922) (lf 558507933760831532) (lf 558507933760831532)) (lf 756690508633669660))) (node (node (node (lf 10134610055) (lf 125354795368476) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 1135024768069632086) (lf 130304812884133) (lf 130304812884133)) (node (lf 8053850136) (lf 8117459179931387346952) (lf 8053850136) (lf 8053850136)) (node (lf 2023639) (lf 9445732873716808532038) (lf 2023639) (lf 2023639))) (node (node (lf 1879244818) (lf 139653010145376) (lf 1879244818) (lf 1879244818)) (node (lf 3825639449) (lf 1112467182681440268) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 8191246158425383026700) (lf 1843297) (lf 1843297)) (lf 141304358887647)) (node (node (lf 10671579279) (lf 1116978477548830748) (lf 10671579279) (lf 10671579279)) (node (lf 9298023808193998979228) (lf 990882084149420068) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870068535266394278) (lf 8781641049076476379150) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139)) (node (node (lf 8412490009117514285188) (lf 1144013269855240244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925339) (lf 1112519964609069148) (lf 1925339) (lf 1925339)) (node (lf 62129856897071) (lf 8191246171619522560036) (lf 62129856897071) (lf 62129856897071)) (lf 109962438205480))) (node (node (node (lf 110512261111941) (lf 125355869110316) (lf 110512261111941) (lf 110512261111941)) (node (lf 12953444525) (lf 9372063005305799114848) (lf 12953444525) (lf 12953444525)) (node (lf 14967070875) (lf 8560289124092278980616) (lf 14967070875) (lf 14967070875)) (node (lf 17114833147) (lf 8781695128555888640080) (lf 17114833147) (lf 17114833147))) (node (node (lf 1677910025) (lf 116561655562264) (lf 1677910025) (lf 1677910025)) (node (lf 16711622809) (lf 1112511163147206668) (lf 16711622809) (lf 16711622809)) (node (lf 17248821471) (lf 8560289126291302236172) (lf 17248821471) (lf 17248821471)) (lf 70927023808609)) (node (node (lf 12953313437) (lf 8486529186987256873000) (lf 12953313437) (lf 12953313437)) (node (lf 17114325167) (lf 936852088599216188) (lf 17114325167) (lf 17114325167)) (node (lf 504460889471877160) (lf 8560027925209495666714) (lf 504460889471877160) (lf 504460889471877160)) (lf 3539321)) (node (node (lf 57727112224777) (lf 116561655889984) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731143) (lf 5239505895649074839560) (lf 7449731143) (lf 7449731143)) (node (lf 70926084186217) (lf 9445732855025110859812) (lf 70926084186217) (lf 70926084186217)) (lf 116561320345664)))) (node (node (node (node (lf 1204357) (lf 14228676720) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 123159531028576) (lf 128105521160329) (lf 128105521160329)) (node (lf 14698586323) (lf 9445372551661757775880) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 8191345264005464424508) (lf 2056403) (lf 2056403))) (node (node (lf 918828891447050372) (lf 139650460008506) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 630578722608611336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9298167940976811344028) (lf 6936669403027247153164) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768237) (lf 9445804952201567518828) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8043618171440365453450) (lf 6641602571436743295004) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 990890333842407438) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 7674584203072756809742) (lf 7852630117) (lf 7852630117)) (lf 141304358969537)) (node (node (lf 15235080355) (lf 9150449846254446313516) (lf 15235080355) (lf 15235080355)) (node (lf 47284235067398) (lf 1112503470458011718) (lf 47284235067398) (lf 47284235067398)) (node (lf 16040960235) (lf 8560226083593100328986) (lf 16040960235) (lf 16040960235)) (lf 14362894422))) (node (node (node (lf 90169349832837) (lf 139651063988336) (lf 90169349832837) (lf 90169349832837)) (node (lf 7315234829) (lf 1135032463845720164) (lf 7315234829) (lf 7315234829)) (node (lf 1108007568553951430) (lf 8707601867903835865096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549861) (lf 8560226107782356140102) (lf 16980549861) (lf 16980549861))) (node (node (lf 221203) (lf 15302557796) (lf 221203) (lf 221203)) (node (lf 2023609) (lf 1112510063367127048) (lf 2023609) (lf 2023609)) (node (lf 140202833862875) (lf 8781388846397831544844) (lf 140202833862875) (lf 140202833862875)) (lf 9445872513900345131196)) (node (node (lf 103914386186381) (lf 1026937273742819356) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021045) (lf 999897533902471194) (lf 139100906021045) (lf 139100906021045)) (node (lf 61029942616135) (lf 8191246159524894654478) (lf 61029942616135) (lf 61029942616135)) (lf 3424553)) (node (node (lf 99517413499043) (lf 837768494254080052) (lf 99517413499043) (lf 99517413499043)) (node (lf 1044949476249747592) (lf 1071971072536854608) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639725) (lf 9445795899922336022554) (lf 139104127639725) (lf 139104127639725)) (lf 878304192388087836))) (node (node (node (lf 13356032135) (lf 94569274638376) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 125358553563236) (lf 1433647) (lf 1433647)) (node (lf 6241869851) (lf 9445624753240890982408) (lf 6241869851) (lf 6241869851)) (node (lf 113643749955258445950943288) (lf 9445795924111591833670) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2080579607) (lf 15435956326) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 1112479277309526028) (lf 3825541145) (lf 3825541145)) (node (lf 6510338129) (lf 9445624755439914237964) (lf 6510338129) (lf 6510338129)) (lf 140203773386943)) (node (node (lf 14966579351) (lf 1008922875367522334) (lf 14966579351) (lf 14966579351)) (node (lf 8523358271) (lf 1044925280483172388) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 8781650056275731136526) (lf 1908841) (lf 1908841)) (lf 3441009)) (node (node (lf 3154452519) (lf 9371810782835944980538) (lf 3154452519) (lf 3154452519)) (node (lf 14832771277) (lf 1071978769118249054) (lf 14832771277) (lf 14832771277)) (node (lf 140203773452463) (lf 8191291207615796346916) (lf 140203773452463) (lf 140203773452463)) (lf 1026927928967725100))) (node (node (node (lf 900812293645844612) (lf 105565196386356) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105564794618024) (lf 1135032458745348196) (lf 105564794618024) (lf 105564794618024)) (node (lf 1810525) (lf 8707908112678497615880) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 8560289170271767347292) (lf 17114816747) (lf 17114816747))) (node (node (lf 12416393353) (lf 109961364242456) (lf 12416393353) (lf 12416393353)) (node (lf 4228341787) (lf 1112516660705427468) (lf 4228341787) (lf 4228341787)) (node (lf 17248821457) (lf 8707908114877520871436) (lf 17248821457) (lf 17248821457)) (lf 70927023611969)) (node (node (lf 15101075615) (lf 9150620980841263448104) (lf 15101075615) (lf 15101075615)) (node (lf 11806492703664705601592) (lf 1112510066856788028) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835915977) (lf 7305757414586021543962) (lf 136904835915977) (lf 136904835915977)) (lf 3383707)) (node (node (lf 10920940896786378424328) (lf 1008922877649223744) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7449731087) (lf 7305541231908302716936) (lf 7449731087) (lf 7449731087)) (node (lf 13577380161132323242088) (lf 8781713118765142343716) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 1116999922857476160)))) (node (node (node (node (lf 1204359) (lf 138552693776508) (lf 1204359) (lf 1204359)) (node (lf 3959808035) (lf 136353670561912) (lf 3959808035) (lf 3959808035)) (node (lf 8043744303020015894674) (lf 7674539163777948139528) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1728691) (lf 9445723861019995635772) (lf 1728691) (lf 1728691))) (node (node (lf 25290780827654) (lf 138551351017536) (lf 25290780827654) (lf 25290780827654)) (node (lf 1098981675520925874) (lf 738665109102297096) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1826911) (lf 8191048000041778364428) (lf 1826911) (lf 1826911)) (lf 139105067049149)) (node (node (lf 4093878299) (lf 954858788983521308) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977629) (lf 1062947927880466446) (lf 35738221977629) (lf 35738221977629)) (node (lf 130307497681061) (lf 8707601871202370748430) (lf 130307497681061) (lf 130307497681061)) (lf 141304224555201)) (node (node (lf 29140078338083) (lf 1144024268058640428) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035945575462789314) (lf 1062958375723958342) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16846282987) (lf 8191345245313766752282) (lf 16846282987) (lf 16846282987)) (lf 15302418532))) (node (node (node (lf 2617368583) (lf 13423018008) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723149) (lf 138551887888496) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798001593970114710) (lf 7674692286165279014920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 8191345269503022563398) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 17047388286) (lf 14161207443) (lf 14161207443)) (node (lf 1564839) (lf 1062924286098300936) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 8117414146134136815628) (lf 140202833862815) (lf 140202833862815)) (lf 9445872510601273245884)) (node (node (lf 14832345229) (lf 1135023664799907868) (lf 14832345229) (lf 14832345229)) (node (lf 106115557138605) (lf 1071955127940530202) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407277777123) (lf 8191291195521168441358) (lf 131407277777123) (lf 131407277777123)) (lf 3391797)) (node (node (lf 99517145063557) (lf 8412580087702768582708) (lf 99517145063557) (lf 99517145063557)) (node (lf 876635) (lf 999920075568562268) (lf 876635) (lf 876635)) (node (lf 1135037413930598604) (lf 8117414159328276348964) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 116561320050716))) (node (node (node (lf 2684428294) (lf 126455112319016) (lf 2684428294) (lf 2684428294)) (node (lf 16040452263) (lf 138552693194864) (lf 16040452263) (lf 16040452263)) (node (lf 8255135771) (lf 8707800026287440527368) (lf 8255135771) (lf 8255135771)) (node (lf 1153058410315284712) (lf 8707854109065387671632) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429659287) (lf 17046683760) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 1112497969007476748) (lf 12416622761) (lf 12416622761)) (node (lf 8657838173) (lf 8707800028486463782924) (lf 8657838173) (lf 8657838173)) (lf 9445881518900173848766)) (node (node (lf 87421577519247) (lf 900818892795314216) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 1062947929356861476) (lf 12953575611) (lf 12953575611)) (node (lf 66528037642343) (lf 9445777878926756741134) (lf 66528037642343) (lf 66528037642343)) (lf 3424627)) (node (node (lf 15503532199) (lf 1008922877246570554) (lf 15503532199) (lf 15503532199)) (node (lf 14832738445) (lf 1062977063395098728) (lf 14832738445) (lf 14832738445)) (node (lf 139654017630382) (lf 8191345250811324891172) (lf 139654017630382) (lf 139654017630382)) (lf 1035935128356700206))) (node (node (node (lf 1155211) (lf 126455917625396) (lf 1155211) (lf 1155211)) (node (lf 12886311080) (lf 1144052852273938544) (lf 12886311080) (lf 12886311080)) (node (lf 52782799994908) (lf 5682236762817187397644) (lf 52782799994908) (lf 52782799994908)) (node (lf 16846119099) (lf 8707908158857985982556) (lf 16846119099) (lf 16846119099))) (node (node (lf 50031738724379) (lf 1008922874964869144) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261234) (lf 1071955127001006092) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15504023779) (lf 9445795892225754628108) (lf 15504023779) (lf 15504023779)) (lf 70926889525345)) (node (node (lf 15101075609) (lf 7084360466799689891884) (lf 15101075609) (lf 15101075609)) (node (lf 12953559225) (lf 1044938474622779443) (lf 12953559225) (lf 12953559225)) (node (lf 136904835899561) (lf 8560136011600552755226) (lf 136904835899561) (lf 136904835899561)) (lf 13087506460)) (node (node (lf 11342766217) (lf 1144030866470584384) (lf 11342766217) (lf 11342766217)) (node (lf 7516856398) (lf 8559919828922833928200) (lf 7516856398) (lf 7516856398)) (node (lf 811059) (lf 8117459208518689669180) (lf 811059) (lf 811059)) (lf 123158725681248)))) (node (node (node (node (lf 1335435) (lf 1135030264486920288) (lf 1335435) (lf 1335435)) (node (lf 58278008946722) (lf 1117010368754810966) (lf 58278008946722) (lf 58278008946722)) (node (lf 16376307922) (lf 8781343808202534502408) (lf 16376307922) (lf 16376307922)) (node (lf 8121131109) (lf 9445732868219250393148) (lf 8121131109) (lf 8121131109))) (node (node (lf 351306061715726342) (lf 15034024032) (lf 351306061715726342) (lf 351306061715726342)) (node (lf 466983) (lf 1112492471180820488) (lf 466983) (lf 466983)) (node (lf 69825498701855) (lf 9445426597056309575692) (lf 69825498701855) (lf 69825498701855)) (lf 141304224653533)) (node (node (lf 51131384569883) (lf 9297969746852769595420) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311901) (lf 806234503587856410) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081079461) (lf 7674692289463813898254) (lf 134706081079461) (lf 134706081079461)) (lf 1157564759124213952)) (node (node (lf 55528894341157) (lf 1026915280557473836) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035271) (lf 990906275217506384) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930661) (lf 9445723842328297963546) (lf 68727060930661) (lf 68727060930661)) (lf 16913031292))) (node (node (node (lf 9597689991) (lf 98966515908636) (lf 9597689991) (lf 9597689991)) (node (lf 12684992653) (lf 1008923978503028822) (lf 12684992653) (lf 12684992653)) (node (lf 8120967193) (lf 8707709954294892953608) (lf 8120967193) (lf 8120967193)) (node (lf 974951) (lf 9445723866517553774662) (lf 974951) (lf 974951))) (node (node (lf 3556974611) (lf 136353804124246) (lf 3556974611) (lf 3556974611)) (node (lf 2023591) (lf 1071931486091722760) (lf 2023591) (lf 2023591)) (node (lf 1008928926708973726) (lf 8781496932788888633356) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 115457138711704186634616894)) (node (node (lf 1302559) (lf 9298167905236374257692) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697964) (lf 1112497970618089508) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108608413863) (lf 9445669792535699652622) (lf 128108608413863) (lf 128108608413863)) (lf 3375425)) (node (node (lf 125906229502117) (lf 1008922876843917364) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925325) (lf 1062970470351863900) (lf 1925325) (lf 1925325)) (node (lf 9298226494919463764140) (lf 8781496945983028166692) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1134992877333479452))) (node (node (node (lf 110511187370119) (lf 102266124582956) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384938639) (lf 1117015860944175200) (lf 131403384938639) (lf 131403384938639)) (node (lf 16846135515) (lf 8560280116893024223240) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315186360) (lf 8707863116264642429008) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429708439) (lf 954855490180153368) (lf 14429708439) (lf 14429708439)) (node (lf 12953526425) (lf 1112503466565697548) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490653) (lf 8560280119092047478796) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841393)) (node (node (lf 122606218043535) (lf 1035937876733116456) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 1112519960850972708) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227497) (lf 6936714446720102334490) (lf 62129454227497) (lf 62129454227497)) (lf 3408249)) (node (node (lf 15503581351) (lf 1116994970223247418) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 1153057309863182440) (lf 6376005711) (lf 6376005711)) (node (lf 62129856946257) (lf 9445723847825856102436) (lf 62129856946257) (lf 62129856946257)) (lf 1144021519816441908))) (node (node (node (lf 229389) (lf 139650057355316) (lf 229389) (lf 229389)) (node (lf 417827) (lf 135802974158899) (lf 417827) (lf 417827)) (node (lf 139103322218715) (lf 7674485122781442850828) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727731888189) (lf 9445795936206219739228) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 405340461017030674) (lf 1135023664531472408) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 1548349) (lf 1153057303689166860) (lf 1548349) (lf 1548349)) (node (lf 15772442787) (lf 7674539167076483022862) (lf 15772442787) (lf 15772442787)) (lf 70926621089857)) (node (node (lf 123158188507292) (lf 9297969755648862617644) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581241) (lf 1062952874139287612) (lf 1581241) (lf 1581241)) (node (lf 1049465172316979368) (lf 7674737332057157451802) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 13087653934)) (node (node (lf 11342749833) (lf 9371954901322555981888) (lf 11342749833) (lf 11342749833)) (node (lf 123709085556937) (lf 6051171642093026263048) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007267) (lf 8781541995173441486908) (lf 2007267) (lf 2007267)) (lf 13423370352))))) (node (node (node (node (node (lf 2281848838) (lf 123159530987616) (lf 2281848838) (lf 2281848838)) (node (lf 12416524425) (lf 9298276011418640646208) (lf 12416524425) (lf 12416524425)) (node (lf 15034097864) (lf 8559928836122088685576) (lf 15034097864) (lf 15034097864)) (node (lf 2023635) (lf 8707800054874742849596) (lf 2023635) (lf 2023635))) (node (node (lf 112711552966797) (lf 126456320278586) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466515) (lf 140754065293363) (lf 1466515) (lf 1466515)) (node (lf 139103053652125) (lf 8781289767206029213708) (lf 139103053652125) (lf 139103053652125)) (node (lf 68727329235005) (lf 9445795937305731367006) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6862900449933387776138) (lf 8486258964412544385052) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504365) (lf 846775145766289422) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315726437) (lf 9445426598155821203470) (lf 7315726437) (lf 7315726437)) (lf 141304359002337)) (node (node (lf 319523) (lf 900825490133614636) (lf 319523) (lf 319523)) (node (lf 1859779) (lf 1153024870713393212) (lf 1859779) (lf 1859779)) (node (lf 7449976939) (lf 9445624763136495632410) (lf 7449976939) (lf 7449976939)) (lf 1638539))) (node (node (node (lf 9463472261) (lf 138547794247792) (lf 9463472261) (lf 9463472261)) (node (lf 7315234853) (lf 1035953272043389028) (lf 7315234853) (lf 7315234853)) (node (lf 122609976631495) (lf 8117306057544056471560) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114405) (lf 9445804925813288452156) (lf 16712114405) (lf 16712114405))) (node (node (lf 95668115988618) (lf 16913072252) (lf 95668115988618) (lf 95668115988618)) (node (lf 1564857) (lf 990866690986631176) (lf 1564857) (lf 1564857)) (node (lf 3542202753600629358622) (lf 8191093036038052151308) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 139104664395965)) (node (node (lf 10537361549) (lf 116561655595036) (lf 10537361549) (lf 10537361549)) (node (lf 106115557187757) (lf 1112503467505221658) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008067021611172) (lf 8781496933888400261134) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3359007)) (node (node (lf 95119098552483) (lf 7084387492795500675124) (lf 95119098552483) (lf 95119098552483)) (node (lf 114362699792520) (lf 1062963873282097232) (lf 114362699792520) (lf 114362699792520)) (node (lf 558506284292014124) (lf 8707908122574102265882) (lf 558506284292014124) (lf 558506284292014124)) (lf 878296495806578716))) (node (node (node (lf 11208351879) (lf 10469900316) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 1026943874570682464) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (node (lf 8121131113) (lf 8781695123058330501190) (lf 8121131113) (lf 8121131113))) (node (node (lf 3489857554) (lf 126459138850916) (lf 3489857554) (lf 3489857554)) (node (lf 8120639541) (lf 806229005090111500) (lf 8120639541) (lf 8120639541)) (node (lf 6510338141) (lf 8560181039900245147660) (lf 6510338141) (lf 6510338141)) (lf 141304358887615)) (node (node (lf 12819095707) (lf 1144000075715706908) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 990890335318802468) (lf 1564735) (lf 1564735)) (node (lf 9076843046387410583718) (lf 9445723835731228196878) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 8265006138411358617658) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794187) (lf 1153057309057876060) (lf 1794187) (lf 1794187)) (node (lf 4132570630350539702318) (lf 8560181053094384680996) (lf 4132570630350539702318) (lf 4132570630350539702318)) (lf 116561320149032))) (node (node (node (lf 110512261243017) (lf 11543642156) (lf 110512261243017) (lf 110512261243017)) (node (lf 12953444521) (lf 1035953266137808996) (lf 12953444521) (lf 12953444521)) (node (lf 14698569883) (lf 8707863076682223829000) (lf 14698569883) (lf 14698569883)) (node (lf 16980599019) (lf 9445777915210640457808) (lf 16980599019) (lf 16980599019))) (node (node (lf 3825410057) (lf 963880281621315608) (lf 3825410057) (lf 3825410057)) (node (lf 9150449853405299277976) (lf 1044912086343639052) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345474257) (lf 8707863078881247084556) (lf 141302345474257) (lf 141302345474257)) (lf 70927023808577)) (node (node (lf 15100797085) (lf 1026913081534218280) (lf 15100797085) (lf 15100797085)) (node (lf 17114325151) (lf 1112503469786923068) (lf 17114325151) (lf 17114325151)) (node (lf 136904835916005) (lf 8707601877799440515098) (lf 136904835916005) (lf 136904835916005)) (lf 3416479)) (node (node (lf 10920940896786378440740) (lf 109964048597056) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5302181903) (lf 5682227753418909384712) (lf 5302181903) (lf 5302181903)) (node (lf 62129722695761) (lf 8707908128071660404772) (lf 62129722695761) (lf 62129722695761)) (lf 105562445316160)))) (node (node (node (node (lf 1335429) (lf 136353670062200) (lf 1335429) (lf 1335429)) (node (lf 8560118005452542083208) (lf 125358554284132) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14295916691) (lf 6051225685288554807304) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 8560280145480326545468) (lf 2056371) (lf 2056371))) (node (node (lf 918828892453707914) (lf 13423345728) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103916265447589) (lf 1112466082901360648) (lf 103916265447589) (lf 103916265447589)) (node (lf 9298167940976811278492) (lf 7305604284502109274124) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224768221)) (node (node (lf 8043618172539877081226) (lf 6862963500321660567580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860077) (lf 990869991333789710) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693605) (lf 8117306060842591354894) (lf 7315693605) (lf 7315693605)) (lf 141304358772929)) (node (node (lf 1017911383462019235) (lf 9298023798844391161900) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 56080328089606) (lf 990900781685899334) (lf 56080328089606) (lf 56080328089606)) (node (lf 15906726115) (lf 8707800036183045177370) (lf 15906726115) (lf 15906726115)) (lf 15033524320))) (node (node (node (lf 1105927) (lf 1135043454868357240) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 126457259884646) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108007568553951382) (lf 8781388844198808289288) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549845) (lf 8707800060372300988486) (lf 16980549845) (lf 16980549845))) (node (node (lf 679955) (lf 1736816) (lf 679955) (lf 679955)) (node (lf 1564851) (lf 999897532694511624) (lf 1564851) (lf 1564851)) (node (lf 123710025195679) (lf 9445471633052583362572) (lf 123710025195679) (lf 123710025195679)) (lf 9445872513900345000124)) (node (node (lf 121506572230797) (lf 1035944472997576732) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399599773) (lf 1062947928685772826) (lf 103916399599773) (lf 103916399599773)) (node (lf 61029808365639) (lf 8707754993589701623822) (lf 61029808365639) (lf 61029808365639)) (lf 3457321)) (node (node (lf 125906229436579) (lf 9150422829054728552500) (lf 125906229436579) (lf 125906229436579)) (node (lf 127557309112456) (lf 1112519963803762768) (lf 127557309112456) (lf 127557309112456)) (node (lf 139104127590605) (lf 9445804907121590779930) (lf 139104127590605) (lf 139104127590605)) (lf 864776899690758172))) (node (node (node (lf 1122313) (lf 102265856147496) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 1117018066141511780) (lf 7449468943) (lf 7449468943)) (node (lf 6376087635) (lf 8117504215927661133832) (lf 6376087635) (lf 6376087635)) (node (lf 141303956283625) (lf 9445804931310846591046) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893331) (lf 136354877866086) (lf 10268893331) (lf 10268893331)) (node (lf 8120639529) (lf 846775145632071692) (lf 8120639529) (lf 8120639529)) (node (lf 8657838175) (lf 8117504218126684389388) (lf 8657838175) (lf 8657838175)) (lf 9445881521099734106334)) (node (node (lf 12819095695) (lf 900814494748737576) (lf 12819095695) (lf 12819095695)) (node (lf 4228341807) (lf 1044933530847346724) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243941) (lf 9445732842930482954254) (lf 62129454243941) (lf 62129454243941)) (lf 3457393)) (node (node (lf 6912548903) (lf 116561655840826) (lf 6912548903) (lf 6912548903)) (node (lf 15906513101) (lf 1153057309192093790) (lf 15906513101) (lf 15906513101)) (node (lf 139654017663206) (lf 8560226089090658467876) (lf 139654017663206) (lf 139654017663206)) (lf 1144021519279570988))) (node (node (node (lf 7379454317793297612932) (lf 13423247412) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11678351528) (lf 1117019159479058534) (lf 11678351528) (lf 11678351528)) (node (lf 68725987057755) (lf 8781713103371979554824) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114816731) (lf 8707863122861712195676) (lf 17114816731) (lf 17114816731))) (node (node (lf 101165338640520) (lf 1117002668952191000) (lf 101165338640520) (lf 101165338640520)) (node (lf 105016045559963) (lf 1062947927746248716) (lf 105016045559963) (lf 105016045559963)) (node (lf 1153045214564942032) (lf 8781695091172493295628) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70926889590897)) (node (node (lf 12953297049) (lf 1116985074618597416) (lf 12953297049) (lf 12953297049)) (node (lf 1441222253865320504) (lf 999902477677985843) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 136904835915945) (lf 7674692296060883664922) (lf 136904835915945) (lf 136904835915945)) (lf 3441023)) (node (node (lf 11342766245) (lf 1026937276158738496) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 7674476113383164837896) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323209296) (lf 9445795905419894161444) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 1135012668542779456)))) (node (node (node (node (lf 1335431) (lf 123154631360608) (lf 1335431) (lf 1335431)) (node (lf 31888924573730) (lf 139652205445246) (lf 31888924573730) (lf 31888924573730)) (node (lf 134155184283858) (lf 8117261021547782684680) (lf 134155184283858) (lf 134155184283858)) (node (lf 9224480056518695862450) (lf 8560289152679581302844) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 42882966872070) (lf 139650862661696) (lf 42882966872070) (lf 42882966872070)) (node (lf 1098979476296319140) (lf 806234502379896840) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701915) (lf 8559982881516640485388) (lf 69825498701915) (lf 69825498701915)) (lf 141304224719085)) (node (node (lf 6241361947) (lf 6862999529118679597084) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311925) (lf 1071934784022142990) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081112293) (lf 8781388847497343172622) (lf 134706081112293) (lf 134706081112293)) (lf 141303956119745)) (node (node (lf 29140078370853) (lf 963886880033259564) (lf 29140078370853) (lf 29140078370853)) (node (lf 963880284776317062) (lf 1071965574978715718) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1126030764565946594) (lf 8560280126788628873242) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 15436636262))) (node (node (node (lf 4764852231) (lf 14228324376) (lf 4764852231) (lf 4764852231)) (node (lf 12684992677) (lf 139651399532656) (lf 12684992677) (lf 12684992677)) (node (lf 8120967255) (lf 8117414143935113560072) (lf 8120967255) (lf 8120967255)) (node (lf 16443416757) (lf 8560280150977884684358) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (node (lf 1564823) (lf 1062947927477813256) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 8191201122429109239820) (lf 122610245099679) (lf 122610245099679)) (lf 2089087)) (node (node (lf 14832607389) (lf 8265105201110486532124) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472885) (lf 846766893926080548) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108608643271) (lf 8560226076996030562318) (lf 128108608643271) (lf 128108608643271)) (lf 3359031)) (node (node (lf 125906229469349) (lf 9298023803242437673012) (lf 125906229469349) (lf 125906229469349)) (node (lf 7114276942) (lf 1044956071842349148) (lf 7114276942) (lf 7114276942)) (node (lf 1135037413930598572) (lf 8191201135623248773156) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 85771236016156))) (node (node (node (lf 21991843241990) (lf 11275206696) (lf 21991843241990) (lf 21991843241990)) (node (lf 12819226767) (lf 139652204839024) (lf 12819226767) (lf 12819226767)) (node (lf 104576584825608357357961242) (lf 8781587002582412951560) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 8781641085360360095824) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671546515) (lf 138555109113976) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 936825693676134412) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313297) (lf 8781587004781436207116) (lf 70925010313297) (lf 70925010313297)) (lf 9408965512754617893054)) (node (node (lf 105014032031887) (lf 900825489865179176) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 1112518861339328548) (lf 12953575599) (lf 12953575599)) (node (lf 62129454243881) (lf 8781713106670514438158) (lf 62129454243881) (lf 62129454243881)) (lf 3506547)) (node (node (lf 11745419427) (lf 1008908578629353530) (lf 11745419427) (lf 11745419427)) (node (lf 15906480269) (lf 1112518865902731368) (lf 15906480269) (lf 15906480269)) (node (lf 1144045712696983726) (lf 8560280132286187012132) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 109964250480692))) (node (node (node (lf 1171595) (lf 12080513076) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 135798813253640) (lf 1466419) (lf 1466419)) (node (lf 558499136593936412) (lf 6051171644292049518604) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 9372081034554964132026) (lf 8781695135152958406748) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 32437673615379) (lf 1026937273474383896) (lf 32437673615379) (lf 32437673615379)) (node (lf 9224227824150620029082) (lf 1071933685114978316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789603) (lf 9445804899425009385484) (lf 15369789603) (lf 15369789603)) (lf 70926889525313)) (node (node (lf 105563720745112) (lf 900818893063749676) (lf 105563720745112) (lf 105563720745112)) (node (lf 1581245) (lf 1044938479656304700) (lf 1581245) (lf 1581245)) (node (lf 128108474212521) (lf 8707709964190497603610) (lf 128108474212521) (lf 128108474212521)) (lf 13087522846)) (node (node (lf 15637749927) (lf 1008911877164236864) (lf 15637749927) (lf 15637749927)) (node (lf 61579094270030) (lf 8707493781512778776584) (lf 61579094270030) (lf 61579094270030)) (node (lf 111830139851395718072385586) (lf 8191246184813662093372) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 125357748936804)))) (node (node (node (node (lf 1335443) (lf 1144037459983581280) (lf 1335443) (lf 1335443)) (node (lf 58278008963106) (lf 1135024767264325718) (lf 58278008963106) (lf 58278008963106)) (node (lf 134155184283858) (lf 9445426594857286320136) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131061) (lf 8707908141265799938108) (lf 8121131061) (lf 8121131061))) (node (node (lf 96217938911367) (lf 15302459492) (lf 96217938911367) (lf 96217938911367)) (node (lf 417831) (lf 891811141637423112) (lf 417831) (lf 417831)) (node (lf 69825364451415) (lf 6936714439023520940044) (lf 69825364451415) (lf 69825364451415)) (lf 141304224653501)) (node (node (lf 4093878285) (lf 7084387479601361141788) (lf 4093878285) (lf 4093878285)) (node (lf 33538661785629) (lf 1112479278249050138) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099008067021611234) (lf 8117414147233648443406) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 1157564758855778496)) (node (node (lf 234211372563734562) (lf 1135001672419770412) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 114912455614601) (lf 1112510068198965328) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930605) (lf 8560289133987883630618) (lf 68727060930605) (lf 68727060930605)) (lf 17047249022))) (node (node (node (lf 10134560903) (lf 102265050841116) (lf 10134560903) (lf 10134560903)) (node (lf 15906349229) (lf 1026938377012543574) (lf 15906349229) (lf 15906349229)) (node (lf 8053850198) (lf 8781496930589865377800) (lf 8053850198) (lf 8053850198)) (node (lf 2040055) (lf 8560289158177139441734) (lf 2040055) (lf 2040055))) (node (node (lf 3557007379) (lf 15033303136) (lf 3557007379) (lf 3557007379)) (node (lf 2023575) (lf 639588116323221516) (lf 2023575) (lf 2023575)) (node (lf 1144037465621479582) (lf 9445579719443640451084) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 115457138711701987074490430)) (node (node (lf 52228882915343) (lf 9371954881531346681884) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697948) (lf 936838887815667748) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407143526599) (lf 8191345238716696985614) (lf 131407143526599) (lf 131407143526599)) (lf 3440961)) (node (node (lf 125906229436549) (lf 9298167918430513791028) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679499) (lf 1112518865097424988) (lf 1679499) (lf 1679499)) (node (lf 1135037413527748780) (lf 9445579732637779984420) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 1135014318951071772))) (node (node (node (lf 110512261111943) (lf 105564659515436) (lf 110512261111943) (lf 110512261111943)) (node (lf 131404458745999) (lf 1135030259722092640) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832853147) (lf 8707854069482969071624) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 8781650092559614853200) (lf 8523849851) (lf 8523849851))) (node (node (lf 14429642887) (lf 954857689203441688) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 990890333708189708) (lf 16711688377) (lf 16711688377)) (node (lf 15101321437) (lf 8707854071681992327180) (lf 15101321437) (lf 15101321437)) (lf 70927023841377)) (node (node (lf 122608365592719) (lf 109962437984296) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 1153057305299779620) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738601) (lf 7674584209669826576410) (lf 66527500738601) (lf 66527500738601)) (lf 3424633)) (node (node (lf 15503515783) (lf 1135009369001164858) (lf 15503515783) (lf 15503515783)) (node (lf 7449747535) (lf 1071986461069115443) (lf 7449747535) (lf 7449747535)) (node (lf 70926084202601) (lf 8560289139485441769508) (lf 70926084202601) (lf 70926084202601)) (lf 109963646165050))) (node (node (node (lf 360461) (lf 105565599039546) (lf 360461) (lf 360461)) (node (lf 417811) (lf 135803645329459) (lf 417811) (lf 417811)) (node (lf 139103322218709) (lf 8117206980551277395980) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889558125) (lf 9445804943405474496604) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 405355854314045467) (lf 7895918118056491204636) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 35738222026805) (lf 806229005224329230) (lf 35738222026805) (lf 35738222026805)) (node (lf 8634112179769926238370) (lf 8117261024846317568014) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926620958785)) (node (node (lf 123158188507288) (lf 7084387488397454164012) (lf 123158188507288) (lf 123158188507288)) (node (lf 17248559289) (lf 1112518862949941308) (lf 17248559289) (lf 17248559289)) (node (lf 9150634525732254580904) (lf 8117459189826991996954) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 13087703092)) (node (node (lf 15637749925) (lf 9298185939426093072448) (lf 15637749925) (lf 15637749925)) (node (lf 123159329734856) (lf 6936615357632695353352) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007251) (lf 9445624781828193304636) (lf 2007251) (lf 2007251)) (lf 136352864755832))))))
set_option maxRecDepth 524288 in
private def p35102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb327f7c053012e3fb6071813d02f13f9601f8fe49fd708b403f4fe986e209641394fe789b20fc27f2c04105813da603a83d51ed13ab62c385c8859b015402982cd1d593f8e11680829fc3116426f84bc9d5f08846d9850f1d5d3e3603a83d5026a3e32273c0e900a501ce105807180e20024039425d879a139c20241cb84060b020e1c1cb001e070a052c077008e09740524fdf82aa0b027eec45b0c2d3f6e00281009c6338c41f183e51cbd083610682c08e8700441e5473b85160322151c2a30e861cea7c9c71d1f261c7a7ecc5830b0213d42a5464f8c9e1c827ebc3a70af93f3603b846502b23f325b6cb6b16da0b027eac38507953f4e22f83ca9fa3048c08a8cfe85ef0a0c17b4fcf876211e27e6c109002a028a7e5cfcb19b6047464a4fcb823204946ca4fc98cde1b4a7e3c07f19d53f16363825f0ba53f0e1e884048e971d843a54fc1823e048c6674fbf81c603127dec65305813ede7db81009f770bac60a4fb9802e07127dbc00504393ed6126813d014d3ece08f80809f63049403e4f319eea1b1425d86451e613ebe05681009f5b03a402c42f585060bd279ec4591e793eae7d483ca8ed319143b44fa98b2a164c30b4fa7815a03127d2c02f00a5029e03b80a69f4702b47d0c2eb02013e7e77482c10ca61c82718cf9d1c620fa47154f9d87be0f747214f9b879a13a42004f5389ca3d4a7ccc6cd097d3e5e01480ed040201ca7cac6c50ba53e4e31286b29f2319ac17a4f8f870e185a7c6c02701153e2e26584769f1313b42024f8789c210127c2c11901013e0e01e8ed09f030bac4444f7f89823df623084318c8a10c27bdc0771ed600240514f7985d6086a7bbc459097d3dd622c86c509ba12fa7b9c4d707f51ab631786ac9edb01d47b64f7180ee3db27b7c4d907f53db601e80a29ed70f5403b8f69826a022a7b3c6450c82130a7b2c3bb1ec7191432084ba9ec3141c2858dec9ebf0ac430985449ebb0ef47adc5390ba13d6628581e50ac93d5e09b81809eab194430b4f538d8a12fa7a8c23704d53d3e1dc83bf1e9b0a1c14280249e97134c66d4f4982a212f27a3c3f31e8b0ec423a4f439e863d1426684d31ce53d167a18e59098e39827a1c4cf09b213547284f419d320e6278cc14b029e0b02417c0d9085d208e32083611e311b4e32086d28fd70a0416b829485e70a0c17947e78fce1fac41786f710453cfe15582a702c13cf626f848e85e70d7c17946598c7e196279dc3e107ed3b9631f8ee48cbb18fc32e4eb78c7e3ada79cc2e51d6d1cf639e876b8eda1daa79bc63f05c6195a79ac451027e03f2799c0ad01f93b962bc8ee49e6303743b4c40b08611d063a087430ed13cbe0ea8546852718b416d8281066e06dc1494f2d8a26185a78bc63f05c63c5a795c63f0aea195a419c63f1e2d206e41188330dd2206a794c1d304c120ae1b285d08ea31d4437d86e510553ab60f382a31d5a1ca2793c1231925207e1b0881e9e4b190433286ce9e4701e403a8f2317e2045c5f34f238242044c60b482785020cdc169863105291fbe2b087fa8fcf1fbc37986ef0fcd1fbe41386fd0fdd207e03c82830ce20bea39fc73f0ebf1d843af48178c5a1aba3a8c8170dc6207a14cc28105311cbe39787510ec51d7614082d305291cd639a875c9e43182c3554f0986ce3c2278fc6310d5d1c8e39187409e1301e403b80dd1e113c7631f86271e360aa432b47538c7e18ac16c86568e4b1c943a985f69e3713d42a347358ece1cd278cc6710da51cde392873705451cb639f87610e593c5e31286568e9f1d443a74f158c1e0b02789c635052d3c4632083650da61b543078f0f84aa0b02786c6650d563c2e11f86ae9e1312e40b04f0785020a4a14bc281052d3c160cc81e69e0716242d24f018cca1b4277fc0010242031277ec2e101aa03ba77dc18903c13be6205841c8d6b117c084429185020a42358c6b50bf61ac277bc2830cd60be277ac63f0c4e3b62779c28305e53b5631f8ed48a4f190c0ec84fb0a89148629085fd0a4d3bc634e872109120b8c314865a9ddf27f453086fd14c93bb615382b5041d3bae5008a710dc229ca774c37f06e60b0239cc075048e0f5c015808c8e630b7c32e425184a20a8c39887610e710e661c183989dcf18fc772c2e30cb93b8e28385e514d53b7676e82b70da9108616d82e102fd106620c85ff08413b862fd860d082d3b7e11c808c9dbb1904217860d0d9d3b6e0ea85489db30b8c32d48f591ea23ea76bc2e50cb93b56172865a91eb23d4769c43711e53b4603b80a49d9f077427a85449d9b189c32a4ecb80ee028c052806d00d603741b182e11d313a7603a8e9c9d93141c2d14ec783ca0152762c58d07953b0e23086169d830d8c1604ebf8b1a16e275ec46507953aee34485a69d7300cc02a4eb78c4a196275ac50b03413ace00b800f1d63082c0364eaf8b12168a756c76d0e6d3aae1ab82609d5307f40364ea7806e0262752c20500d93a8e1e78402932714b44c94e9b86ce199474d4ea181320ecc10c4e9f81d60b0274ec3d101193a6e32084b50e0e1b4a74cc64303aa0b0217bc3610ce20bda74bc1ab0372009274ac6410b9a25be0ee854a92db25bc537855d12d925be2a7855312dd3a4e2a78a329d2307542a244f18a9e13c42884e8f81aa10ba299c20903ee0b020d8c4f10a65069e0d381b10049) (ReplayFast.packedGroup 6 0xf4c0ff85190b7e09d40e186a30eb9425e1f2902ca12b18dc3f55021805207f41378fe904ea095474f9020a127421c6595091889211d274fc0ed1d3d038621580e0a11f112483e5087822201f2828c3ed006e40b281cc5190b713a4e26a847a9c0f08946d94085a0a2380404283b11c0e3474749901d827a051482f8d6e9ff741a46d94e079c0e3fec6599087203a02141f58e0307da38248288e01076640e484690891b65423601582390111422e1028068a113143c2d34e939d260212843cffb196602141d89081010a421c7498d1ca10f02141f68e0907d6380c08890511c0202141d88e07207211e283bc6c5097541467038ffb19660f5409a808b005636cc2878009011e0884042907720a238241d990291a3a0fac7018f3d0cf2169a82fc0ad022e03f2042ce0720be347404281511c0605146b784512105420609e9080a10b035c06d8024a0bf021482f90791c0e420e2c483b6a03b0884113901d0111420608881271e6635ba83cc44d089235bc0a48e02a0bf38047fd8cb31f1a30d4018808520bb04f404b5057828e043417a87570c1a41562fd8eaf883a124241dc13507aa023a042cffb1966381c83c80851a3a028c00a80091e7235bc10ac5892061021670390790b12021461a905d042a3fec65980270112381c83c90811d5d08567fd8cb31c0e162482b9078810b381c2c4905520f23fec659821521064174042905f1075420e70390791d5e3fec659808920ba420611c8db30a1e0edc2d384492072380a83fc5390729415670390791ff632cc2c49081186a41fc68e80a3002a002479c9054a103381c2c490791ff632cc0139057011541fe703858920f23fec659821520fe00341db8447089a04246b7507f9ff632cc83c808b042b00c408881271ade02b4003902f042a026283ec4c708e941ee0218024a0f3380483bcffb19663e3461a8f7b1a3a00c409a83d50116003401586b51b6635bc833c0ad20a706140034eaf9c0e38242c38eaf1c02414c68e9067076e41d622684491ade3f3470150679ff632cc7038eaf1c02419c70450658012028a757ceaf1c11416628785a2a0a738248328e070bb6382c1c090530b0e41640be84e51c0641ce22483b6a0cb419470450719fca01a2837c44d20db161c1db506b849e41a60c28218a0cf161c82b50659c0e161c829905d1d9238147fd8cb31c0e16942d186810a1e382c6d99063870208e4830c1ff04e94166703858720b2414a82ecffb1966088482e8c35004e4164044505d9ff632cc110905f0062417282fc111011e02241dd800d0212045c6b7505d9ff632cc1109059011e02241dd800d005604246d9905b9ade02b40cac0c9032a001a82ccffb1966415e0939055a06235ba829ceaf1c0140760158db29d5f3fec65981351c0e3abc2ed8e0b09d64072828c3e907da380c0a88d1ca09f1b5c38d504d870205fa825c22d206541263068430a08f082c13950398d0240e42728e0aa08b06240125043870209ca820c3b508ed40fe2a08efaa07b11947a9503b8702382a81cc6790d02382c1c090378d8a1c7281ac0eb1dbd40ce0908080a06311341db502f889a3eba816c52d071d40ae01481fd00d13fc61b88ff0a053096c76850278a6609ca812c4251db9408e0188096a0433fc4034501f84b6029a80ec38102f9406e018824f013140660188098a02f012405450158a760782809c4bf1f3b19c41b082f49f2304fc79a8001012d3bc629c83989dbf07d410382c09dbb00dc1c64ed38092028a765c4511c053a4e05380a304b6012470483e51be538c61e98ef08edb00f4765476787b60fd23b0c63708391af63208edc8c9b01d476f463d887a3b4a0d8c63d036118e631c864c8c7718ec35e46bf8c761afa35dc63b0d751d662a88e92851b09e4146475785063e423a3ce3107b63e723a2c7610e89115e3a384568e931d9c3a447278eda1c9a2fbc7590bed1d563ab85f68e8b1d542fb44578e8a115a79cc12701160eec0844ea787ce3a9a797c63f1e713cae3218f2e905f104c4174f018c823c0278ec2e31e55159e2b38f1c9e37190c78d46b580f21ad276bc63f1dad3b3631f8ecc8e6318fc3984ed98c7e3b62767c6431d9d3b6e3218eda821701e4085410780f2041a086c0790219043e03c810e87370e0c1cd439587060e52054c07701511b3e32086ce85f70a0c17d42f985060be236bc6410dad1b4632086d0821301e40844415870a1052047c075011d024603a8090811301d4044465b8c7e196a32bc63f0cad195631f86548dab190436a40b9850e02e214ac2810529151e321854692df190c4b7454b8c86152a2a1c6430a853a463218e908a8b190c2a245498c8615221cbc383072d13fe1c384fe831f0a140c740a380ee028a046c0750119022e03a808a9d1f1914747442d8c8a10b221ac645086910be322842e886719142194f5f8c123d7a77ac5751de94046116900f8226020a806c5891d91402e68e8c35201303a4803c03100a53f7622e8fdc9d5f381c7578ffb19654016076820700d1028603b81450d6a05f400a80b306e20df4050900384a60b02800c6b90b913ffe21184251c063d2622c84df1e913ff612d85d09d5f01d41ea81351d5d3fee7f58e069ff310941c64eaf9ed2023c0158eae9fef108c2128e0308b23fcc7fac1131add3fce0a484bc9fe30df47f242cd839a)) (q (ReplayFast.packedGroup 6 0xdf40fd826aa25b13742474fab87063eaa895c58d0ba544a601984e6869f0684001805484a30d3c128512783c609ba0aec15d0145449627a8616a24700dc1f38096a2431094253511f8b1208626f9c10d1be604223b6c0430ed9444e1ea9112a23b0b1c31c511b849e3a9a84cd0990d69445e88b80c4a233123c245862f0cce185a88bc00100a5445633883610da1444e097808aa103056423280a3014e0f2c00a82572102043a888c1d909f6063a3b6c3970eda0e62106c0dd086507e60fc820ca21f1144886c3e9076d400e05190031da1442e01e902aa1f305740af82c0a0070d8c80150f1805200f475450e5882610c2867c001018942660ab908b87960434840c67305e941e62138414a0eb162c10c505b808a011c1604fdf82ae3f7a81dcf9d021d40767ce84c29fef005c0e34ff587063b12765c22501053af6014806a9d4301341604e0986be0bd2701c58d1c0301e475e4df386be1d5a6d9c1e51d7135be26584729a3b00c402a4cb3830a3a820c1c027011502160429081032a060a61ac3d7048e00ac048419587ae09040474183986a060c0ca4c35a0ea30d20cac19521023fd46594b67815a044c0624b65801a01b20c1cc3516ca03b4042818321320a446d9819522192d9661a8183032a01ca255c62b21c906560c18c351966420404283a11be6065468e91051c060f8c21284ab01c611041c684c5098e133c0008e011c1603141e9869d022643c424749058052422a255c183186a0e846f981951a3a4414701842507c600f4659908116ca2d9c87c9029001a382480e8e011d9613142758e0b0d7212942558451219d06566598c3503060e846f99081010a0f9c01b820b032a03b41c6838f0a5235bc6d98ff71c0210640908905206535be28c823b0af6070c3158294832b021461a8183221636cc1d08df3006e0f9c6599081071a3fdc7008121206640ec0ca8475015a111c83c8d6f015604227fbc183186a0e846f984251c06108c65984df08b23fdc7f9905b0105442e10580290a3240ac11d8fb8a20f109487d4ff59c02106409089268307442c6d98c35220e03b41488cb303063fd4886ccb300fe21bc0cb8850a21730d48838183010a00a4076823b03fa01b400b90e6a2130fac09f809aa20f30d40c1807120eb07f47fa8cb2a03b420483a812108ea131480e8178a20b05447b85103814a440678c8f708307060c65983a51da604f40a881451c0635bc87fc4511e6543f6275848e9d9742045b28b67014205e46b7813d02a23b2c79950fb87ca14b41c550f9807a01a410381f51e3202a47e9c26702ed381e2c88e058b1e185a0c1ce051fa638040c18e06a077420426284d52076060285dc6350531241607180670196065c4824eff89ca24aa703ccb31c0e40ca48ac1490211060e7008c3519663474840808516ca2d9c014823b217207f4704824f20a237cc021902b01c603b420c90e702423bfc48a801f03060624003826106c602b41ae81071add3fd66d98e07030a42ea7e9cd1d19660e941c180851fea36cc7e9900b1c11435605681131e693f4e1e9858d1c0e020c0898d6f00f23f4a7facc35008632cc840808516ca2d9c014823b217207f48158e0901c603b41f6824f21a6162c1db844721ce060c86a821f00020ba4062810d1fe9439e0e081c50a3a0a5286ac007013a02b486750d3803e02ac0e08289018d42de1c7824d0a521742835c2252065402e1128ffb8b1641aa61accb3186a434c8058ffb216d3ffe7ee86170b220f2a7fdcfff1ff637ca7ffcfff1c022d9c5b290db1c120f9486a4fff96ce2d9404290db1c123ffc02490e71da236cc87bc24d21eb162c879c185044a08627ffcb6716ca436c7ff8e08a16f402c86990b6a1e3117c6b750b7a16e01247698ed107320e5c81481510296094c877c5450c2210ba85bcc351c0a02146f98033212e38242c690b6a1db3c6c2e850eb83c60152874c58d1eb5432e1f590caa1cf14641e9823b03fe16fc2c181c30d461a74872c2d90cb1438e00f81c4a19f04f486750e185b20a52869c3a7075e434c7fdc049010a2d945b390291da63b44704814f02960934129858b0a663c641be8275044208ec7fd50d39966434c68e8cb3075e02141e98c3521c2424c6d950e1810a146486890a71c11437e110807ea1bb119c30b50dba03e096c052814f02963c64299837d04e543661e985b51fab1a8c3488fdd1faa185a86bc35d0ead435684090750b160eda799c1131e653ffe6f983e51ffe434e8668e009fff00cc7ff838ca13308ec84c50d18b1a08ec2dc50cf8d6a35ba866c12100f9432e09f8096a127089403f5081810a420484990c987ae009c863c2410119431601b80069137109444d50c39dbe01a2860c6970c2d42fe1e990bd8d3a16d285dc1e3041606842858e04a17308ec81050b7a03e096c0a885d11c0614a41f1838ea16b14a41c750b38e421c7c858c6650dad42be1b086710dad3cb628b8f2ca15b13d42a250ab8e0a1aba853c3ed203507de853820903ee42a678c80a3014e011412b82c0a14f09d4137837102ca0df412990a58146011416050a38cf211e284ec40b085d420661a909d1b66424c0938d6f015a04d4700844d030a427c6f990a31a3a420476950a3a12642746d98185024e35bc05690a18062001a84fc033000d427684987390109426e0199096a133) (q (ReplayFast.packedGroup 6 0x3ce4952c01501454a8e3148ed4a5431b240a984bea2433b5c773807082731124890409182720242066c4d307ed02c605880cd01f94a7e76a81809f4b038c7d2502387d6408a048c02b01213ea630b8fa9070e4612048c24301214a760248ed3072e04f421184a6a537138c200529982a23dea94bc2d705214a56021806ca527096c7c152918b1640c2947c60d0bf61072946c2551d3d4a2e1e18024a513096c8cb52878a42227a7dcc0091f714a161f2924ca5070e7c940c043073149fe27a8542a4fb1924452527b81c613140bf4e9d804e3a7293cc03d040e07d478c80a89eaf0ddc7ab5277826608f404452758166050c084527385aa0a42938c133011149be0f88189038149b60fe8274a4d7147428a8616a4d33b4412685c8a4cf059c76943f989920fe2932c24f240d45c61dd9170a4c70f7c8bc52618bba0fda927c3e7249d497e1ef83f4a4bb16341e991851f920f2a92dc51907ae091c75f50b7806e42dc04c525984560bac0809257800a46d292ac50f030a089c2c481a5236a169c14482e90cf20d0a929c3d70492023a7dac3d10c9903fe07f8fb5042d494626c83f2a49f00dc76e809723cf108c8f34ec780623b1a926c033071d492e051817f008a011c774524981ba10ba923c5fd083d491628c85b6a487051476951bd87a246f2920c0b7082948fe2628472a47b0e74509523b849a087a91cc69f0b6d48de1ba81fb04e944f622c84dd22790946128821ca46b0f440c14ea180963a82919c159021d48c62f583faa45f192450a522d82323e42915c383079548a60248396a44f03542185225874e22627fbc0091fed38260868e090211488e7fb8068a4430bac07d4871851621c290fc30110d948761f38edca20318042fc9100a04704fc811521b83c6016290cc11f242f08bc0415215884a282a353c6a90d4e147a909c47f0c5e1aaa25ac4b523e70d9c36a49119222344c2838d149223142c2878d50921f10bc47a430d86320c7c18689a6921b243c4b0890d05fe24424b0c90f06060c244ba495da3e625842aa895ca42308ec8c4520f845a08a470f520d87ba46da4bfc42f0735243e4878973062a25fa900c28305024802327c6990c9d482e0c28c9e930b04dc1a040d381a6263c4be82ff1309034e069897f061625d2069c305062e25ca067c0d3019e0092904c3e10131481e1f09018a40b214c2b088c8a40704dc350848ca40304dc1bd86a1067d3e461f58f90a3ff144c7ee51fd806200dc5f64a1d81b2009250cc637052d23be06b802491d332a42878cec812b00c404a48e791ce2864474843711dd286621d84391449239e50c88e7087a28728fdc2a50cb547e601b83e7013947de26683f987ba0fe288ec61f223947d63af874c928315644a051f38ac2155c51851f1878a47be32186410b9d1cee056873a9487012c1cc494b823e01f2079c9d3125203cc4a548f591ea18f451eca430872292a31ec63d087628f28f6c5691e35256e4ad91ed1452157c51951ed8aba1584515495b92be25842ad895aa3d7161c1ef83b6a3d3166c1db51e7827a12f28f2c1211951478e7f58de6a3ab47546e783d119520f348efd0cd1bad47568ef91d4a3c3132423a51df87c20f741ed8d131bbe47766e391db82a23b4a8ecc68908f5475e0218396a3ab47548d88dd6a3ab0f4c6f383d51fd632a2249c037071d123624683bb0925474e1e8808aa3a30f44201508182b2420400c80a2a39f04e48e6c23d011d472e006808aa3930b8410751c786ee09c28e2c12b0d693fce2328ff2a38740bc064830b08f147063448478a37f113482f51bd873e10028ddc3eb094d46e60a280a2a0af05147b84351a0ae0422166c0312032025c02a805306a2033416651b7899a0fca8dac589043946ce019838ca363134c1f951af823601f28d6c3d7218d46ae36a86cf054e16fe2fd86588b6f16dc1de85bea35307742a251a788ca042a8d2c0251e9a075c160472d8e5a0dba333c6670cd20f2a12fc25f2347053c05351a18742010c778519f87aa04d4245519d8e3e1c743128ed8a3370f348ccc4e90809465e0248ed0a32b197c35d51938dc20d341b651918bf2181c20e518f8c621faa2a9c55312c225742a8895a8aa7154c2af8559144d154e51885531455463676483b307e9462e1f083f4a31316342dd51878cca1b4a7c5c4491f15461622c83caa3070f7c8c0c5e107e945fe36285d4a2fb08e4048517b86ce1b5a8bcc4d70bc60fc28bbc4c921211cae23785a08c9b00ac32645118e5614428bac15102fd028609580a0a2e7116425e5171878a16e28b7c12b08be122a3a4c24d1d4d13c6278872b8e921caa8b6c0451dd145ae26e9076a2d304d40ca516788be04328b2c44d08e9458e31f857a9c0b16fc2dc86671c0924562328914a2c3209c0e1515f83fe457611d8274a2b7044c03e5159825645228abc38d087203128aac1510145454e1c0915182a205f28a7c69d09d6123c1e285b4a29b18442cb514b849a029a8a4c14902f9451e07480c4a28b0e0413a514387c20fca8a0c2270bce162428485a2a27f116425d513d8d3a122289dc757021d346e1f08d1aa27306140d0513587b644d43b351378b1a096c05290ed0b7144d60199134a25f40a4023912ea26b0e3c2ab8eb89a370f6c1ee83df1bfa346c6fb913382a2407a898c151097d44be80f825b1e32) (ReplayFast.packedGroup 6 0x16dc34e8b85002e01ba5c2c3a10a962dbe255857a80df41940374b2192962c825b4c27b04fa08a410e4b6187463a8a590d0cd16d22dbc590845f00f20f4c13d827d170a2d847fa8af30b1638925c2c27f04fa43125b7c27f04f601f408c8b8516de04fc2288102970b433403e811916d20f4c08884df1e7a1a745c292cd260a0212966c3e124a14b1e2719304a5830e7c201524d88be04ac24750c782d64712832cf2f0b0537fe3548dfea0bf050c0bb4205840a01c281ac39f1d453896127821e905720ac2e74e1d80524b325efc3a300e6082c96384069757051c1b8817c96670e7c7cd4af39c4a2bcc03e81111c4a2bcc70e8bab0242047c0898bc117022ccc1e684e900fe117c24786a917bd40b627a856b1d2138767128af31ed62f041f08e1d04fe09f4003803115762a1413b83f3098a252c03e8b810222044c1bb8f57166605f413a80d1028e3b7a810c4c507e53e961128b5897bf08b45ef4edd81c6031a754c5e707e9389e01380889c4b387471080311576009c044811104fe09e40644e2184fe09f40034e1d8442387403f8af29c3b088413d827d048246d45ef4e158066014a705c3db249937fe22f8131092135ee1ef85e107ed34a6694806b206a01b2694c041007e3a7c76f8070997f0ca4199817681eb02b41db821f01ea0312620c14908ca04a40844b6589b61012458c8b1197e3e946208b651a5200f47b8915520ae04f470e90ff1af52d965b28e0b1f4a31046ff839f1f36385445890cd197d37fe5b28e0b1bfe00dc1f38b891c4240b47138edd071e409421185291c3a138c20283bb077a12f42e8813d049a02726dfc0291d512e265c488b1197e3e946208b651c16082c1d1804300da3a8c20180291c4a0f346df8233206638525c4cfa518822d9470583a3041601c40718407098a37fc220842509c638725c3c2e50cb12d964588cbf1f4a31045c48b8720be34a41f0918b07e601f403f822116ca38842f08e2720424bd25b2c3e11f4a31044588cbf17122e1c105826f04ea09347f884d30226026c7538e151af604f46ff91c507422d9282fcfa5188200f48aa92f69ed70f848d848b19f4a31048328e0b20be35ec056923502224b6c0138f6b1c2a106422691bf018a11d409e80e3087a13140bf8731116141967d28c4120ca0f841ef8d292526389a832cfa51882009c1f98f6b09a6385282fc12725c63e946208027254d3e967d290091a513e969608cbf1f4a38941eb905f1c2a419404292fb1c3a455400490c6a0cb41940889116a0cb4b0465f905f1c2a41940a28d7b022e4b9620c8842a0bf4b0465f8fa522d238927d2d2c1197e417c04292e51a523e9470a8f6b2532002470e83dd07ea17748148e269f4b4b94694930120be021498592fb1c3a05448aa8fa502f14c2e82f8085258232fc9728d29024e35ec22691bf23d604f480f8e26a5cb417c04292c1197e0f849728111026a049c70a8d7b089a0edc23c859b07e94c0682f8085258232fc26293011a524b9408881351e8e3852980c4c520be02149808ed31bfe4c261ed83f2a603131482f808502a23874979c3dd07e5417e9608cbf20be13a420c84e701d220dc018817102d64194694505fa58232fc1e88401201234a4273802f006645540518dff1c3a04f40a2839d1af63884228905f1c2a3eb47b581e525e54b0697e8e0b260213a42718e151c3a01f408d8d7b258234a40a28ed3014637fc983c02f1ff14c0697e8e0b26024c161e78404a60700c47f753019fd6389223ec47d07954bfe2998274a5fb4bdc27380311a5200bc8aa52fb87ba4be626483f2a5ef483470e52f5844a36fa7c7c3851f1d4266006801121314bce0158dbea5e30ec41f94f6b9ed604d4971d2e31a514bbe3148654a5db0f7c975c5dd07e9449e1269126a5d311241f183b6a5cf00cc7fc511781d2445a971d2e51c16474c91a800d005631046df803125c6061470a8007258202b470e89151af54b961f08195211a38946df85890a1e089c1db85a7088e0fcc33c84c508de38541ea848ea58311241f58031092a4b046bd83b7219a32fc0938589032a3892960c0931c3a4b041f58096a5c73e348048c40a5c3102c21652df8892443296ec5e70ecd4b6e1e8911d8746100a39ac2211ff50cc619890d68c3f187c39a911ca0cb41948e95045870601348224ff987c63fe296ac121023e30da8c9c6d510460d6c1a04f058cbe4b548c9468b8aba3c12331c6210cc6167434541d18226045c66f41b183a217140d8473d81ba058235fc73d0d7d4b6617d835d04d94b5e30d85610c710db6165861b060a198c1b692d58e821a2a30fc61f05194b4e3188f06a5a31c4c16f8eb6a59f3c342e752cd83fa0712965c6250ca94b2603c807517ce0bac5f552b180f24ac2963c17504e94b161b286d48c77197c31d52c386ba0bea960cd29027e3872909c35d0ba53f6e7709212842f086c10b83b51fb54afe3d285610f71206e15d82608ea31d4440d52bd85aa18d40db82968e5b18ac95e41e785921cb40f352bd85b2196a95dc2d90c563c1a85bc3e7216d4ae61e483bf256f08ec2dd52b5849a09ca955c60b0a3d20169558804a5671a7c2dd52b186ba3bca8c7c07900ea05c48c7813aa55f1aa42dd52ad830a06928c7c3c7077e0b5c09b8295231e18dc24452ab8f6611c440952a98f221e3c01252a7828a)))) (q (q (ReplayFast.packedGroup 6 0xaec996c04720054cae12b80a6a6530124769814b20054c9e321864500920e6a992c14502154c8e9918119024a366a991cd790236384a5b4c23b0a3207fc28881c305022da298ac3df05b541560a2845f02561ad40858015016e4bdc17a875720a94c3e11282291b794bde12b814f0151464e3b68070a2c711342248c18a21b0f7c1ee8e70a1bb465c12b825323b601243b683a107320e5c0388643214b3a3c30a8e9e9fff17842f18e789e0f132426b8c6a979f132426b8bce997f0ddc1c08b88979308945ad4b6996d2094c12b8b8183462dd61be820904e92da676880a704de01140a7853296b30f6c1ee8c4694f3096c13c825f0b1a174c53c82710c1e0e043694b3f847e1aa42db487387a61aa44399310966f142c89c48ef8c860e6a3b6d19704ae3b4c949803d0416081c3b6806507320e5c7af80dd1d311db6103820b232e095c1298ed307064a4c01e80771e9a1db4345839b0c86149c4774b21874a01b258bc18520e92c161e98ffe96030f948d94a8784b616347ca4a85845230ea541c229186d29fe2c5910e94f70f7453bc451076d26be224858b221926ae22684491b15223614382830219035e86f80d6910b04ac0a28879a54a1ad243bc20100d121d623490dc90e70f14247427b87760f142de40d79642035c13d8b0485b7178c1fa429f87be46c213ec649088909ee06b827b04fa0a7c58b858b043e09348e3429f9642163495790cd16150a6e318829484f3054405342778022008c0e040db8d520d0206bc27714f2035c13c826f04e20b6c13b80a71da20d6406d804705820a7c439427981ae09dc53c829b04a6095c43c8ecf04f209d41be887510ee19040d1487d8c6a3c1a43bc27b111a2e0213ccb01053609dc53c88791d9e095c12980d704f121d653b82f484f309ec13c8b81110a06dc435887710ea0bd42e1867110f9221613d8279041e17cc16a82f510d521e612b825301ae09dc53c829b160216dc43c827506fa068c302888490f316dc13b8a7904a6095c3ab89ab03f6078c13b888510f2181478c49ab84f609e410782d505c626b44b989af135608a42ad8b7494ef180c0d14887867a213e09482fa8be717ec305852283473c6485240d7a38e4bd4580829b04ee29e42f9850104a63b3c0d1825703c607ec43c825704a601dc04f80d683470ddc0d182748be709dc53c829b160216dc98a86930d3e29ec0f1827104a6095c36885f303f621e404f868b109e0f3c75185b90b1e3a4453e487984ee3b4c53b80a2909f09dc04f868b02963c6474c884e90e709dc5428f188be73c5c13d82790be6083c16a82e110d621dc439887910fa32fc2ad81511791221613d825304ae15143ab888910ba2214443854f04522dd253cc25b0b1a3ff481485d304de09c405380db06ce0b6c74c4a77808a29dc16041a384f2078c10781a305aa0b8c5a6887710ea155443c40d784f206dc0fd877f14f2035c74b4a7d87360eaa53bca771d7229f253dc27b04f2464a53cc277215a1a2c160839b14ee2a0c542909b14f9213e1cd8a7e8d17191406e82c08beb1a7c8c345f3a1262d62288c64322c50a7e5b48a7a853729e42a6829b053e17cc2fa827b0b322cdc0c8851903fe16dc13782570eae222442e884f110a14443454a79a64609dc97b8a8714f20f4c35492af078a421c8cd8b3e950f471c13b92f704f609f41268257150e4c3c5424a8786ee09d42998045014529fe53f8a8514fa2a045434a7994f2471a540c5e30ecd29e613b825706ee052c0a282750a6629e48d78a80a64714648af81ff0b6e0cdc0e153218aee09d297bc25b0b1a47bc81485d304de029c06d83670a652cde4a59093166d3e9629c8ffc967f123c262807f1f4a2cfc1ef83f2967f4bdc59f531f84de09c416d820e834709f413c81a2a5ef089497b4bdb87a61aa409b8f3c97932f2435c8bdaa0030fa480048ef807a01dc76f806511dd4c761be8274a62f18b42914e2186ea09d2580cb211c422c04582c94b16092236444888d0b86221a710d3171c4148ee4a580849c434a4c5808b8097831ae446a4b8192962e02580cbc10d520f4c590827b04fa16ec8c485851c4200bc91d8b1725ee087c112824d16024c6e0fe826ea4771aa41e985bb0b0a48ea5e0d0cd17814c66277817c97832c84585929317824c5e2c5803d247709ec13e923b1da14c5613d827904ea464e194833710d53c163708f04a29f08a47c249619e4a464a1b6c6f306d90c3618689609d630f4c8a7406f847601ba30fc3a31d610b1e163861ea6270f447c4480582222012950c4e525414b5e37792d6a04b0f9c812463d81c618f2070c04b01c140e611d9038a4df0e8c75941b18a9e06c2901c02924dd124e1f38492a39f13ac901503d87aa473a817c3d1011d3c760a4903c9c4b045c817409187aa024250cc2d714312e1606a8768905f19144174b458c4e3c7258bcaf3162d2c865a290cd16422e125a2cb4516432c842c68e2496432c84988c6a907a608fc2dd530f8b16087a5a2d0cd21262d140fe8b21261b08fc97a530b879e16e2980c5eb23154bde13d827d21893896579858504f609f471248db91b2225c37988daa55f0f4c95752f586ee09d2971c29503852da62c58b689b7f010c1cf8dbea18b162c10e5065873a3a8a5c2c27f04fa4284553406f87a6082c0148519038643440e281890316) (ReplayFast.packedGroup 6 0x3c1c62d84d118c552be28081a0a95b0af4130530d84164c322f6c7450e9a17b2a55c12529531a147c554a5821204340a394a4a94f2cfca52c2f50eae16442da44db89b64c12a51c69d09d61c72a50c24d2795527e11f9238a93b0f14248549b87be3532a4cc35504e5525e8128c66a92b0ecc92854938d0a11eaa36d1ef28d95246110826f049a52441e79457258e51e4a49901918724094619549387ce0fac6fb54919fd6523e1128dba96af08945ab548d844a375a439d143098a21caa45c2251bb152261128dc8a90f08946b3548580d23fc413a5483844a3742a40c225184d51fe1109474a8fb1a3430b547b844a3082a3cc2251a1105ee80383e12286025c07184c502f551de35483d30b794f5e1f09143013613149eb5475806234741f09127013151ce1128dcaa8e33fac1128d14a8df12ac32c8627038d51b6160946304e651ae1ad85d2a8c70954a3154698c8618fc2c040bf817e020aa33c37904e9519614082850381518e12c82c0a8c343346e5545f87da026aa2ecea70b8a124aa2dc53304dd51660f29138a8af0e742014b65879a2d929ddc281277551561f08ea8a8a706148da545185d646d400280faa89f0de4138544d87f613646ad544b83fa00a459054498702411a9b3c5f90c0619049b35447805218fc2b993551d3d51160a2810ea88704a40bb5441824a04646c4543fa166467476c85fb0dad50f623583caa83f1774a0f543b85ea041aa1cc3a71fb150de1c08270a86b0eac2015193807a4bdc9499327232e464c1cc82531ebe3a7a806c5e5201907c687881f1074a03ac99f53f38d064fcaa19cb491696068aa18c3771ea150be1d18f7100e605ac203542d884a4dc2a15c4d107e150a628785071bd5509e29c907f1486173c415842f0c1a1b4aa12c3eb076d4fde28793f6a8471a049f954218962173aa0fc5d90bb6399a2bfc5250afd507631a87eaa83707fc0149294a83318343554ab3849a47e2558cab315620b02a0bcea108560e6aa0ac5870bb61682a09c4e9079a123aa08c5870bb21682a07c11f1c1d503608f88b0a81719042ea5409822633f2196c32d0219501e8048c20a80b36c48128db6a8070eec2015401867e092a9ffd02518d14ff62248c38a7f7116492740d589c603529fcc4e3080d4fde9a492b5227116a628785a8a7eb461c2e953f38bb64daa9f8c50f268f176c9a353d386ee4f4a9f7c63f0c821c7a9f6cf4d1d3d4fae7ab8137239e4fa650c9330a3d73a7c0c040d181a2060281fc255207d3c3e7f48f0e81a303440be40d5829a10140bf83bb01aa12f2395c5871af61cac8f553e7875e228a778c5391de2290c9e78532a7cb49d429953e38b0e17742d253e190ea043a9efc4ed080d4f761d18406a7b73ecc04253d9855209829ebc13d02f94a561d09294a7ab3a7c83853d3846e09d29e8c51b0c62070a778c5391de21604521804d0ca60b049e7c2590d8e17529e6c5830b0213d4292417b827a05ea9e5c2eb0232085a95ac1e325694f2632980eea78f0ee4202535f88be04c42474b91a64e2e42869c00d21a543ee2ee93468887441472e8ba9174e06440f8910301c603ac734933f07d238bc21290fb071a11042218001099e0314063811f058d4cfe01e8877005244141c19327267e4d7a88fc24d223d4f1626f8f76a20700f443b9102a787161c2ec8ec8a68304ac9a053c188924702194c17d06aa0ca43ab53bf8256117c992445787c629da057c0af015a115a9dec13709194eee16982c0a7470f747424ea580523a92121c02b04854a9e9d192a6a773047484753b7889a4dfa9dac0e9022e03129d9c4df08b23e629d8cc412026043a9d7c42316014eb62e6857aa6b317749ac53ab85164ea608a80c8a3d347a423953a789a6045c7a353a589924e7a9d1c00923714e862c48a7aa73f113408b8474a73b0bac41f539b8862130a9ccc4cd07e107e674f81f900d149c629088c88487090c93853978c8a190426053958bd23dba7f3c5e91fcd4e4e2249082a72317748fb538f8d12047423b538d88463d229c5c2df0af54e260a291c4a70f13646755385a12a0a54318848ca6bf01dc1c191971da6053c78c91a503ba20bc1cd41f1807a21dc014935f00d20e0c9938ed303e24cfc78c4877805203b443b5383889a49629c0cae515c63c629bfc58707ca0eda3f9c425085a1fca3aac35b0da9115e22b87549f531a3c34c8fa8a6fb179c764537b845646362f3918ca6f319cc17c53778a820e6a9bac115222d4dce1ed91b0a6e303a4220536f89a60fea896c45922594db629c839aa6d7161c2d2536985d6085a9b3c6b30e354d9609e91bea6c74d3c7c15361889a47aa9afc06b120a0e929aec50f03413e862288fa0a6b71b1426e871ea6b3143c9a353578e5e18e29aac281050a071a9a9c281050a1804309851f038d4d4610081f105814d3e1269348a69b000c7fc534b81a20b029a4c589044e41a29a3c5870b454d16226811d24b14d0e2f391f6a54b0564952810e8d6b034405986b4839707cc0e54efb8a763bea9a0c45f02153e962c68fa4a67f01dc01e80291e994cf601e804907550d6612b80a706b209c299dc1c3104e09d2871c00d21c54ce64b7839d0a89231e46388c90aaa232a0aec04502b94cde1128b40a66b372c58b8e56a6670e0c1d48788a6630ddc1a2532f87760f142dd50a9a152)) (q (ReplayFast.packedGroup 6 0x154e01e929321e215f488292f7232601fc2a9820703ea3b6c9af8bc92372424c051813d1e3250cc87f8b1e97932f2499b85e1044a28bc2968b3aa91f17842f58df0a6bf15f403f855303ea081c01e92f721e24d7ca4781a28aa708848c9803d25ee43c4949807128e6094c2a4855326be3a7ca47c225169d51ce01e80a902d209aa991c10f021204a417a4553a6463a7c30086131daa154a9afc22516a54c8e2fc86050c7e154e2918552a42b39a458b8dd0972b13346bd457f8d524d7a2bed0f11fd600f4949820b00e201b4006910525ee437407680eb0e8e523c1298f150dae15fc98682f528d23f6474f86150c02184c20e865912de0e042be82750b621c7426284eb02d605c4a398107124e0fc450b8a110b864c8a2bfc0eb086615fc74f86150c022e545e5841d2429523e1058071007a02a40b49046a91b36ac98a8daca91339a472e8a7f1b1d520e259842e8d6b04c435a5473a66e51caa40c225167515fe31f86430bf218142bf4f158c063c52a3dc5fd0b2d483e116920ea8f3092c1355473a0662e6aa38c4e12609257e4ae8a33145e15644af52ab823e044c6084289851201fa907c229291d2de65bc8dd084fb135413e4bb98292138c0be428980fa2ee47f58111219a047c9078289010a466c708428985124aac9ebc1fd27a54aae06b90cd0a9a3fac29092ab1bb2142c99dc41911594aae088837705122ee49078feb29062ccc274817d027a448ca44520f84424aaca4a8381241d4aae1bb920ea4f750740e0520fa7ae30ee126827097730a24110947100fa07f47f5811f25ea3492144c0d7051201f47f59009297a044c60d8bb9233631525dccfeb07c246dc9668c6718e2460c78e8c6e851301f47f590cd1a86035c088811f1a4a0a248cd8d3885133024110828929712a0e0fd81ef05810a261f78c090a9a139c0178001006634bc60483af01d20e6406384f505121a9c99848738bf64aaa06bc07f187621cc54180bb1772433472980d718ba4b1c20c8899073e52da06bd0cd01ae0fac9638e6c977343341148e0f219a0f8406b8c5d04420ddc936948c81af43345dc80d7297d30ee43980bb187544b68df80ad273e04f493d80c49d8343347294c3ba19a35025bcc22f010921ce5418b79017621cc03f8bd1187608a404292c71666385c8128df8987701f45e8811f02220f841e991b7292a385c34e912c90e702ec5418b7910e6466c8048c5290e701f408f8873201230ea5eac043073e0e5a5e8c13706ee08fc3548345167e4af497a4b7981762de48cd8d3696f302ec5bc894b1a452de605d8a8307a61aa409b8f3d241a3522541c0bb1fd6354454190cd1ce92a0e7f58a832336398a541cfeb150631b48a184c500fe3fac8668e7517a62f5c110920f25ea04dc1bb820703ea03440be8ec104e12a0e1f08bd517a252fc03f40bb96f202ec5b08a82a34b08ec99d4b7d8336216a541cb7901762a0c03f930d0416088413a8381129652540424a8396f2532403f432da34a076c160421181d2239205dc0bb16f20cb410890cd20122a0c28c9093184d2a0e866807f0442089461381ff079e515ca59421180fe0cb45bc80bb079e088480482110a3201f4a638a828423088459f85b71d7e084435194cc865b2de405d807f065a2df28b0d0cd18052df611090cd0452089468f8d0f03fe4bd2196d4cb065a146403e8a83823e52442748577080d0cb611083cf0b6e3afc35194cd045251e205dc07f017652ec05d8b790442531c866822100fa04440898d89065a51ca05dcb792992520405d4211845251ea05dd0cd16f202ec54190cd04422df403e811f044a36d40ff851922c2491205dcb79017601f41e982210222044c08f8c1128f6117ca5240bb80fa00c41f080530176001c1089018a99b07fc0e18827298a0a52a40d0cd16f253241108873267651fca404b7d96fa01f299dc1ff0a324cec92254cb8442531aa64d4c9219a532c1148d1ea99701f41e981110226047c67d845f044251e4a52c1ff0a32438ca5254c9a19a0884a63807d044204440898cff044a0cb468754c786ee0f4c3548b3f026e49148c4851726624af414b94c584da52c615494b090e7421c439432d83fe146492281c321c645c419654c387a64cbc9d8d087091d2de65bc93b100fe08845ef54bb845202129d8cb7900fe4ec4a5d82210416252c97a8084a977088410592f504ea0e04a4ac07d259a50329d8c07f1fd6082c11092f529752de65bc93b11fd640248cd94bca7633fac60480e92336350c090908f018a352c05580ad09c6340c232814927612de603f94951fd62de4a5e94c3219a3952a61c07d1fd62df41bb94c1a19a047c70854bda19a317a5bec11102f52de6a5e923b00fa3fac5bc811f18792de61f08feb023e2de45be8031059a401c68e81930176001aa5ec07d1fd65304a5e417b806205eaa60c3e106ee3fac80491b70226319c9668c1b1882137c63880b7239e193c20e54bf844a0b32a5ed00918a952567f59495297708a469254959fd6302469c90cd1a8604dc1bb822101d2139c02c80030002078c063826d0512093419d933105d21a8410f94951ab152e611080e909ce000406380590512078c0cb81c31a292ace09e8ab2a96f39b48128e36a96b48ac1d554b38b6e16e475f827504de163c968896f0af53cbe79792d1030152c615382609e0f) (q (ReplayFast.packedGroup 6 0x3762080c03d25ee44142218bd7221621dc0758f831ee2415c1298100a32707f4885825326bd2f5e88280f501fe110c6558ca70b0e415c8878c8a979f08e4846910b03e307f40b7827481eb03fc94981f1220a3e34953876d01ea4d8c7348e7b1d0a4e946d5476d804e00f474e92351f063dc4131816300d103d60f8802724ee03d4287822726b215f404240f583e24a9c01392771f1a441407f80f5010a397472a93b91b1d03d607a803d25ee07c401380771f06094c5e78383264e1db48c993ed00d12f3e129802724ee3e3401e92f7220a03fc590820704ce098c0468f4f034618fc5eb8bbf26ce2f3c6bd40f583e24a9c0139277007a441407f929304164374034874701c63e0c126858b030a2c5c07a82231aed440611e826e95a3088480741f1a526110c0f880ff26c633ca0f8d10501fe110c7c19057049a2b4453f81f08acb14b428585649713089c9e14ad1a692339a2a9c2270b4507c69a48c9881ff110c07f81f121924a4c6568af9221607f411d8b8904a651ca0f8c1f101fe43242218f71260a04f48cd816b221632948df855283e32b4407f91052192110c0f88ca719522e546514ad181fe44148648443234a43746508ca70b16115c2a9d057191503fe07f919b1ee204f482b90c908864a4c2a98c9b237e33822a9c0ff1ee24c140b6814b1f06094c1269057007a4bdc88290c90886529413a820702034e0453f8ac881ff00f497b91052192110c94980ff03c6081c0fa820b20ae154c66b8af915ea33a46778c9b015a49e474f8f1908a2099c0c2817714f63ad408882130201154e82b80ff04161db422190c9007a4bdc88292930e8e52842c585532756440453d938707e1154e1c0943f098a13ac6bd8cdd273e325a07fcf71028a04f47c18253007a4bdc88290c908864a4c07f855319ae2be457a8ce919de326c05691bf16ae3a7c2288ce101fa50ac088933719ed154e7b8814502963e0c129824d220a432422192930aa6334453f8c908aa7154c2c58b17288e523207fcf71028a4414864844325264c345688ce9193650bc65e818508a2045417580fe95a344149868f711f06094c126803d25ee43242218ad129162dd4a52c221162d522e0a2814b03462b24a459380a94333046688c91292b162c22b4ac995922b1c16045538aa6511c9d5548da62a443c67553aba62a327299fcc9b197a4c7605693aa95a3144499f8ad1030a4c72a45cacf1f4302b408a8fa0a62f0e1c1dc83c30b764c5c2dc548980525192a43c2231961511e1108bc904ea4cfc9ed8ee8a867162c800542f844632f29edc223159d4cfe1118ad0a2031784880531d851614040d252158d7232ba880c5e319e1403e1268b1696af0f7c1ee8ce8966317ac67b4553962e326a221c07f0442403c82b8f71027a3e0c1298feb0886154c0fe8b89177e46fc5984553888601fc8078f8304ae094c7f58553255a2d5c74f4443a336110a807c4431ee2052ca1790571f06095c12983cf260a466c276816b02da059c885807f044209d41038f1522020bec5bc86af052e0cea6b8c449023611d25bcc5bb0b6e163c29146b5822635c22a9cfeb241e522c1bb8121288644b4a434443a866154c7f586b500fe110c1d28ed3027a052c0a2933f290e46fca45444380fe0884221837716f12e2601e92f7221600a4a328e9e8d6b110c1bb85530d6a08845c483a50eda09d25c4c44306ee1ad41108b79841609d235ac443026e0ddca19803d25ee44142a98feb25261ad41d293271da6465c442813d02960934129933f289e485474f9337291a2de487f8e8496f30f7c5bc46b5888604dc1bb9433220a154c7f5929307422e2435a8e4b1d0a1334212844101c6020c99b9443022652325c4c44306ee154c1d09433220a3fac9498ba7175238bc72e948901421094a2184c501c6110235ad00f08860ddca19803d25ee154c7f5814528864e2435a80a900c60a1c5c4825303f24c545f1500fa52644142a983a10e8e110c09b837728663fac5bc80eb1712403ca464b89807a4bdca2491cf24021a84275825323223e7a5bccfeb03024cdc0bb84c5291a04f41f885e321fe3a1a221d433220a154c7f59293171253040418b7908860e94769920f02964cfa5bcce7b211e3a12221c20b1fd650cc5c494c10106088401e92f716f2442c221802928ca03aca398253262a07e45f18f85870241825c4d433007a4bdc2a98feb16f2442c01481fd01d64cfc1d28b8904425194a39825303f208a45bf4b89910a50cc7f5929329723faca198b790aa6442c075933f074a110c949931d27b652347c2931517114f6e0fe910b007a4bdc8829293289213ac129944721654c767f594330aa6442c075933f074a110c01e9293070205a4a4a948d294202a25bcd433220a154c7f5807b007a4a4c5bc94a5074a4c9c769876d0496052ca27931d26512de65bc93daa94b50cc9079293041650cc7f594a529733ecc71154a580f6092c13a8fb3292b4c5465f542b8bd650aaa21c1452885524614581a4a86700f48828553252650cc1d293271da61db40a5944f26520df403f822104e9513e30a8f5f12fd4fb603193eca8674a4c10591a5261a01fc110930f297609d498a8229197d4d7e01e80a902d209ca99bc38109d60602956c22516a943c643e92d30b6d2f2611f9466963f08fca27457d85164ab22b2c5e10ac9) (ReplayFast.packedGroup 6 0x163c27f4f3188b23cc2256c4ad079543ae1e9869d2311421e20980d901713e2e015917c97c318a432c4bcf82fe05e41bb813a96d73fac0304b158a5a2f3a57fc049073121961758e248aeb04cc61a4061962a01848668b1510ca0184140857529b22bfa2bacb150aea21940308be116ee2dac84983d3167243448c18b8297c32c54030822900fe0182583d1970751219603090870add15d658a8575210e01822bacb150ade15d411d8b068aeb2c542b785750702219428c8b07962a018457fc07f044a08a459c486580c2184c3008523291a01fc1148a9b16ee4bf48c185eb1706462c4324575962a15bc0308283050215d4a4694d900fa0c345bb8a9b230605ec5c1886594f22c1a2bacb150c261804291854d00c209d42ba857705060a0403e8861114a228c437888f061a089437e82c68adf0a0c140886480c30a0c140806115fe15bc432c377047e0cea2b7d0eb10ca15bc5658ac715fe2f8261dc23f29812f860c2850105062b3c9ed82eb034a217441f85b10646222a57fd0eb0a0221942b78acb030a2bfc56f8137159e4f6ca484aff822243ac432856f15962b1c57f837722592bfe1418281159e4f6c175885d10d616c444583170d0a21fc1c08afa8adf065412091690ade04cc8d6800917c24554a3a8afe97c32f845a392fb16912f865f092fb16e250fc596486590ca2df6093819496472b7c97d8ae280c30ac415782a5056601841208b23159221964268ae307ba2192426c46510992c8e8758241159608fca1f8ace90cb52fc8d88ade909b0a0c14394c680c343ac030886515960a04426827506ee4f6a432c19507ae45a409981271d7e3e2c1ef8865168e4a4458e48658502213415882af054a0acc2c58223164640c45b6484d909a2df44324061a1d6018461d819507ae04cc0938ebf1f172e0c59a943f16b530ee0308af514f23afc56083d32965018687580610ade2a2c105918315d115be0ca90c90266049ca2340618b8243ac307860105620abc152804f041e16dc61d819522d204cc8d686af00120e041388261014645540b386d7216615e42b78061114530ee8758acb1f16178c57d8381293e4f6c2c58c3b20d13e2e3b3918b15a62b040248f8b10cd43ae140873929b22ba4875918315e943ae39c828129b22ba411d8a79158243ac9808afaa1d71ce411d8a7915820f84a468a8b00620264126838121d609b2a6cc23b03fe14640e154d7883a1222a6ac58d2309534e35493bca9a30914a6052538266494aa5fc12b27d94e762c683d3230925ce175897297c32ca4a1f8b6a95ff2bfc5814b1597c22adc9ce8aef1f1a2ef407a8f6b16294e765f08ab7255b03d41444be197c22bbc8438be115de0a0c1438289255a52fc59752ad97c22bbc14192ad16aa533c5bd81192739533e141828106ee08dc19d52ad97c22bbc0c892ad00fd2f86a328b5517c22c549538b2f29a2533ca64c283050208f4a6454d18266533ea1f8b7a97c30f84018809700a60fcc09e80e3098a05fc0bc8381026a2f82a66c127030552961418281047e5292a65c88110de0bfc44748558aaa158442a4aff960e50fc57f4be197c2135c5de54c986ee0cea8e3c23f238d531e0a4810ea9830a0c14086a9026e0d0aa1fc283050250fa7c5c283050208849ed837722aa0cec19e8ae3022204dc33c869f15be3e2c57d54bf828a041a030c8a10b8622a202dc06100b60092436c86d10fe0c2c44a54658c2618041428281047200aca32851f039141ee03a907aa8cb08e40159464a97b08e4a44507b804e41eaa5cc227159552ce7b58adea94b1a7c19e54a18b1a42daa46c23b291148860569220a8cb07fca32548b88720fcaa44c1fd291151de1d78210a8e70f4c7fa4f598bd63d62461c6891185511e141828115262a5c54d943f85160bac435542f84b616342e8507b850a0a1c1c1907aa7fb04bc9f652a588ca4a92492c9250616247a9f6c45f111938161e98e050d4616da582c51716094ee69fe8c36a42b485465353ab8a1e154a8a6c42f0c1a453284ed09d0921151627c8544a3ff145c8ff53879db649fc29381c4a10307fc28c94b2810f08f403b8fcd010e42029c2c50b0af94e06111885aa6c7093410c535f847a4952949c223162d41860ff9060a4f30b5c9c251d9904e09b28c9c22901054186830826f04a63ba2893c3d30afd444e34e85b6a217088c88540bf830a001c05f81a4a2170bac22b50dd8d02505284cc3d500ee444c22f812f21313e0e11e812d205d3db611e91269c43048c8ec4bd7a5ce33aa5e7c58707ca171a5aece0728ed2d2e32485628edb179c1fb40db86ee08fc06d472ba57a0d120cfc55d033d115e0c290c4888704547d14101847e388207fc227227103d607a8bcf252604042218af515f203d4885803d25ee464c74f40f581ea04042219293195a03fc3b68dd281ff4a4c07a8101088632b407f8ded08ae16240138b5b16ba00f49be8de9041601a40758f8325ee094c0fc4457804e08841158089011a36f41ea812d1eda376c9b28d68820300f40808457211a442c0b180a288af03fc07a910502023e34953876d17ae115c3958dcb135e3732395c5dd2722377c6ea85070e55115e07f80f5220a04047c692a70eda2f5c2c38027007a4bdc10590dd00d23e0c1298b4b2722370422b8d5e96972d245a58e9e97af37446f08d67274a))))) (q (q (q (ReplayFast.packedGroup 6 0x45b2654ce1914b602149768e1b0ece0fd46fb83e125123482615c5cf10563f2252dcc2b1a42296c65b8fb51b6e32a470c8195024e35cc86480ad187200c48294ca994b632dc8cd8e0d1f6a36dc2878589044e03fc9a485a703c6093482189f49857296c65b8fb51b6e466c70692a701ea35cc61c80ad030a427c6fb93651da52f3e308924694b7466c8668e0c85bb05e416e817c94170e8c9ef49f58d021a2445849f3822248d24f8d0331c71267e50a88e50876282a4c6c98d133e27d437b8a5a933f1b7437589f2931b29544f886e114ad01ae03583fd079a2d4a335c66b05f51c0e092921681e3095412c91ea80d703c41e78289179e03c403583cf079a441482b8f710e0639046c28e39098e35c2381d105027a2634381899e931b44144c64bcf9fd603c2381d08f0222131c22483e3084a11047f684a681e301ac1e683d1077603c407a8702962b10c430885468e07093497e8cc30e0631fa078c407074601ac1e783cd07a203c251dc3bb0e0747e48f3921c81e3093407a80f1198e332463d85070e06332c2ec858707da4374a0885c9199a19e435b83810e391c0e5698ad5049a095412c8e9f26921624650802903fa4f4ca428cb104423aea078c0f5049a1d245628c83190a2b0451d8c8704aa096474f934918ee00a43818c75089a03c251dc5d916291c0e07a81a7147641340bf8c8906d21a0432484d50bca1c0a51dc0f515822b140a1814921864c1c64040f181ea2b04562824d01e24dfc643825504b23a7c5e79349027a31dc01481fd27a6521463c8221023a51424ffc4190a4223a450749eb8c5a3c8429249e9801a0054036499fa37e36824c6cd9921fe39ba007c017001e01b246dc6150861069e1ab836302fd01ae1cf8407034e4a0c0ee8643073e010c1cb83cf079a13b427188db00d605cc4ff406ba5060e7c021839709da138c61583d1079a0f3c32181dd034e236c035802900e2082c2909121132a26344cf89e90832284a4f4c4190ab6283a4cfc419142926564ca8a3b14661bac4f44995932a1b9c37e8a36932b27ac37189e6931b000c67882331d15236e11080ed02e205d48528e8f06ca0d742ff860d0cb21aac1a08295061a22c40d4c8db03523bac6b2917c83531b8c37586dd140d069e1cf8043072e0f3c1e683b9077e32a475280291f2e01ac0368f4f01d63d041ab836506ba101c276817109c644844178e8f034e00942ff860d03521aac1a2830d132a22c44c6899e995332a41cf8d131b8d27fe0b689fe9b8f098c0384d658dfa1b9c3798a749a2732a494181dd0c860e7c0218397079e0f341e880ed1a26101c27684e302ea4294747835d0bfe183414b86ab2801344e0b8840699530f3420c839f132130ae2e686bc96a30acc30a842e93ff3f4c038498d8dc61bac4c6499f9316267c37089a0936b26d44ff8313138526d618d8321136923a647485070a1632aa2bfc13d2245000e5a88dcf1856344c001919b1bad000e2bf8ca9254e35940018ddf1b73131c9cf4c2b9856379c6e34c2b96a2373c8ea8db9073e30ac2028b511b9e15fc65484c509d2375c9cf84e71aca00c49538d129b732d446e78f9b16a7106444c457fa3be2d4c6898de91856000c6ef90231aca2d446e784e923aa252c6dc857f23c537a65a88dcf1666371c5a98d131bcf000c8128dde96a701f40908dd7110a2d4a5a8c003241a377a5a7c69d21f92d3609193c09413096c821440b89f61b42166c46500f248aa04bc5f30b69000e0018dd7059a025c61540038006433465442c786160b1a166ca09169a2d4420582cd1a25102e8ee840b1bd24e3458040978006247c6544087a8ba462a001c00323aa3e02001c0031a26021c0049154810f025c0018d1323aa02340438dd71b7221946b24003881637a450491d5049e162c04c8003006230ac013808d0442086204bcdb9169e475426f813525323e34a238d13185600346f58d65015a025c09e8fbf02f1025e0188a09012d2d3e8ea8111022a022c6b2800d1bd5102e8ea840b02222d3c6eb8de71952022c81e800d1b7204546b28deb829247126f3cb4f1bae102c08884df023e36e41bb817d02922d4e0898d64969f102c8f2811123aa023c11e81231b71102e03e8ca90816373c423c4e31f85102e03e8ca900ea47545a98b4f0816379c2c691ad0482004475f808f2312535433383cb0c5a449409986ae881701f465488470bd237ac205943f1bad3e0609991cc88171b148ea845909ba102c38e871909120dfc314865a8817137422c907700ea47545a98b4f1f52102c8cf484780fa32a403a91d50f32211ca608dd7207a46140978db91aca4de47c054c18b1204cc6dc85a58d1208ac2d254b382b212fa81bc4e5206d44962308463078a1b148c485b90b9e1a5c8925447826a022aa1fca09236144f61248a658d3e4622504d1d51412344c1f08dcf0806282468983e71b8e0f846e7839f201230aa504ca651bbe0fa46f49289141129968ed8a0885bb0b740774a099b8e0f6c6e783e31bbe475449dc4e3080913ee1e9913c807b00f405441d983b213ec2a3491f81ea035a486c947128a1b9449d430d921a0c3448f89170602246248fc313060e247a4fec9fd141227e43758a6494131ba43808a0893fb1bf437d86e313f94f6e65a811719194c067a188aaa5fb336c63f9025198545f636d889489ff) (ReplayFast.packedGroup 6 0x3b161e785ba986701dc7624a9da1fe02146198a9d160e46b40049029187e162c1db916922aa4ee287fca9d160e43968d683d70482023c0049305219f059c0514a9d953a0f447da8c210a1e4d2407f824d03c6029c139816d08092a762c48a9d1536021461983b7219e30840c282270a1e4d749a493590b46078c1268c3f0bd209cc68988b0a19f423432683d5186e11340938c1098670f7c1ed8c3f251230ca861c117225942d63648363097d10ce76980a3008a10ca858d0b11c0e1a5c28b85b6a16316e42dd85170a2651f2852c55d214913de27b818e937f26fc17f89faa0831844305846a94cf465c129933d1da6096c4b5c4b3095e0e6c2a2922a92d3410484444fd8046063c308860b09fa50f24b2d19d04e51dc62ab89688aa31dc44b289670aa225aa4b2c55f0ab2299a3a0c7410c711dc62b085550ab6259235dc5c30d7617bc3a78770a15b3bcc1ae9498a14b066c001509f89c23f0a845c5d30b9e07742a35061889a2dea82bc8f911ba158447d5021a49e40761e290b6a037089c7fd4fef815a04540624fed87a24a6a7e9c03720cd263e207840d021925f608e873a92eb25f44ba8325063e26da4bac97d131e0c8c4ba497d86320c7418a897c8e971d2c3a64741a3ea17ba331c6f7060a0dac3a086629f530b549694e8ba8523a2a7cdc28105aa0b027b8c36521613d062b490ac934f0c8418789a69e4312547a149b186020c6c18989b09df72c1c9078227193d3bae2878002969f0f4c5a741f383e63bea75dc237246d38c60ee9338947b4c9c994436d86920db231ec63d1479359626f8d64831714540c54e238266532270fc73928c9386e1eb913c9c330de4a524e1782a64eca708c23b248937ee16792d681b303648724ba780c22e9a6efc3e924d1371e03c908a9b774fbc7184d77878a4462692c66d079512d625a92c5014d32ee09391d280a3433c0284c3da04a02ea5bfc0ad27692c1e5838085233635dc61e8b7f1c2237ec65d8b07010a3ed46dd80e91b8e34940188ddf00ae079470f4dfb8512371e024902923b6388c6dbc9af017535de583808501ea35dc1e88e1a9aef2c1c04292c116ff2c1c0428dfb16fe30f407a8d25051200dc6e38cba96ff013c583808516fe0a2465d83d11bbe50d25bfcdfb25ce02ec583808516fe0f4465d8db71c3e426c8998e2296ff37ec97380bb160e24ec0424b7b89a611d25b8cf9d09812c1e70c8c3d160e32ec1448b7f16f62dc471190db04b6387c8cb91351bf52dc670c8c3d160e32ec1448b7f16f60f7c5b880bb23b605746fd909b24a201fc70f88b1044241849074b7187be46da583ceeb160e2dc46924d6588b2467a690c0e3266d2c1e583858b07be3aec6bb8a7b076e02ec22692991c212c1e1f78e1916fe2dec7118eeb1c2e36ec6b28d2521b62c1c69092869acb3bac5b8ce19187a00c41f084c51fde359409a838116e23842583d0db04b62c1a775c3f322860f7468d8d2523b602ea75dd2a71a4a0f848108e19187a4a9c692803107c2049c7f74ea58292049c232901d234d386607a8e191c370a2465d4e1981ea34947c68f6b1c21385e0158f691c22423426b81111162049c1c0912d1aed383601b86c51bef42d42e74de987c246da6f3c3e3236d377e1e894571bf600cc6e3c8471ff202ea6dbc2891b6e0e746fd8b7f16f6436c71192e7160202ec21184e302a210141dd84bc9b6f2dfc5bd8407080613141e68e1109c6436c05d8e2308920fa4973929d1bf53486285850f1c3d32de1ce840696e703d467d4a5b84b20dc413542479d4e0934a2440bb81762dcc52d80852316296c0428db71a42386c1238cb70bce17ac70c88b11b8e38346ebd0df21d5371e52d8085017603d46e34db7848e32dc48f80ba9a43296c0428247196e02ec07a8d211ae7178406b4d2194b6497c04242478176091c5b9c0f51a41091e52d808516e6091c9768e18848f2dcc6b98221048e3fec6db4d738176009c6b98e1907ae02326b9cb730b0e296c04283df0176009c7c680891ae638326e7c0431d49371e7b58d209ae7049c8188d7296e7386c52d808516e6386405d80f51a420f847548e17234237dc75383f5041609342f48ca9997e09ca5b9d0c901752c162898b0496e3135c458418b831607de29f84fe817b1a749978b4e817702ec05e8d2116e2386452d808507c23fac65b83d503ed2dc652d808507c20f4c0fbd1b11c1902f605e8e1b03ee0f5c65b807f044229e20fbce19017a386c52d808516e62dc481480491bee0f6c0fb8c391d52385a61cd029008a096c1ac945a83ef162452d808516e62dc4110937d21b6385a05ec0bd1c32296c9768084817b0f4c1eb8e0d219a32da05dc0bb187232a405e822114b602140fb94751a4107de52d80850442385c0fb8d71a052012489b41f7a306386a05dcc39195202f41108a5b010a15340fb8e1b1d7e35c469080bb1ed632dc41d8e0c9ae350bc12d856b04dd07de0fb8a5b010a0f7c8d88e0d16d245a46db8225196d07de52d808507be406c69040bd817a01fc65b40bd995246b46b88d21187219346db8009017a386c52d80850482023c5b98b71230607dc70b4d71a01230e205ec2411d7e40a42808d210062061402981a5017a001a654ca5b010a386465485e911623fac65b864d1b6e0e0411393f69acb0f840188099256a3472689d029014a)) (q (ReplayFast.packedGroup 6 0x2c628ebc0f5291a387c7938ba728363a3c5b58ac115c62c668128ad293e72c648eb8b5117aa27ca8ebd29b15c527ce8cd80f523ae409456089f31619475e5c78ad313e727cc8474b1996a22f5407a86130c020ac48eb83a30a8e3c9c29192cf16322e5c8128bcca59f03d4300919b05124c142c683cf0b6a16e427692cea3af101c27492d3080601ac8eb52d3979a2f0c090908ea56b2b6483d8b8a9e4f52340fe8f26a3af100c1de84070c26183c15785d10ba61b4c387827316a2082c8eb8f2aa53752f48648e9d16922f2c110823d0a1e0614a4880baa517051480f4b2d888e11342248b2d05060a1ca224a2b945611245d0528785660124814944ea4d3018459c93831639491e1d193f8a3f718048fd523782664952919c22d246508d691b8233046a2ce291bcacb04622b3a919c22b159d483e26f81511eed3bae2838eeaa40b402c5a051f5a1262d028f5c28915dd2d565d38fb516a9479e9ac8060a3c72b3c9f98afaa0b301842c391e320b2000a8f1c0610a0e43ea8c7cb6b297a2bd284acfeb15e93f2e5da92e7171d1f5630082a50cb11f4e3e987d51e993f1e19c81809f37107c49a4f2780524d4a747cfeb15b129a69be8ae8946313441fd4a2b85060a1c223844d24662c9243dc87b05fe222a07cc0f9236925b601883e1200e522c1c648cd919a23424b4c3a30a4125261ad86d2928b374c1128cd6928719bc761406386ee018a49ec1fd127907460e88d9892830f24945493f878e0f04012493d80523ee403642bd857a4cb2486c1170226338a485c4d5098e33aa481cde51bc637549318dcc8ee312741a9863a8eb31d643b848ff82460212467cd970c923672402c3bb097d160e7e580ba83b722c405d84d10109071611493ca835b0d5c0ed93ba809b01349bb40f3923e33c2031c2d701de160c16b82950bfe02e431a80f302de4a5c0e2909500c601741b88969035a1ed43d980248f630f5432645838b06478c0b787b1077605a408547b19f164a5a3d2c0f5123e320a2c1c2d7052a18d431585fb0bfe17e44139297038a478c140817506e205a40b783811506469c36987a51d1e088447f89071f8d07168f182d7050204440e28583252e0a540b485f90c6a0dc454187a48b0704442c181750f611fae64b8cb9023a33723d8c11124f21ad23d2c10721c64a5a0e2c11102ea160c93c91e3038a09940ba837102d20e043d286b592da1ec409086b48f6325b49ed47a582224d0408591a707760f147e49297080a029c2c185d30476035c3d28123010a22c49318cbc8f4b333c6708cdb19c6337c2f48bc08b07423494b40f38f0e03ca2c0c119024a365a238ccb90242383a0ddc3bd293903ce94b81750fd617e414082d706e22a0c07989e901dd03ce140909523c607143f585f90c6218ac31a88cf0b0205a41b893bb23ca2a0c1c0840702de423408385830376099412a85b701ae03ca0ddc189211a09bc0dd823b004a240c3d884711001160e14091e30fd617e431a862b02de42540e288cf0b0205a4083837127762a0c1c0840703b620147dc823b0f4a160a467c16f02ea49e23d2d08d0f4a479406b8903192e32e408e89268b0716042ea908d01e6160c9dd91e501ad160e5ee8bbb17b2498c5d240f3992e33b4677941f01e516060ff85830b0206f4467826e8e3318fc3208718921314642c14907921a241c37a86dd127d241e4a486fb127907162a6872d0389215642a890b120e1554484490b8ac2250242ac90b128a155c4a148058c86077c1b893ba8f4b19041ad93ba838b215494b87a504de07140de92051009215640287a5119e21542b088cd8ab2233242ac85510ad233e1ab864303ba4eea463c557119d20160e287eb0c6a232a3d2d297036e071416b828106e23a6446341c5a52e0b5c0e281ef06e23e6c2fc82948eb31d64518855b145d1d467f58b06838b071428091e306e205a40b7875107720eec08587a5100925b608f81151e4d1e9694b82d7035a06ec2a886432776077c3d28024900b1404402929692d30b5c140829501de17e474f893983123872402c37105ae0a542fc93bb0312387407747a5852a17fc05c4751a52e14042a883710c864eec0ee826f047606ec0ef81690312256c84a816f211a0e040ba81c50a9a0b5c2028939052a209c93c85ff0bf617f43688543208a0e4405c8ff30f4a1d4447f88051d0e24d47394805921a177c2f58e5e8f4b141c5834751823e048c2838cde838b140494b854d212a0b5c009800b003a01d41df83c7231e1e940e2826512b615443218295104e17ec248817506e20e042028805277624e436887511162047c67149398a8247741d447a58f72157c3d247719456289c2aa8a288aa315444b68a6b0ee229a2238c471100d24de118868912d1240e1448cdc9203177473b48ff91fe240449b84a3127d240624e849b127123fe48088ff0932240a8f2c04704a602a28f1c2d706aa0a548efc5fb05e947760f090150a822c828eac391086124d634481231269166e8d4839a87f3112426492e908e6166c1fc51cd8bbe1924539519f8a1607940d0517d81ae32e2052c58d014a096ca1791ed014e174c74d85b49bef00dc1f38df6a2db195476686250b691afe1f09123243a126c1f946398d7e0dba30ec61d0ab618e289ec66d0d9d44de26a8474a2330f4c22c869d276143fe21284cf087d) (q (ReplayFast.packedGroup 6 0x18042cc85250c2a0acc077841d01d223da3e8c41f046a0f44a2b86130c0216647da852500be185415987d1153e2a5c2878431083a28fc2128847155d1f4620f823507a2515c159805f0fa6184c30085991f6a1494152861501de10741e882af0566211c71187d127fa04d4274816102f11f4615986150862166430786010d661f445208fcb1f121804152865913ea10ec52c47d3883e08d41e89457080a13144238e2323364c4c7e58b2d13ea11ca3e8c5990c1e180435988f711f2167447e42358fa61664309860105620abc15282b31fd61f4428f8ae90a0e08d43ea8377299e044409b812915be44b456447d5959e48cc1418281130626744bd85e505fe2bec1c08988846b2ba430085990c26147c02f8a8b05620a941078acb25ea079411a89508fa33fac20f87d305021f5430487d08fab166430986010a4a07fc9e987d48fa7184c30085990fa6149411b85010442107c7f58acf0b12169c344868315be097457d47d38fa608844718eeb109a3fac565945915d1238e3e9841f1fd608dc1108acf15d2162476485070bca169c57d868904ba2b7a3e9c7d3046e1f52426c05f1fd62a2a3eac59900be183c30082a50c2a0acc14182811fd62a2c56780ef083a03a447088e306160bac47e8ac7297e1aca3e9c41f1fd61f46565850f0fa60e748cd93df0fa11f4e02f8feb1516107c30082b1055e0a9430a82b315a610c49738ae3109a2d9449d84e315922b7c20b83bb089a4dfc523909509aa41dc57d47d195be166430786010d562bec3408a2c8c1307fc0e1441f883e18240428e231d1d182620f85990c12519459a8b408c133a3c20fc05f05620abc15282b31fd64bb43048af5151616243e88acb0fa648cc567937d15d207fc20f94bf15921f5433c868315f60e0450490371582408c57147d59fd6017c54585890fa22b2c3e9923326fa2ba40ff85a70a024d54004902920122b0220fcfeb0fa22b2c2c487d3159e166430786010c2a2b7c3598689083e22ca3e9c2b1055e0a941598283050208dca678377022204dc094833d15be2b2433c87d28fa33fac2c4850f044e1e4c2d185a7159e17a433c837715f640dc9008b228c13388c70f82830b12182459c87d1163a0bac08a87d5168e04d441f47d5822a1a243e9cfcf20611f4659c85990c1e180430a93fd024e1acc7cd8b468c13387c71186090b12143c0c287d12282168c9a4935d16ee17a412681e319511f4670f8e230c121e4e0c28b188c13089c1158b38850b08c49ac405f85620abc07a82850b821824130805f0f265234a448f27174e088411b87d116d651248f147d18c121e4ca468ba700be3a3a3c9c05f0fa2082c3e985991fd61e4a3e9c05f0c1201848fa8ad88fa3017c14280f50c121f440308b09240a2b623e8c0f50b320a2402f860914d22b6202fc609050a170407a86130c020ac4a5e90c920f614945d3854b00be08843e987d10bba41623e9c2af0b820ac407a82610c020a94105857b289219623e8cb0920362d0202fc2850b820ac4309907b0a9618248648ba70c0252f42928027055e03d4130808d04de3d3c105805f1dd628a451385c513491e4e1428609174e2b642ee86130c020a042928acb0a1e479c4e0819712cd182614285c10f263d7c30986010c12148c07a87d123f61d643ea47d19282078c15782850b820ac407a82610f263d7c941860900be01943e889c31606093c3e9852d13e652045694b0381ae2ba24f9c52d162e2cea4e1cac116062c4c4bec225166d1f4630a82850b821e4c4a0806500be0abc15880f504c2184c30086090a4601d48648f4d083a1f4412789111011250614285c10f263d7c30986010c12148c07a82a50cb615443eacb130006035c1278ae9269243245e947938c120e8c75187928c130a142e080f505620abc3048dbf03fa3c9c1d18fd904c2101c13987170fa91e4e30083a304164f3420384ed0fa90a164be8061050a2e9c8648ad9291a47d2256c54d01ad0a164be80f5050a3a8c20183d123d50a164e18b650c2a180420b897d0c260ac41cf83a30a8e3c9c2918285108e12b2142c601054a0e8c32d861305620e7c2a38b6501ea183c14282870512035c1e794710aa2019402f89410b723c2c2da44ad95ea2ba45658aef0a164c142c683cf10121e4c25685ce92fb270c30986010c2a25f45b28417248e3c9c2918eeb115925f64e1897d01ea1854159884d1fd627cc7478ac10b120f8453491a108620a9415782b305622134564903115be116426f90771fce2bea534c5891e4e52e453449f39fd603d4a5e80271c463da44f98b09256a2d047e98b2493e7180430a841f0c26166429282b1055e0a9415989f3168e2db459ac185044e2c66287949093e727cc59c9269023a2c724f9c50f115925f64e18bad231e21347f58b5b166a2bd40138e231ed22e0c4be8bc2938727cc4e18bad179a01847f58af5004e41ec7b48b9707f22f0a4e1d1d713862c647f5806123e9270e3078e230c0243240138f690d66184c8eb8525174e0a045a4808516822e6c145850f0d12270a5a4d0c9174e183c7118601004e3da4359861323ae149483d86010c2a107c159843514822d8c5da8b49017624de2698123126d2d8e2128b8f16c64b3e266929b889229160918474948328fc522859d14812c668eb80f515962b645608ae300c216241138a692342) (ReplayFast.packedGroup 6 0x7440898feb17a2363a395c11303a2047c07a92ad17a22dcc1f080d7155e1caa563c37b206d233e8ff8eb08e5748347b780bb12a222c20e8c12102261cac6cb807b0d6a05ec60b80671b1203d410581d08e570444089812100f61ad40338d89119e179c2f58d991b3a0ddca4f823f0d3e1cac5e448cf824205ec0898c1700ce36248fb8d95220a462c67f41d199fe0a245e492cd1b39019e0bd8113024201ec088919b0d6a305c07a837703a206042038067051208fc13a41d18242466c089807b02f6305c27684e31b2a233c0e88419158d074635a837704164c3482393d303a209349a48d60958f36746cb9121245d233e6ce83a3073e233c87f8d7e956f05f40688f3f01dd10061e684e907461002558c51f0aa105ee804817a8d2b1914321839482f708b40bd8113023e067455894090d2a363459390db1b222b1c55b8d7d16ea28f2563c085047e3fac6c74ab7a5ce2c049c68d8a8d2b044c0bd8ab12812047c042819d045a044455b8d7d009228f48cb92f7205209346c8858b0d2a43cc6af469586ee08dc1478694956f05ec0898ab1156e426c6c84ab7956205ec089940922664b9c6c5469586764cc434a82fa9563466c116c07b0d6a044c0908feb1b3208fc97a81e31f5905ee089812100f6044411686b515622adc0bd84e7241a035c01791551b292ade11f918b19fe29e492f8d9a82f708fc1bb85e11b3629e40bd8cfe956308b4090807b1fd60742557cea90bc217ac5838d791bae22c254dc23f26222cfc2c892bd25b108b6089811f045a2a6c6bc920d1fd6368c5ed8daa953701fc08f811302222a6c98a920d1fd622c405d8951160d2a6e1108a9b0512139c9068feb005e45546d04a9f81260a2254dc0e924360f4c3548377130a4b6430685fb0cea3aba116c07f01d2044c08f8221200e08b42c68a79255e33ea116d20d045a36848998d02952f16ac2d783ca878f116c1e38b049527116426e8f310911154e2c4855294d30ee4008808c94cf048c3448479076a168252cc4490d0235ba520c0ad089a470a356c6670d5928fe2dd867908ed12de25b9248945b08ec1364a2ba712051400a80a8943b112423949f385f60cfa4cec58d079e45b24a0d2f108e5183e307808513e636d4269899d128228746104a278892509250ec4d320124e7c68492a71ab92676093899c9283183c04280f51a120f848648b0713e636d42698183077616249cf8d5d076e11241f880bb0bd217740a488b11ea636f2307c9f31b6a25041e8860f184253344ce4941898e2502307c9f31b6a183c58392c7032a02ec09384c7133b4e7c6ae494189aa2672307c9f31b6a03a41e88b7f1aba32ec09392a7001a0044684803100ae16240f1860f1b7a3fa47c484051b8e27d44a0460f87da0edc96f9031088e02ec6ae8cbb024e052430749f393e634247c6940693e7466c0429169254e4a645838d5d274202ea4e1c465021124f60fe893d001e49ec03849c1a03a260a4d2c9f514a1267ea2b88f2933b22c484f80ba93132a0c139470d8e1a1b424c1d24f098a4c224bdc427073525ce23083ca92cf1044935495189ba44624a0c447247d24be1e78ebe8837103420d44a787b6109426684a68b4b16242d248fd8b1a4c4247dc50f01ff079407f405181d2032c0cb8050814b0f3c982840304b6465c05248f989ae48c2479c23b2101120e768804504de0d64541447d890611f2382c705230d238e16f865691c30d6c7e4436386c64d2a46fc629170d18ae31590e0852f18ac16c829681bf037c50e48dd819e018a426ced71daa189438e47d1a27a3c942dd47a18446115a32cc0270c27082c94a460f801a04222b7c4c708e50a961f083df190d08d61c09036833b017c11a819d055e0a9455b8a8b048206547da8e23024e2a5c54d87d115250a9611a805f0c020a9430a82b3050215bc71180ef083a183c5aa8b0701d20a2c470460f833a15bc7e1819d22d20654120884716a2180430a841d07a20a94159805f01de388c7da860f09da05cc32c86af04ea267c5bc85770b6d15be0ce82af046a017c30082a50c2a0acc57783cf258e2d4457180ef083a03a4479842515a6515c982865b15d213b447d864915f50abe0ce88df079e466442688df033a4b1c1e786010c2a107415982a500be03bc03d86130c1e0abc14380d70a9a196c20284c509da1b4c2b7808304422374a1a858d1d463afc8c485cf0706148c33c86af07264f4c23d8e97155203a43d048dd8a9a0ac415782611ebe09c40b9893112661554497456f8c26183c30081110ade1abc35a888d078a4cbc2da823b0a45213646f819d258e0f3c02f8077260a100c8cd84c5109a515c46e8b2d024211d246fc19d046a017c1418ab701d20a245b3919b165e2ef49528121211e2f2a46ecfcb1551213602f83ab14ce4a1a3e9c47f082d067611a806100be2a8c0ce90091611067611a806100be2a8c5d38601054a185415982810fa62b6412080ef0e722d0420e80e904220ebc46f88e1033a065c47b857711b91f4e11a8061174e252c0428e1917621f4c61d8b9b145644da3e9c1110add1f46141828104460a2c4b9441f8ab6229211ac41f046a017c3e982a505620acc15787d115623ed41078eeb0c2618042cc85250c2a196c077841d12b615448ea90570fab28fc21d8a4e8fa7017c20f82351f6a0a943e88eeb0c26)))) (q (q (ReplayFast.packedGroup 6 0x50409b848e828313ac67884e9262a334a01ac519006a325c07d8aed0a3a0b341168c408163106420a4035806a0ba407d85191c4a2f6c66e4035892a03ec17e851915d62b9c0c882f9192e02b45ed8cdd1c4a46fc226811705da11e406280c901620b14311828d0e661c9c39b8141006a061c00342f98a322bb4574851d0a2a03ec166926b08c23e3c116810d27c204c409e815919ba320c17c8cef1c060f3c4c242f99906093ca2f42cd848a164434982cd05f233742548ce508c619dc3618cf10982325c334c1290bdf05248d344c189aa4e7a254c591135e33bc254867707764622254c4490d6e19bc3608cf109964e7c23a8c9702224c940858c83027a0fac25442f98b22091495742cd85d219d41788c971c4a337409b871481f714645768ae90a3a32e407d8cdd0246219464b80790cd218342c8846912863e741668ce5135e213467785b31f561c4a166c149059a1314272847b0d0a33c2166c5ef098220146418423059a0be24a1c519197203ec66e8865192e19a4234859100f2048c5768ae90a2a14744a18ce502924f840108a970cee1b0c67888e119a60f3c1e549438a3232e407d8cdd10ca325c33484690b22048c4d794a9109a33bc67885b10d8219da334c519197203ec66e8865192e2bb4574926b08ce14645768cb901f633744328c97045a048c57485150a3a19a44a18cd312ce4f840a4917719c9259e28c8cb901f63374091851d0a2a219464b8aed045a19a44a18cd311c233c417a8f9d06ba0d544b3912b19dd259e28c80fb19ba26bc67284e5233a28b24a1caed15d2250c99193e106ba0d848958cef135e4b1c6724943879e23960b3840491c3135ca49484d8246112423a8479099219e47628cd281f714645768ae90a2a14747ee80fb025619a438ac3d30c1a1a447574669845a382217cd21d198d03ee07d86910c1a146465c8c9705d6045457685150a3a2ba47ee83d31f5e114467284df29ad03ee28c8cb9192e0bac08a85150a3a0be48cd8ae915da02b47ee8faf01f6114409e8ce509be334c3348ef9097919a627d89d509b233c22d5d20d19c9150e1e792b6850f0f3c7c4422d850e02dc9354213842616c40dc8274842708b438a85af080a084a24dc4491add0b0e1ee942a845b18b42d885af093606e4008800b0cce4bd43574213842600a428c83ae842706e411682c304261c443a14213845a084c0dc85190b5616bc0ce884d0a8619a438945438a2a14644708542909b45b44af471395a63c6c2e7422d8586131424d802b0a3219e4389822d11ca4bcc736422d8b321c4c030849b005200ac006851904591c4e161802b0022002c28c85ab0b5e19e4389884d12ce2ba4576894292cf1314090847a909b1c4c161849b0a32138c72947138586126c014802b0a3219e44268713176e39b447092e71c6d238600580090b5616bc470922a8e2713148668cdd143a3392161c49b00561464161871312ce101c6694967880e3b02389c2c3093600a4015800d0a3216640308967045b1c4c4268997045a0a7c677422d845a21324cbccdd045b01f408889150459259e33c88e519ba39b41ee807d023e383c1f9869f09a239e2472d0cd19ca21462648940909b31748668bf48cd3002c2d585af245647c43344713842616ac4b385ce8cd3002c2d585af162e48ac334926a8c731c4c47142c3893606fc28c85ab0b5e16c420c885122da4b4434f82c307fe02144c889b906262792161c5af0b56084c24d841910a24b4431685190cb60b0c8b686d9109a1a7c31c849b005610640df85b1132226e44f288e50626030403e8cb48c73284c5068a1713ca1784264834d0c71214624d81b910a1259e3218011001616ac2d789438796199c230926a91c3259c1cb485188322564509856114291d0e4288a3f1145126e0dc88e10936250c4af86430a2a18b401585af14fa0ffc4cb8fdd001616ac3a149439286190c53e88e10056004400585150b5616bc31683cb07fe265c7ee494394fa2384348869d042600ac008800b0a3216ac2d783cb07fe173c22d8997128649aa53ec011001616ac23e4a3f8ac222924cbc599055d250e5d28bdd262a2f62470c62d0b5e16ac28c800b005206740048515296a259c7ee864314f9126e34e85190b5616bc8b64213833a199432081bf0056004400585150b5616bc2d8862d24d6250c1e5844712ce119c20682131f9223841b281b90b6209b2109c6790d3e1a74384813b05ee0c3405d86b500fa32d46468fcf147e389481891bf0426126c4cb42af80c20abc56c4b19856a151c4154b17801600241cb84111fe9250e32089430795259e322866912cd2c4e2a3854909f21b342e941df8086077c2a3474b824e33620e8c2e103a11cfe9ab81ec8bdf1194a59436b8dee0daa067c0dd2905016e17080cf00b603ba1b7c2cb06de1cfc30e41b18b8a06c43a585ee960711642474afb9d420e6a57ac06719252b8e82d80a895a7173c0ee85d2959f279c51a830513a52abe11e8e9c930b3dac66944578b1a173a1fbc5eb07ed0f1e2c683d323de3e3c7ee8c3286c70f1c61941d183a60d8a0bdc24516b9044e112845680cf0444089817b03a2019c95589850d522aba4c2c985155d2b2e52e8a5f0de627da54dc4eb0e4126161bb823f26622a6c4c24aaf9fd6306a467c8cf169d1cae314929e80cf047c033872b010a) (ReplayFast.packedGroup 6 0x1b641dc83ef278e100c3a085f109c217042ce87950ad20a5438790af0f0a0dac3c1406d83921b641dc81c70a9a1e64036867707de4f1c20187170e1615b43c2879f069a1e5a036c54d0ef2004400c804f00da15cc2b687950f2e18842ce81ed0332066c3bd877f0592064495d42c9866a0cac3c2878305920d2433141ed89e207a20e3c01100320e0c0f6872d0efe1de41dc8023002200641c1879908060eac0348ed50c4e1e540e390a48c730e1c1c181cd039e1df474a879683d70b3c0f5872f1bf50dae1648349060a0daa1a6c65f069a1aea2e1cf9d0e3512461c385c285670acc2484623870a25ca2dfc23f2565159e07a8a9c8acb0c6c4d344dd8dbe1dc2260c6250c7112de20884b6839319e40e4427f87ce3832057c27f015d12a61dd912489230aaca0b4325877a35da188d4691fb102f61e980bc861f137479842df87a6529a134c63f26cd08cea4690b8814352fc05041c98922188c0e481730aca05d425587890f690726079801100320e0c0e48a69046609a40b793c700d20e9c26041c981e612a418883710c460b7c0e485bf0e19072631183c307720e0c0e482650ba2159c2da8623039209a41bb8737049507260e4830e862320b437a88208393188c25581c8861f0f0c1dc85bb06ee188c16f84a90782008495d83111f3a0c3c0b2810f17c20f041dc8324861f0ddc25483c3077216ec31192bb06223e741e0848f061d0c96244813a86231f3c3ee83211df50c3e1e08021021a0c3c77d86b50f4d0c3e18787a706221f2a187c325061e1eb2248c4910f09188e3cd80f30dde1e62254c4a90f3a188c07944a981e6159440a86dd101912461b480f30952124440a8565870a1cfa248c0f30aca124438a874b01e61bdc406474b870a18a43b0874b082d1d861c284810ec10cbe1978f9c8923044407983690f261244254479381e61bdc20c880c8f131f6406087a289230f041dc83850e7e12422b2c56510521c0440e45658dee1be440c41c9804600442b281c88e2b1c5407947618c52105a3a5c0f307820ee41c287bf09221bcc3dd873f8c52107239bc02300220b7ca37429d86ae51aa0f6cb21266507a60f6829d03d11cce31787d28e2b1bcc3cd46a78c8219947c746238db61e6a2e1c6270a4515965a281c0895312a441488250de61fa2260c7f510021bd43fe44a989521fc437787ec89531bf437b8830887b461c7f4857110550c8e87b8ed085db3e747bb42c59e5a16d214ac7970b861e7a13bc637053108ce1dc80110115065e19181a481e70b141e183b9070e004400c8383032e03cc03d8f69011a022c93b864d235a1ac4110812711620a5411983a9009e2c8426080f505da3cac13184a90ba200dc84b843c8467148440087f70d123a2c2858dee81e709dc0cb86a7058a004400c83830c464ccc59080f501e6078c0fe8565231617841198df1243222c22b2cd5b1a62159468c4623832e0674162801920520a2499983c323de0e1c008801907062c8485c8f2b0e2909de1c18ccd032e33c400c8277191203d48148bfb059b426c67b427784ee1a9a0cbc6a70022153439980d7032e46b413b8c88852b39f43c98ddc832f065c0088f6924ee22c435882c50706188c1dc864d002249dc0458f69003240141058419052201a440a87d902de0c5c3f241978a9a1a9c39980d7033a0b141e1801100320e0c6448afd199a33d40cb82210cee013c802820b00d203ac2498529052a43ec67b8f0f0ba10a560118011070a1404287850d195e071ca37876110221f1c167873e84ef0e0c66683c10d7e260c67541978a9a1a9c39980d71912065ca3a8bfa832f09dc2a6873301ae33d4011838504163874657850f0f9a1f240cb88090ec21f6a13bc7330a9a1a9c06b8c89070e004400c947517f609dc105852500d218cc313827502ea0b3213bc019002240140ff851b04ee4bd414a47338e660064768824d0146052c0ce82c50e6e1d2c3c48be326922d7a3c4c0191da2094c1c383832052152c07a92f70a663f5a3a5c0191da2094c1c383832052152c011801103fe14440e3857b05b2400a39bc733033a0b141dc83870e6e149432681ff27a622c43a58afd1fd62f8a3a5c019014605140ff93d305e6052c07a838320060df45ba81bd074e1f8c3f082ff0fad1cde00c8ed104a640a4051814b01ea4bdc1c185f90c4e14cca1c4733803240a41c19155014605141e183b9002246b481c8733212632746668ceb292a33da399ccaf0e4f019c03e47158ba2098c98b46a7858a0e0c353854d074a1e22353c383058a38cc3538cd9070a006448f80d7074e45543f98e608d4f0b141dc801100f63da404592771cb21d2c3538d9285db0ee41c18ccd189a3e34a6681831c7a0bb46c346a790ca22c233bc3830c470e9c3c444c1877233c47c694cd030639e46d482ed822204cc17644a99a8e2194683443d9b5e219473f42f98266474a166c807059a2042176ca4111610b361c28383087a10dc3d1922710050b168cd828d88321e2a119c28903fa08fc98b4187924a0bfc18b89208283000c1198231197103ee03c845f28e500d628c851d15d22bb407d82cd24d600d4672814119ba112420c908f098e044408b8c97045a119c0848415027a051421191bb1905050628c851501f609141e986a702824624677414181f6145428c86a715da14745748fdd07a6)) (q (ReplayFast.packedGroup 6 0xf0c38b9373010e39ea38bc3c304a2049c0ca93730e2e1d3c62f471784a2049c3b043c387864dcc3cd879125da39dc38b8c608f234bb46ed43c384a2049c3c8876126e6270435f8c5b0e5e0f0a3b0c3db0ec11e46128879b26e6309c3a7c74f29991dc60f081f8892317843b34251866a0f5432691290922094419a8f8d207a303c59a8c10892344a424847618ec20fca248c33504a210d67c68135032a306a128c793066a0fbc21a912907aa04d47c5903d1f1a0e243b882510acd10d619a83d5026a3e2c3c983db0f3a10d424884df2605124624880ad25da1e446f144358f3a1e4c19a83891f1a40f409a84910b320f6c1f784350176094608a82508f3b1e4c19a8f8d207a0f5409a8f8b07b61e7497587648f3b1e4c19a83891f1a40f41ea813509223e2c056859900ea1e746b28f3d061e1ab23cec79118511e6e01b84e6886b04d41ea80751aca10d43568f3c8f270cd43c98799a07a45a45834793822a0cd409a8f8d07de0e24128c3a71081039607282508f13159c5ff43358f124dcc3c9879925da0f6c75487670c9a0ef470f82390bd21e6c19a8e7f1f0a39da19ad1ef06691e6e6a08f851a8d1e663c9864d077a08e49b9878907b6446c3cc8ea91b2e1d9c0ff85e9228a36723ccc3db09220fd41ed8ea90bd21e6473c8e7704fe39b23ccc1ff228a39cc4e08e7e8f274dcc3c483db0f262ca459592ed1d52366c6cb90db19fe1afc4e08d948f274dcc3c483db0f264bac1ed8ea9033a44a43cac7950f2f350407a8c5c8f2b1e5401380f524ee1daa3cacaad18c2436c6014793806e139c3c483db26e63aa40568791184e000c013820b24ee10646da90ad05d6220a3c8c03720a51e263c493730e7236643c8912918bd1e4639c864d077603d46a18491130639ba3c6cfb916411e261f7838908321e249128027219249dc3c5cd991bb24c74583478988320fbc9128027219203d493b8b0710ca3dac6814785983243246d0478390ca430c1c0837711611dfe9068d3e8efb1a7438c88ce8ef7049c48a4779844651623bbc037212e39ec35f89c11cdd1dd68128e6e8ee32ff459a8bfe8e6f1cdc688476b9a1e2cd468f446388c60f2a3b2cc2f166a30fa3b1cb35184d1d8626293028ebf349c59a8d168eb7376c59a8e128917047424541ad802e00fc0d681c08e9f0ef485b449d845612722cac4630b2a0f2a3a6d31519c51d2e5fb8be500ee1a3a3a0c45913051cfe2c690bc8e6f2cd405d473381b2043a397c23d025a389a391c0f51a291c5e9a48b35041609348808e128e2b3bac29083a9113d1c3e85b8c768a6b198c386408d87ae09040468d7089ff14d427f470da3de3b0c1e5470b846e519a36fc23f0d264622008c011152d016e008805a8d5b0044356447d802211f236ec01121090cb6008832c8d77004446e40df8022037a353c01118651a660088e028d1f00449ce467780222c12333c01124b9198e00886668c7300448c246218022371a30ec0111c010f2e00883ca804b004401245f19fca40522e2c2610576018c901457988b61174935827a8ae31aa42b5d0df26121314a61455f83fa03d411d851922be09bc49c8eaa8a9f3ad42ab849289e3455c1f8419f833e15f21e1c9c1166a0f0a24ec41910c512662c6827e892304fc891448b8b161134242c2eb1f6d10d6019905d1ee90f0e35f80ba8783190ca05408da052002461c808d077a47ba1dcc3a70f0d0b562c6942f23de14d416a43878e6a51d21c2c2231ff50e0e111857c86d70d6c384918686c71b14389434da1f22b8a1a4c23b29b238440ff825b23b10cd611c912e8657162411585a2862b11648b54251830a089c2c4825126910c262f48f7285ab00442c6807707a60d8c86c42cf8bc2462a165c4d31e890b260ea856b1e350a8634e90df298503e62c48185076e03e400342958bd60fd2146c30b06122122140c011222a4e7441141ed85aa06dc43e41eb80220d9419641cd92be3b3c4ad41c980223f2469286d2838f23242af88d08337256c78d895e8333019c04140f386f61c82036cde919cd008ea308ca280330aa416a831080231e2c0e4819b0f0a0a340368011090a1e2a008c28d00da0f041dc8775091618bc00c80f30d421a3c011877f062a0674008402380da0a3434786990d420e1c1c282810c2e0ab414d40218cca189485540198f22066c3c287010f310046011802100220064954806d07820e1c1c286a70c2e1e7c7b181990175066e1c0806d033a1e2c31786a70f3e066c0e38790839301b41c28732838f01b41c287330f15066e07986e90f3106660cc819a83634c3c1118cac8333125424c81990f19066e24e877683330e141c180dd086901b6036879d0332082c33b854d03921e6436c83b907de100c2bb85790ae21e543cd87970b3a06c42f8877d0e9a099c3af8785059618720ccc3b907060664a1a933283330e0c1c3806d1e561e5c3cc81fd033215542a7879b09221e520ccc0f500da07f41c183871e561e743cc83c3077200440cc82630ef602342dd859f01ae33b20ccc7970f320f0c008877d0ba2171406b8cef235a1484744859d0f2901b63bc879d00da1e6c3cc83b9070637ec2b0875b0ed6066c0f5804f0cee100c0cc83aa8337072436c838707060a840e681cf0c721df43cb879f12de17048ca41999bf61d9439187630e9e158430d82cf0392) (q (ReplayFast.packedGroup 6 0x91e6448afd2205073e5708adf18fe440c5f8403580aa00d40e78cf305e21cbc123896d17f1091e02a83db07ea17a41238cf68e5f015489487908e4711349c742f1806a01540e78cf325ba33ba0e7c035039e4bb402a872f1909073e97680f500aa44a45fb408782520bc40854035806a073c02a8087190d15f68048bf8810f01543b08de70e8233a201ac1cf00da00d428c857d0476444c0438055150232222bec1cf2236015424cd37318fd118e26c8ce2806b073c02a8035213625b4641403580da01541f78389230600d45fa8029047607f43c642518b22118a0e7d129039e0942216d31519d1094607a806d00aa2da45fa41cf81ea15f2036c25100aa10b403681cf25ba32aa0e7c055085a01b43918c770f2632b412881cf0bd632bc24c86bf194d073e02a842d00da1c8c63b81cf194a47dc0978ca68e470154216806d0f2632b42c681cf194a09441c487230bd632bca178a09059242fa391c42d00aa01b43c98cad039e329403b868f23ee329a0e7c055085a01b439192fb194e44cc391805500da10b497d8ca704a231dc24c81cf195d1c8e036842d04a201548c18cac80db09446d9806c8d3317ac7b7443799d61a3c671406da6e6015421b842d00da1c8c5fc93091bce13148108bf280db10dc216805500da2fc42cc86990e96379c5f94699886e0944216857d80aa460c5fc44378afa09442a683db07de0e241d2921d07e610dc21c88a5106a4a8c44c457d80da10b4128805501ea31fc1e987670bc217ac3c88c890b1a43ac39f85bf044214042be8c7880db10b402a806d0d322fdc07a87bf9ed632123ddc4e520411e465fc80f5190d01b6216825100aa1a645fb8cdf01ea32143b385e10bd633cc67a806d0aff15fc7ba4723806e425c1284699a5ba0942216c42d226a0942216d0cd085a1c8c2c690b70d311c8e34c8723085a094482890931bb6456c12890512126378c1c48d6917b6039e09580e6885b094484992dd08591c8e6f48699a12609443d6920d0f6a116496e872307a61e4c3c886a70b1a1a649888cf9229e3422391c72318591e4e8c182508f2330bc07a8d168f1f09641608e9f20bd1cee8ce91448e1f13ac893445d852e1c82216d2ad18590f0e05693a8865f11741e5431f8bba178c67a4251a2520c7c02a825117d203d41e18cab065e32b42c6870e865f0944001831f00aa2fa41e18cab261a03d463b8de9194e0f6c3c984df065e1eec657432f993e067434e877d07021e7c327871d02560cbc14c8c8b05d621ac43f831711150f0e02a8251063e2fa407a8c771bd2329c97689c11959094618f805504a22fd41e18ce500aa0f6c5fa80f50f4a1e4402a842d19da0f4c5ed917d070a33bc2c6868f0d3237dc40f878105d6325a216c05525da270467743c380aa37a43d24251863e094402a838907b60f0c2168bf70e762f943c791b117e11e3e02a83ef07122f6c0438bf90b1a1a3c6fb92c9103e0e9c3ef473b951e06741f790db02a209e48f2815d074e095c0d1853323620c441be82e517e2137c8ba442d87860154547819d25da2fe44e0842c878701545f9873b17ee0f0c6f48be4878701541e1937317e10f0e02a819d151e436c1e983c28e770154547819d25da1afc5fc842da1b62f92128c389063e01541ed87bf085a46c4128873b19be4c3465a83852942338239dc3db24a210b43df872f010e06744e0873a8e5f01541ed83f50e5e5174679425181ea1af464284df0f8e094464384d90f1e1a3a3e3c0f5261a31e435e84df04461f1c3dd8c888f8f403ca24442d81ea1f1c6f4805507b6494421647c780aa1d3a3dfc0f500aa0f6c3b392ed0bd24c2426284cd085a1efc3ca86bc8f7f01543b385e92612133421692ed1d4e2704126944919ed1e5622c820b01ea06746438c891fd20e04a248f5326b61e5483b442d81ea32041238cea878701545fc838917e6109426683c317f61ae42f1842c8f7713642f188be863f3fac849807f044201f4088800301ae247c1ed83ef07122dd48d88de7074e4c2492884c50f760c7c1148dd5197e454218fc221022215c405e90f111620c7c43747bb9bc2454c6f747b59a2203d461447ad9a1e03d461347a78bc63a023d1cd550bc6354a3cfc3810d3a13ac88991450f3b3bd4390479b84b60f0486d479584aa194c3454793a36232923c8d1b119b91dde8d88cda8ec301541ed87168e77015439d425184a2321c882920d19d109461e9825119121a74549874fa41a320239dcaf919ee233c088812b026e326c39d8cbc8e5f015435f89c119cd1c5e8d88ce08d7b46c463f445b88a61d12216c8bb0d7a23521e1c4eb0d3a22dc970842d08b61222128c59900c20b52097c45909be493a02ac3c300aa04bc12843c380aa09441a8cf69001a0f5481e833588be0d420e7c5eb0ecd039e6f584df0292469c06c8b7080ab015419a80e5824e423202ac3c326e6015407290c901ea4b746a140e580aa1c5c9b983c304a24a9c6d98c0280ab1c5c9b983c304a24a9c0938b0b161e2c340ca8d4325da1e540198e0b1c2a01540e780e701c91c5e12883c326e64a9c68743c3806e094409381950786153484b852125ba40243bb87171ec231bc39788448e2f0944093819507864b7480487770a9a14841f783890e2e142c44f884507521cbe3978123160d1c5e128874f18590f0e1288127032a) (ReplayFast.packedGroup 6 0x424c6858f6b1b85200e6638ca10fb232c2400cf1b0ba91dce09d86b50ee51ff69d38c8e8fef08fc1ba8270835b07f401481ad28951fd612c86c706e62592116c22d0fb9073e1bb949f036e073a3f9c25906e209c20e7c2450b1a073c34f8713068a0cf4360884e8fe3132c84844a98b1a12a41e547ed86ee08fca4f869f0be61fa644393308fcb2fac3ec8bf48dbb16342e8912b03b21b1c36e8e988fc7088c59b47e19fca02d4012419f830a088c145819e8f1f04a43c747df80ce3b2c4a58d088f1f09543c747dd87a60cd23edc8e1195e3c748bb8ca6866b04ac19a47d98a160e0a3ebc69f158d1f4e26b83f68f9b2f9495580828be3035c5f245358b6e45c489d4443824623821c4c20b1fd218e48f7801300160074802806901d63a7ca319014866f082c75980731fd251a407580ed1d3e518c2f840bf824652a2040c081066e45a405f4337866e02040ce808d006a45a42218d3286933d0c5064337866e00d404083d70482462403a8ebf0c5a06742c685130a6a43240ca812706920e24221c081032a049c08883d70482462403a8ebf0c5a06742c685130a6a00d4221438987123942221c9ab078d0e268118d88869300d460a8443189d0cde8b48081806a0e242c6808104760cdca508c7d00ee096c8958349017e0f4c875866704fe434219bc081006a16343eb9311017e1f34040858d0fae4c4405f81ff04764914a6c833704da1464a4f84ab275a37da3e6c54d06921f323b3c0930959020601a87d30b1a067404093110ece02fa3e9c58d01024c4405f854d033a1f4c06b408181021f5c05f8035033a16343b3c7d3294231f2040c0810fae00d41e9845f0d4e31f42c680790c721d9a3ebc0352475020601a80811922424c6af47d3a3de436a3e7ce9f00e5020601a808501024c746514081806a021408c94bb01011f3606b8c7c8f97047464847c98b2a3cb475f47c7a43202123a4c1531f311c362ca870c878f428c8c440bf806a0f1c05f94a11a6502fe01a83c71ca602fc62787490f2708ec53c47499b66372a05fc3c7006a432466780f51a6600dc72987411b96142c11280be888700d42268443010a1d248e343c7a9420f1a3b3d02519a11c1e0049028878f166486683c68d7f17cc2bfd04108d617fc29144918e0e461a1e3c6bf078e321401a8d391f6a2444290933a878f15fc1eb90c90d7e0e241e3943509210f1e2bf8241078d15fe35f857f18ee00d463e83cf190616341c484190a1622b49638f890ae11afe35f825b0ece3b4405380090f260f4447291d28f27096c768802f01ea139c5fb4767806a335480f813d1caa46fc9538d8e8e9723342b088c68d7f15fc35f83d7048235c235fc0a501ea00d45f78cd31b66328a2bfc23b078d15c638985f304fe1b4a2b5c85710a6156c42c4491806a34dc6008db31a190f1e01a83c7092232147da8d3889231ce43a0912917c90f1e0c8803514f20f1c7da8b55175244ba1e3c25b15de2bc4241427f856a3c6c415406d8bce240201ad129006a01b40498289006a01b403e809304fe1d2c2b8856b0d3a035c82883c7023e30fa1e3c0350126035c3a58767138217ac35f8c6a80db00d413f874b078e3fac2bf8c6f092231b403f80351fd601b40ff822927a62c1a2bfc0350512096c01a828900fa28ac03343c784fe1d2c01a806d0ae20f1c06b807f16d22a121e3c3c7006a15ac34e874b0ece17842f58c72878f00d42b586a30d3a1a442cc806107a61d2c036858d21a240e428a8767078e30342f58c0684ff15fc4b6857f006e024c3a5803526e60a2406b909718c216343b385eb18c609fc35f8c5a8aff067401a806d1fd64dcc3c9857f05122efc89a8e7500fe07fc86d82211cf6451498a8e7c8f770884897457f806a1e4c9b9857f226a035a2bfc06d047600d42bf81110ece0fbc0ce874b07122da453c83a910c24c2426287bb177639dc1148fff1c1e0e048a28b1f03a305f40e881808f77460c2f58e7f178a0e048a2879582fa06040e882708f274dcc3a58c0300da1d2c01a8feb18be08ec5b48a7918ba460c6304761865a2b8a3a5c03501ea1d2c144475d8eba49b23a5c57f00da08ec03681fd006a1d9c48f85eb25ea4514a06457f80fa00d2253c121281d12661e98dfe8657409467242f18a0e0caa123c5eb19e9073e1229238806b44a401a412f9c2e0e049f783151eea4d6c0a6865328c61a2c29d917e80ab108c7f9403589320674036803500aa0f6c0e78de7094e00a40fe824705e204bc7f38cea85e303d42bf84eb20862b947f482551d3e41c499b904d02563cfa123c2f10e964e54123474b89be07f407a85c10db23c743858795215a31d463c8c8305d6179c44444a780aa073c6f38bf309be015401a81cf1bce2fcc9fd84a6839f1264036805507b6073c3a581fd0ec21e4c7f38ce28f273dac0e747618e92410a3a5c1cf00aa1cfe7b58bf0894f2f948998bf2893300d402a84990e965284253873e8e9701543a58cdf094e339c3b08cf509ae4c223b0c4990f7600d23a5c499294200d23a0c58d23de08ca253cde9093300d40368055094e163411d8a790ece12641e990eb207232242f58c82893301540368035094e08ec53c8498894f00d402a8c852266407c673813d028a326422884a68e7f04bc673472f87a61cfa178cc8115ca440a0e7c055006a01b41ed91b1039d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x424c00981f7010a088c0058bef045e31f401890e9049a32ca117cfa503ed086642d885d05fe217a0fbc0130016424c5f78cd325123b1c63e40138102004c0fb8219071232820fbc01304321664030800b03ee2fa411790e905aa09349038c76845f002c00981f717d216640308219251231dc01880fb1916432c9048ca7049a0a520fbc21901f61c9a009c2190b320184005808103ee004c5f6843705aa12b2009c1f704321664030800b212610dc16a8be50b1a14e42e7882b06ea004c1cd8f09003a207c07d8be711fa08bc9648bf3027e1f0a24ac1030002027221bc1f72126086400588fd0fc90ee609e8f3283ef0864005909303ee020440183b90d1d07de84982190b3201840fb82d50a72166403084570b1a20ac1ba8013003a43a4126822f241a481c64041f783ee424c10c928911fa10dc6f48c8283ef4a2484982190016166403088fd092a079468e8c8118f207dc0c28223295d125647e80fb0b3201846728c9719721a3c14a82eb25621e0221bc1e51a3a1f8c63c438991fa019403f43758b1a47bc1e983cb0cce47fc397429583ee1a3c00984590b1a47bc1e9912b0ba21b2c29f82950d4618cc1d7848909620e5a0fbc68f003a004c2c691ef07a616d4351869103ee0a5630b8427075e0e5a117c58d23de43a429c825908ae0acc1cd86cb0a66518c2138f2d0af613fc7aa42198016086411780811846309c9448f6b17f908be10c822f194a0dd468783e101ae01fc1109207049a0e2414a8ddc87130e0413681e31a390dd6117821901024a246e1422f84324334117900918ed08be10c90cd01024a246504219a12608bc005821917e20dd463f80311d8e3374874824d24110dd69068219045e0dd47d28cdc86eb08640058bf119b601dca178a870a523d6421b4219845e4a24117859900c216348f7838925f612547b58c8119063d6c29c86bd049a095412c845705660ecc2698f47030a1b1416089410222322433c86850432087c63c822105d20dd41a0449583ca3b1c2858c8111f232243eb8c79044644e21c4c00b07073dac5f2422fa12608bc0408cc325f644cc662422f801602041178383188a34ac76380d68707002c04090cd045f2fb48048c7a801703d4005420799a6192466c41f580fa328a0a6c7030109050e00e84fc81832f2477a871a80cb019465082291b610196112948680174324005401b9ca6399ca558e5a8017006c47e800a80370e24005801b0b1a08fc8e392f5033a47bc3f98255040e3b7c74f878f0a6a07d200dd1a10fd9002e1c491a10016021491d8ca30fb2334a005c06511fa002c00d838900ca03ec3ef400b8712468400d8c8318ee142c03280fb0b32018400580c107060b0c640401b80ca23f41c4859900c2019400583e101f64684060801b123e038490686991bc90386117807e8037050c2d5850b07ea17ac1c1400b808616343478e170036002c00e849501d605340704495a00a47bc76f946d28c647720a1c143194d030639784eb0d3a0e0406087210556189c32d4383870622c2060c72f09d61a741c087f50e4205843138ed520990196032859900c20e248d0858d047e471c97a91ef0fe6095474f8edf0a6a1fb427784192601019606087270712030424a891f00ca343c90c8d1e80cb1664030807f044201941128d091a321a142f580cd024a3f3a24ac5cd1ed6247c03f822f259a3772117c3e1045e12522e6c59900c2437c03240c18b3201841c4858d23de030411f91c725ea1fcc12a82071dbe3a7c3c78535047e1fcc97a838923421fb40fa45358b1a47bc159814d085614fc2e680e10986006c1dd932f0d4a1c320fad1a11dce0ddc277817f08321cf447a40c1871203041d883dd07c2320463c8c7f09a611cc33c868501e308d464440c18b1a47bc2cc806123420304078822103ea08842cc8061234201943e982230fb503c68d0858d23de1664030880d01e21ad429a8cb520c2323229ac807194a290464540f1870204ec29a84e501e23e52406d1a10a6a3c743e98f1d0fb6201e403938519b9201e9c2844319e114d66728ca7270a02ea060c58d23de166403091a10182088429a81f583ea1f4c111880d194907d63f98381228a07d41038ef31d3e43c409d8181061a131465a939f191914d68d080c10442166403080650286088c65c8495852a22c20a1c003058632ba032c0790fe616348f791a1008645140fa8edf028602cc29a85f309ee0bd49918025265e019434b92810a7e4f82060c495100e13bc79080c110211f4e65c8cb50fa622c2408c41902761ad449548078db203044038cb50f063232406c8091915201e4038ca50f06322a060c80d197232d464f920b0a16132422491f71d6a06945bd856101821112406c8070fb7329409187da900f13341f887fd033e33723fec123211d1fb611f87f325ea48e495e87ec8e9731ec7b58cc2871302040ce874b0ffa1534406854d123e16341e983891007483466247fd8b1a1d2c98880811006424c4a58db08e97020440387fd0c8618fc56a8b3d17261d2c4be480781021534403880d923e3302403c54d123e4c346618cb1100e323c404c11d20c1201e9868cb11986048c84788e1198a3c7466647fd833a02041d287fd1b82424c66047fd900e08fc8e392f5040e1e3c3fe8809219a370a404c22510c11ff63fe8cc28f1f0ddc3c748079006) (ReplayFast.packedGroup 6 0x62c040823b0f0f09b412a872f9d9a066c15743ad80160eb43c0462782a24e6a1d6c00b0a3a14540e783ad00ee163438685b3031650bc1648274875b062c1d6800b0f02189c005818b010206cc5a2918907ae0f4c31e872e8c4f002c3138781847616da313c00b04763b348c483d703160204157826d04aa066a1adccb1219a37d20e7c00b0476073a1abc2b506b60d5c4004415927e1052100c029040206ac3f09350839f002c2c691ef0466073a1a4c3a90e860aba0e7c00b03160d242db91890ee6073c7ce808107ae1e4c1578381075243ac31380fb0e5a12420e7c08103161634005834923120f5c3c982af07020ea42db877304fe073c1b08f5104aa1cb40cd477980521e323b9c58d0e251cf639c800a8e5f38f48668ccc8c4f0cf404a80fa8693002c2c691ef04660d220d6c00b0476062c0d645359c7a4bec7224349801608ec0c5858d0b6e1c4c13f86d324220f4c1d484ef1dc20d22009c01301f5124604a8acf036e257413681dd03350abe06b8cc681f703ec042418b80161664313925b0e5e0abc29c84570cca163441591ef0a32062c24882b30d8a072c2bd84ab0c4a3fdc4bd86168923163429c882b08ae47bc28c90e90316461c24887050e124eb429a8203039610a457d472f8c4e3844005471b90ee00a487346278c4e010c2b582330015189e31383d300164344005851d0c4e062c38d872f033a3f72397c3af0c4e1e1ca39471b8b1a47ba031c0eb00c6480c74f464594ba191452f462780161d04313463d8c7a1c6c37b86fd11ad1c6e44986ef11291bd63a98ee70385173637a85cc8e071d4c79b81c28df7051408446e9845e19c64868af5219a32721b0c377067a0d8433886c08db71bec37488d88d830ddc3f4457f8afe279a35fc98712ee0bfc4c046bd82761ad4972468f85d63242117c22f0a25191636d8a608abb157432286fd0dd62362333cfc10109191646886e711a918f646988d10de622422b0c0790ee5034e06988b08433158410c441f9146107c44f46278832129e1d7889888e311c4253812319b9173637d8701140d16ae7ce92131de5128e67890cd1cf10c16565830514c61bf44fd43058dee1bd437789f8830f061c48b891d060a2462146c8d91096128c45e411991620464146456b8c8a23ba2b0c561060e487a2b0c86b062621fa185c30b137e2762185c561062e0c2c4e3456193520c144d9455d9122224c3718896838f15ac0e385610aba232a2c0c68b0e7a12e4569457f86260c044d6401b8036334a2b2c86d10f60c1418b886a8a6b1c8436090c089ff1fac2c08d750236383a1b4c4ff01090a3641e828d107d046608c836919c5046609281191b39145e1d7895e8a2733648668e5889ff51043e58cce89fb035c66944b190ea0422254d2bf0f6d10de36284e50e3d0f1e4fe8eef14ba1b9c4fb4369823a3272069c11f0246338a04ac09501a615944db8307139508be03e822e84930b54124885485ab035c6784249823e08be67592fb19c507d603e8ce2812b0da44d880d280470ebc009c86110de0c8418388a70eae2202005c01322d2008c04081f51716004c1eb8e29001602541248e1b231208bc7198679093638aa04ac023010a07d40408e291716004c1eb8241012a38ac2248123078d002e00592530025002e011808103ea38b4011800b010207d46218dc103ca008c04081f500260f5c0428dc10446090475f8501227107d600981f505a91036789834486870d0c1a082d31e2507d60ce81f485ab008c009807507ae3fd416a858d23de43a4126844704823e9475f9189033a08bc28b85130cf2065443a811108f2362469991091ca10e26088847886eb253c4ab831312a90b5600992530026067403a83d7048246243318ebf1fea02542bf8b7d0025008e0099169004507d603a83d71fea1a3c2c68241231247bc8758fd50a7e30aa011c01324a6020401181f50026370c2cc8061012a4bec6e242958cea0bd20fac59900c2004c04a801300ea0f5c7fa859900c2163414a853903ea47bc22b82411d7e4624778870926410a56009807507ae3fd412081951d7e049c35f422f87ae163403a83cb08c247bc3e441f787ba13441f940238026494c01141f58b1a14e461540238b3201840098023012b0f5c2c680750796165412091ef0129008e00983d704823afc8c4862d0102008c07d829904460a2c42d40fb9bea4bec05d40f79f3a484c17a4095895216e440b932e811b0aec217804c8047004c00580230b3201840ca811100ea16348f783d704823fd499786630b7218b435784a9011a049c2358411088e15fc8748539049a0e6c017920916f6300a011c013032a0444009859900c201d42c691ef07ae09047fa932f0cc616e431686af0952008c2bf846b21d214e47788411081a096422b857307361244017863d00a5008e1eb858d048216e4280859900c201d48f78ff5265e198c316808d088e119c43a8f2d09ea174412690a3240e35043bc8d1e8027004c04a8ca30102370401180fb00ce004c04a81f481330d9c8c34023812a004c01140958026025404c80f7010212b466040f7812a004c04c8081171a2e2c86d40998026002c0408095198202047168c43030a08948cf4095a126004c0058bef045e31f401881f721d209340c28007052a00c404a809907660fac10f8cd105d203dc3348c90852b)) (q (ReplayFast.packedGroup 6 0x429c62c416986ea05a206fc23b035e16dc28a837106fa4ae400580df075e018e1b88043205615ac03140df8d2a3a8406f822e835f04641e981b7001608ec93685b70fa216ec28e81af0752092445886550572124416a42b98b220bd49bc822d857208b2124c281035106be08c83d3047616ec2db800b0fa24cbc93681b7050206a445883af035e09b40e682d4835f40b40f683951486025484e812b26f1046639c800b035e1d5408c81b7047616dc28e88e304910af60fe828e849306e4458824919b23ec472c4249806a14d20dcc4ef057906be39c81b882d30abc01a84fc82331ce411d8249008606e4398856b09de07f42db851d0a2a00a40058755036e1c6c034801f035e05bc0b4806309620d541648118849308ec12483af0d290b2648383690b0613fc26885eb0c8909262db85150372002c12492b906e2037a124c5b70a2a002c0dc837d06e23a841d7822f873246a413741b9847606e20edc079027506fe14a8ef300f20f2a0ddc0d3045d06e62db851d036e002c0dc8f3703da06ec0d490af012a076c2778304837722c44ba822e837349b42db851d0a2a002c13692c5235206e415386570352145c16a41b9801616dc28a826d23524b1428e81b7060206a445881b90492144a0dcc111045d06de0df8245001606e41e992af026e06ec3e892ef06ee09142db83a5001649fc1a281a9036e257c7418e671bd235520dcc1bf048a16dc005927f0aea14741bb926d07520b2436a83071e6e06dc0d481b906890c1e36a8377060e06a44af82d4860f0ddc7a88301a7b2195a0dfc575037e1a542b58043075d06fe5e881be851f018c83841bf8602164412285b70a3a381c1e4851500160ddc16480df0d823d440df828f23520984750839b08264112180c2450b760efc2db851d0a2a002c1bb926d05921b5406f8f510caa0ebc8d481a912be128a164c3770b6e0a9c32b82c904da4af41b0833d03520bbc37442c9854e0adc1bb835d1e220d040d481b982521ba206fc1ab03f63a4454181b901be2bea15ec2bd0db6234437288d4857b231446086e3117d0aee9bc85aa8563049c1a841cd8a9a07320d8c2fd0361006616c801885033b3437a426780ea1582009c99d002506d615881b48407118483c4201903e0a020efc7191f3d0766014893c83ab0e0454d41cf8dfa0dba0dac2bb057903ee2698f46801703ec00580131c22209ca6c41ad82e201c20cdcf4309de24aa0c5c4ab1d6e080c0e140fb8016457c009408181ae3332010c1df024a047464740138e7a002c11d85990102062c0e781ad060e1a5c34f80130e120dfc010912b04ce4b8a010c30700261664040818b039e06b438487728027002c11d85990102062c0e781ad060e1a3434f869d0b1a004c86883bf01ee47bc0108fc504b650bc13a81d503f62b8c36e8fdf03690086183858d001608ec00985990102062c0e781ad0d2e1a7c01086c50b9e076470e83a9055e03ec76c841e80430c1c005823b00261664040818b039e06b434f869d0cf2066c0fe8e1d03b2115c0108551059237e20cdc0130102062c1d482af0336107a0dac1b502760c341ad419b8b1a1664040818b039e06b4183869f00161a3407b823b0d3a1c444308881111e227418080bb010a13246fa40fb838618ac4ad4013860e062c2c6836300161664040818b039e06b411d83070d3e1a7433c801303fa09b412c82550eae03ec16483a51e36066c3158200859338b471f8cc71c6e1124264812508ed004e183818b075a0b249e7800b036e0ea42cc8081039e06b411d869f0d3a004a183c00b0e721664040818b039e002c183858d04760d2612d91ef09050c1e005874106921664040818b039e06b418384c100160ea4157841f0b1a145428e85af0e1a1ffc3fd87ef0aaa1f1416487f88693002c3a0800b04760c1c2cc80810316073c0d6858d07520abc1a4857f053a099c9fa4349860e1664040818b039e06b41ab918706920b2413385d48693062c2cc8081039e06b418384c106910c1e0058739060d0d362fe860b0d5d0c1e18380810316002c11d834d01ea07f470e81c303b21d4c2a882ae869b156c2c691ef001608ec2cc80810316073c2d9825b285e09d40ea8b1303f60d322d9c18b00160c1c11d83a901020abc2bf8599039e06b478b841e8aff070c3a9895a8ab7002c39c83070016156c1e990d08ab7002c11d8a7903160eb400581fd07520c1c2cc8081039e06b478b82af09de3d0c5118a250ab628822abc365014d0eb68ae800a860f1664040818b039e06b400585b1060e07f41368255074a07f407a90c90e5d0c1e00583070316166404081cf035a3c5c39c8793055e0ea40c582c906eb228c452855511410c1e040818b00161ce43c983a90b32073c0d685b10f0d080635f83750afe155c4e883071375073e0308b8a835b062c005858d039e06b436287130f01077e6588d6d023637d20d6c00b2422002c3c0800b077e073c0c587730d9a19043c686cb24d608041d685b30a2a00a42c681ad0ba207640ef81c10d760e9475e478d8016484400587810f1a16cc53c478d8016062c1d6878d07ae1cc404083488f1b163411d826703de43b42db43ad839e40dc005878103160e941d680f50016147428a83ad039e062c2c691ef0e2609fc365926b0f1e1e340d98201077e46223c7c58d00ea0f5c386478d8016) (q (ReplayFast.packedGroup 6 0xf4005822d01be02140db86b9012e03d40ce83d320aa06bc8a78c1525ce35f20d7c6d9009228f48cb92f706fa4b140d7422d845e025c01e81b70d72006c36c800b01ea08b414d808505722da42c582bd254e33049748cce857b021415e94a91b12442c6e542bd822206541b442b9875228dc85787551e4a2b3a14dd1c705270934a19422d803606dc01e822f045a021407a89af189e38a484d8e5316d2372c8a78d89028a452c87a422d803606dc01e822f01ea025c35c86d90016471c11692c5075228da117c097036e1ae400d81f78092162c6ef41af940a021477981f713c2020417f82d91389025e01e81b70036025c11781af04a703d48b48bef25ce33020d7c03d035e025a117c14f0bbe067435c81af0092021403b86d9001628f4921916925ee0df46488cd30daa3bcc1758b75139a1bdc38089e313b616b423e41afa476053e00580de812f00f400d814f045e021404b8ccf254e065408881ae845f00f40a7808500f652ec7e08082829f06dc01e9253029e26bc667414f8036067401e81b7029e08b68e38b69049a26bc87a8dca829f177c5d2814e83db28f411f8b74829f177c8e3814d049a43d4001403d836e006c36c800b0bc607b436a87551e4a4b1401e814f202e46ac1d38a33146a1bcc4f341ed83da06da0fbd267232e3b4c4a3816d140a0c6418e8303134229d419889e0839b006c36c800b06ee471c0a68b69258a18fc99383a9037100f636a92c5029e00f20ddc8d50eaa4b1413841b78036002c0ce81f7036e02140dd8dd3039a486466b41cd80164a9c7d08d908377021400587391296335a0dbc00b003603d462b8baf24a608fc8e3825304ae05346e98945030a467c5c08e64829b471c12b82531d76068a04bc0bf0109006e36c800b033a008c00d916924a606540888127012e02140a681af1cbe442c6c541af8fe23e846c4414d9b9a372c26581ae812f006c1eb86d9001609043e88195024e494c8b4819d0046025c0fb80bb0216178c1118866821739c44328da2812f1b6430789030222134404b85e30d7229844d08173140a042c18d8a74812f1fc46ed401b8db20674011801b0016037c04b814d18fa328c00581bb19ad053604b800b085a002c2688b5707e5025e256801b029a025c00580df0f8d025e00586d9033a008c00d83d3012e05346e98dcd00061ae42ef864914e61cc432e8ee7036d0536256814c82d317ac3d3414d801605a48fb925f2316353204bd13d0d9e3c9404b40df8db21aa49888137047e0ddc998913d095606a200dc6d9033a008c005801b039a037c6518c7d19ae053498681bb870a02120a6c01b01be07340058cd119ae1ae466985df0375037e0e686d9033a008c1168dcd1ca2037c0a6422d839a1b640ce8023045a037c04294ab1a66402c6e541bb83762352116c1cd0016395ca5580df0109073600d800b039a08b2085c9a104ea042c502422d96ae06ec3bb81ed0433321c7b58ce0839b006c36c819d0046002c06f81bb039a02ec7d890931ba907360e681ed8bc62f020e6d0cd1c2648646ed41bb8db21d543678f25258a411c2fd863d1e6e09ca06fc01b033a1b6498680de82170c4c7d489c48037042c005801b17de31f48538cd6803712b400d410b8036153400593150215062e39f8be48217035c67092fb19d1006e36c819d0046002c06f801b0db2002c0b4810b07f5006e042801b0316313c62889af18ad06de15482a704c209ca0d7cdcb273e357a0c5c18b0a160794763834f044a31f20c5cdd3214e343206fc0df03160ddc0058f25035d062e1bb823f01be002c117410b9e0e134426b8d3f1baa3b1c73640df8046002c11f83770b6e17cc3678ecd0351008e39c80228163163c2a5408193fa0f1c04086ff0dda29ca040c3c713fa28143728a0080c704a4085402381be002c01194d900c6209c11d85190d5207fc9e8822c80c7037c011823b03fe5364005882704da52c414d80df0476008c28c94d9104e018c0ff90e30a224f448b8854d0d2606dc040818b0af6242429b83910162185a0dbc035095a3362031c0230476146400580df1e4a062c0d740238476037c00581b707a61aa4351802303761c0c2dc858f039a0df403182d5057a3a441d78374839b08ec1e985b90b1e1a8c38186a9001649b416a822d1d220b220ddc0df042606dc01186a90476002c0dd84c105720b541d781cd205a0dd20e6c37d0476257c29390e68377037c0db81bb0d52008c458823b001608bc16a81cd03da08620e6c23b24da002c13683af0399008e06f823b060213040118063052613f41d7841e852708ec03183068047037c18084c106e206dc354823b0016084c15c8307010a0c341498022861b13f41d7874285730dc40fe82b9295a09ba183c00b02d24f9a180c0df0476002c792822f0ab90b261d78758845b09b4a5892e283771aa43488ef7045a1d5a0dcc9e714661b9c51b41b7836e06e40dd406383fa018c3bc42bd838618c497142b986e20df415e41b7837208ec1bb926d001606dc16a82b924be462c6ad42b98bc233dc8668e7e836f39ac0db8d3c8373037c15c800b09823c940dc42b981be002c792823b035e08be78b94c5106506be7a184ef078d05a62f585e301ae33ba06fce1101bd04667b58e7e81bf046406f81351869037e00581af047616dc28e88e301be0e9493f8168836f) (ReplayFast.packedGroup 6 0xdbe1b78ea906a235042bac06d23150dbe1f083df1a890d461a8819125da3514a3a823d0eb50d4697693951bb6418c73f42199bb6499468740f187de067410c800b01e20a241b78feb07de002c1448035251238e2078c21901e244cc1a89289006a4bec6624351806a4a2466142a1a6de3dac2f38c8281e303c4150830d23610a8663f842f228503c6150821907de002c3df84d31ed603c44a042a187de08640058c7f06a2337c1f08ea919ba14e480c824d22fe4e546714219843215d40ce857b219a0a8226bc3ef0a390a862c9803509ae38ec8ed92431da639c41508d9a89af00d42d684d7230638da2d6c3ef23b614742d5ca3d21be2dd22c9c0351c72476c9218ed31cde0a846cc457b843215ec01a85931996476c5ab91b08b27086414f857a8b1f26bc672457b99c200d4661858b0af515fe8d28c82843315fc10c90cd2012351210cc2190aff15fc2c1d18301ad15fe14f926518fd15d62ba8feb006a330c14f8cca8aeb15d47f592ed0afe476c5ab457f9fd61c5a2bdd1db2486336c8878c928aeb3fac15292ed0e2d15be01a92ed199515861ea80750c72164c09a8d6509be3cf419286ad084e0c52194c12b09be05248d383291e79156e01a8c488aab30dc96a92168aa3089c115860e8a972a0c13a4537899a316a29ac7071ed1149e14c86350af506ee51981bb11d914761d78a3d15fe48a415582a921dd10361bb823f026e2cfc3548b750819145e09b837709be4542289c4eb070201248ed8a3d25ee194c859426d84761a741c091130e4236ec136851d2962196a27fc4eb0ef913f601a8cc889af00d45b490931b8513261ef93a28983460c73a44b18f42442c1748c75095705249a0431f863e33ca251c7a30bc217ac6ad4499a91e000a185c38109d61c7439090af25760c2a24acc830bc2321a248c4910bc22cc2248c3ef003633c2242cce10bc23372241d0af12c21a7c1a04395872a39da23bc4cd19cd11862668e6e885f13347a542cf9a3e384c1678e0e86eb31041ba442d905e10bc2338108883f2fac5f3934517ed0ee61dc8c6e882709e412b837488230fbc0058c49203e05148088c1287f700d45f643eb86ee0b521dfcc1b089a0efa1e4cc290176442c60c43c7a2c60efa0acc1591da50efe5fb8b071836019c2c5822909090ee69a28c1c876b319c9168c1a875b16945fb43999b4e442c00143578ce60d5a19dd2631af633c217ac33b05ae06020dfc2f50ce606fa1cad183070a000a1bfceed1e510dd60a880a3002a057423292a526463e74306862686df1e6c80f814522664a241b7803506ea179c8fb91af1b010dd601a91af1b050dbe01a901f028a4a241f7800b235e36121b4c3ef003622c2078c6790d0203c21b3cd050016340a1b1c127029211947b389c3234e0d6c0068f9d0116130c1de85cf0a7203621adc12706ee08f404782750fe60eec9f242b3877a07fc29c8b751eba3fa48f782b328c50d5e33a83ca86ab1a242878479076a169a1a8c035198502761f0809c869f0a941fa434588a204fc24a429b87ba0a6a19ed1f719d10c9e8fb8cea863b01c44f490c68633351498a8d46819b033463f43139dae12ac7738ecd24450c361f083dd19010c1e324850914d50c06262939e85ff46c471d42ef9a0a219469342db806a462c63d42d5829204a40be42c988b205246f580d909790af622684491b010ae601a8cca854311441dc429b87c2526a129c4eb054108be0338474834b0fac9c940c7834a00140634161826e13ac350837b02fa034438e836702c108b68048bee841b11242b741dd8822104c08641cd841a10ca0ddc43b143503ce275813706f603cc39591ce836f0a2c6e540f389d61a840794063828e0bbc03141b189a61a244a041af9dd649c20b4c4d3024611ea0a6c1e512e1046e0da81a281bf06c49878cbc816f44f4367866f079500f663c8ffb193d006e01e800b016e046c1e9801b01be45a482a80bb19a2453c6c540b78036046c0a6800b0db24efc88a9389016e06bc0a7c3d320a90536005803d023605340b485e30036053c05d859900c203d48b48c9505d606dc0dd8b692216329a0ddccc5017632541758ce5075214b451789d31db642b20dbc0770db228f48cb8ed306fa4b1417989e11392274c37686e10dce275c4ef89dd1dca11f42d6827482d345a4674414fa4a610b20a6c03d0036002c0a680bb262a368c0e2824d006a465c721414d829e046e01e801b023605a4728814d01764a9c7d88cd082d3006c08d803d02d24a9c005842c82d3002c01e816901763ec488682db1ce105a600d811b029b04a40a286d906ee4c6208dc03d0036002c0b48e5f1b16046c05d814d19a21ce48858dcc829b046c8a780ba823739449298cd10236494c6688ba3174205347658dcc82d300f4005816901764c547388da309ae1a1408e844d08ed05a601e800b24a605a466d8b5722f233a20b4c1b707be05a401e86d90016162c0e6823f06ee08b40dd858b07be1b6437681dd047e13bc4cd422d83ba08fc4c541dd844a358c8188dd4839b05a42cc8061003603d40e641b782d21664030803d0036002c07a81cd036d05a601e801b0016178c0b48b69036f424c6f141af82564fb435484992322107431986291c0a0c9c0d4409783ba0e6a01ec22d07a6025c0ce803d036e1ae400d800b01be41540d782530036)))) (q (q (ReplayFast.packedGroup 6 0xfbc005829b01ae01f48c08c61024a30fa152c34917e20a948d84349a5aa01f2181cbe70b063072142c0d717e906e606b873f0be1053e269872282371b142e7406d80da053c8b4819d00da0d240a7835125320a1481e83d50c9a3da4953883b00120884814811b070e0c0c0dc824d1da10c0e1b38e4b09a250b20dccb070b163de49738d84823740f49538f6900124bdc779929920521b5441d8221026a0a141ea864d1da209941f783a706060d9c08d85e9037215342838ecd14510c0e2ee935913ce274c49483030c1d0d460ce806d0692053c94c8f69026a13ac004933720524bdc1c093ef21660b948544285a2d24a241a8929907de14742a69197049a40f484c928907aa193441d8221050a0d9c08d8b071bda0a2c6d5811505e5046e2f48a3102350d9e7468df1166a22c2142c367262a0a121b3d31511620d9c7d0838686cf161c7bc42859b5a22c41428d6a86a34a241f792990a2614720a7c34900da06741a8836707de002c24a84b1006a094c0a783691c9e391c1618e4286d30fbc005874704a600d41fa85e10bc639220a7c3ef16d2006c206814f06d2453c6c344b187de002c24a82b907de002c1b3849503aa0ea4258832789220c9a258c3ef00161a74275838101e61c8438e90af0c5612c20eac00b16d2006c0ea8cf7195e10340a788b1221632720eac69d09d6075438c86532151130612b91a2896300d4a658cb0892b0d9c1f7800b092a16ac26b449586ce12541f7800b0a3912561b383ef0016006c28983ef001633dc9218a3d03da162c8cb8c9d16ea0da412682211ef10e56458931519790d9e22c83d307de002c8ed8f49241e137c13c815d0ed2122412b84fb1e010d461a4806d033a0d441b38395006a4834720439586ce12542588feb072912c67f58ce5198a2b9484d8ce90b1245049be87bb194d12563cd8feb0add0e561ee84cd25ce1db4663436fa5ce332a1b3c36706de4a24289920d070f3a1498a8e8686df0fbc944851c86cf3fac921804925da40a42c48c9b14f633a2193d315064d0d461a4806d006a44cc28b91db06a22c1c4a58cc886a33fac8ed856e869301b41a4916900da0d241a89009107608f411c920d0e6e352a1a8c06d069206741ea9169207a04d426f808f211a3cf415882210cf20d44187836727c61e64681910b1a290c3e1ea81351e7a359426f845900ea3d8c3568561061d0d9e3af8d5686a30f84981434980da0d241a883ef0512002c14d80d70a9a094c80484a307e90d461a490090e9d0d3e1f7800b1902006c64484ff0d3a04dc70884cd061631e21a4c06d06920a2406b834f12a20fbc00591830d32356a1a7d47f00fd0d261a4806d201232141a883ef001612541f7800b069d0d466428bdb18f20fbc0058c8706a212c463b4351990a15342bf434980da4bb47f5819d2012321c2c483511906179c28385a10cf208d41a443519fd6321c26f812f06934e54644431989be332c0978ccc8613137c656812f195d0bce07480ca823702ec59a8de30f36000a085d0311ac503ee6ca8e6f1baa494c88580ba81e319040f5406d81f60fbc01a806d01e2002c9448e3922660bca078c19d01e203ec036810b06124a9c08d835106321ce41a44351806a0af47258e43032a04448f04349806a0af418c819524a604448f08d810176442c6e24319806a0bce97d8e40823703ec1f7819d147a0df4155804925ee4c9c078806d02160c2408d84c92361042e1848035254e042c71c8e351afe0654929845102223e8c6fa410b947a042c11e92531cf6460c5ba8e74821728f41be82ab00924bdc9538309006a2e441f7810b0237090497f851c821739bc6cc8fa1160d01b607880fb033a01b41f792890f36042c3268239077a0d22085c5990e2901b607880fb033a4a9c184806d02160ddc97d92ed2186368a085c19d01e203ec184806d254e4bec05d92ed021501b601a8b91221a0bcc11e927700124bdc08d8b7500da0fd2179d2a7006a0c64846823902220bcc1a892ed1b350d4622892ed24b2384a179cd951c6a02ec1758ed304560bcc42e4319a5da1d6a184c3ef23b60ace1d38b52853f0ebc101c419141d03ee1f7820300161704078819d053e0d4407d82b31aa24bec47c8d4b1ab21e0c78e836685670fbc2e0800b25f6352c9d3836306cd03ee0ce80f104060a7c1a883090566423408880fa85670fbc005891105650c26184836f01ca090c8468319022245da1b7c30909a610648d8936f12820f742cf8737047a218a184c3630612106426980fb11563f442728cbf2186341a1a8cf6b053d0bbe77582b38a420ebc44f429f840603c4804877f201206741f7800b1a8600d4695829f0472090c32682b31a3e4dec6a0429f87de002c6a182199a1e1dac11e92368407080c0788219053e0bba18cc0bb10ca3402177c29b23610a7e14f83191aae0654929812705dd0c661848d5b0f060e042728d05059f049c8a442199ed6080e10180f10432351469f92ed1a86065492981271a3e3e8467f421981e20b3c2ba8218859f0d44167824128e90b3e9328e7a840703c40ce836f0406086618c873924a60b3c10c8d452306350210cc3951d8e086218cc4c11cf5080e01a82031c721ce40ca92531b86049c6fa931d1afd080e1c383d7048246b400680090ad6106410190b120120c621c3ce7b1a860e1c6ec823928e9) (ReplayFast.packedGroup 6 0x49849ff8c0a8537525c60441e9988e31249c88c4a837308f4099808f077649dc006903d24a60ddc62081b906060f6c17081e905ea131427283f10bd20a6a17ac377030203443a480ef05ae0bd4335933085c30ddc2ee931507e20a6c262818101a203bc170914486a34a9c8aa9029037207a45ac82ef24c10c0e62290c318250856036818b01060c0c5e8803504290d1609b823f0d524cc47ab8a1929a5030611f84830d3e0304a4f4303806a31148668bec85df134c29b429b98c6430c60f4285805a009210ec4d323d20fd20f6cbf121862f9a0c5c08300da06740c59277001208f4099856b001a090c81e925306ee07b4620828506b60fbc177821c850b087492a8382843b483463341ed8012023c1de83ef03724bb40f4928905de4db413a8b750fe63bf42c0817683d330748618c608373306c8618c5e8317020c03681b903160fbc005924305122f941f0834507de002c5fb8f1d03d1062e0c5924306d1062e92183ef03161c3c5ed821d05360c0a0c5d2430316490c06b916107c23dac8c08c6083730fbc0ce806d010606e41a8800b03da0a245f283e1050a46dc128428587de0674036808303720d4400581ed05120a141f7819d00da020c0dc835109be002c5fb812f272a2fea1a8c1ed06a20da61448bf925da2fda1a8c13717b608fc05e829b07de0874181d18307e631a42688c7283db0fbc8ed92890a3a07b4289928906a23fac9768bf8837301b41f781b900164a2415283ef00160da20dcc06d03720a9418191db04a24bec15241b9810601b40ce81b907de476c0f6851c850b0a241428be528aa2fda181c28906062fe49b08bf6837306e45fc90cd18c106e68c181b887074bb4617435198de4c54638421597da3fac62441c580160a22092c9af17e5020e036819d024a020c0e282b1042a0d169068250842b0f4c82a845f02562d3c1f78023042909465f98feb18cd08561f7845f02562d3c10e800b042a0b0c8c18c72843b035c1a8421597e6301461480e101ad0716041812500da071410a8c1101764e843cc41d585d6075210ac06d024a020c0e28135211a45a410a8fa1076a306a10ac38718cd0716041806d038a0d9c1f7800b187e02ec53f8c10838b020c092806d07de06744a58be717e60bac22881c517ca04fc0ea8bf900162fdc1159257020507561ee824f068907165f38bf305d607145fb822b0b123de41269197236a4d345f641c597e60fbc00581d517f22e545fa414f9c221a740114083824a116426f814f0106052480984aa829f0494036819d029e45a43cc83d5061e1e243268c3f203630820a7c12500da0fbc1b38beb001630fc10a858281070494036819d010616640a7883b07aa04d4187864d04423cf433c93e30ec9053e0418feb024a01b40ce83fb1fd608ac8ed814f038907a67f38bfa838b16249be8284829f2f9c17584df029e2fe470b8ef3025e2fec2f484d913ad053e8ed8be50b1208ac5f382eb049e086a041c12500da020c8b483d5086a193498e8c2c81070494036808318362fdc0e2824d04f20a22041c14f03d20fbc005821504760fbc00584df08b2020c1148bf9262a2fec34e924504d9020e0058083043a2f920f4c1e904460fbc0058215029e1f34041821d97ce2fe41279368842b0f4c03b91db1e92483c13c815d06ca09443b4840a83d3252c5f4414fa55604545f3412580da04940a781e90f122c1c1f082152772420a10ac06d03d20494583814f042a30440728127029230842f789c305d20034044822128a50856036814f03d21e241f08c37024a085458341e9829e049403681e9043a03941d480e507061a244288387966a30a21c1d2cf18cd08761c18c5b182e317c22882eb0456162492c8111211a08740c28c2687070e0c4328386876b2cd46074387969a30620f4c14f024a01b40f480e5024e05242f789c3001a022c7ce880509ca1064358838707531d8c62f4387926a110c63841e980da04940a7838718be305c0f48c6105d608ac59a8c2704720aec42e41e980da04940a7838718be305c5558aa7022a08ac92c8b35278643ec2298455184e31742868503047207fc39291450e521ac463181e90d06254a1c3c1b10707202460d414f824a01b41528367029e0e0c1c3828917e60c3497c438780da0e0c1b3838717ee2d345f94387a48601b47f5855a87070e1c1b4c28907050d9e3a88bea829f01b409282a5029e0d9c20f8feb076a30221b3c06d024a0a9420f806d024a0a940a78feb06ce31bc944803508210d9e0368feb078d0a965f881d39fd6317a0a7c14f2266107c1dc8feb077d053e1448bf7029e2f9a092c06d024a065409381d3054a02ec61b93a518210a960ca8127054a316c1a4cfa1182d0a960ca812702220da20e9c125032a049c088806d03a630dc8308c1083a746b40049155032a049c088873907de002c03681d318c2305c6018c27049e088c9b441d3a35a00248aa8195024e044412083ef0016074c5bd844d183e498c60e41d3870213948a282712962074c0d3c261056e03bc0d3412580da0a941b3812506922fc21b3c2a506ce0ea45f88beb259e2fca1d4c14523ca490c1f7800b219a30dc6308c450aaa08a46138b69047631741d4854913250a961b383ef00160a941c3d1db08250da68b18b7a86cf1c9c5f88beb10122f9a1a8c01b17f50d2697d8bf2824b)) (q (ReplayFast.packedGroup 6 0x4dc1bb84df1eae05f406880e301da054c2208edf0582108c04b8272870f032c1ad806d1f1a01a45838419070e0e44a6681270776032614581230192246c05582910532043415391de87232024034828b02d21ff433c86851b4236b4272838108ba26f21c3c06902d2048c4328a450d0a359c2248def024e3bfc6f0435b80da3e340348b0701ea01846ec8d431f1a009c14583c31b320e140cf8e7b1cea184c1b1831d8eea38e2065c069160e32ac18e8cdf00d20a2c0b4812310ca1ff434280cb1932339c67a80e302921394826431d80d232ac583806900da03d46428af100c20a2c1e18c9902f2339c8128cc905e2067c67641798256137c6f5814901563b740bc431b80da03d403483192316321218cc02724ed0c3609b806906ee131426c847702fa060416a8cf502a60c6a176c069160e134c1fa83b114890b3e03680f500d20b3c6428f8d1a850b3e1f08069160e0bb466f8dd907e201a4262821509b239f41c082cf263a3662176c3e107e201b403482ed00d22c1c26c806900da3e3423b8cf507020a2c18a83c319310bb67c68caa80d33fac03441f18d8e3b7a04ec23d28cd01a6186806d00d2423411c82ed004e49dc04e81f1120901a618682ed00d2483403680270c2649dc05d8035166a3712186d20d05da01b403480f5061a01b401a8cc523424bac67442f18742082c095831d25022eac29e87ce85db01a4176806d004e013c7c6927705e20c641ad908d01ca04441c391771c1d0e1e5a687971f22365a1adc3dd00da009c93b8f8d06124e4c70743258462048c1aa4319a6860bc6036802724ee3e3405d82f11cda0c6407288651b3d0c66036802724ee02ec184cb3500050bc6036802724ee179c17880ba85db01a4176920d070d0bb603680f500d20c349cc830d1d523392164cd2905b60e920f0cedf04e5076611c81d880d3078403481c180da0b240d8c64d047242340fe802700ea49dc072809d2056017c0b88f64813b07f400b8fb90382146c3ae406980da078401380690c2649dc04e81b11a3646c20d8c93700da009c93b81b10c1d0a8601381490542036479c409d80da0784013927700d2184c04e80351bea2cd46e14069813a01a2165c2cb07e901a62908eeb2675017e1dd900500be01a4075817102de058c1358805097a421c0f542c980da193411c908d03fa009c02f83ef24ee07641d280430ad640ac802817102de058c0a093d504d60d9440242a1804e49dc75241e1813a0784036803501ea106444c83a10e95078603680f5013a0a8403680f518fe515466e418d8bf218142928510825f4144661409d80da137c02f809d008615ac0978e1705b60b241bb8f57026e03ac0768e9f02fa3b7ca318541009a078421384b9031a0c942eb42db8086017c01481fd10ee40fc9ea42c9825e01b404e91a109be3e34290839111d20d6c125899909b20c64458412f80da0274021856b00be137c7c6812f0742082ca0d92810a7a1f3c1b8815302fa3ddc09b836528f104be036812f03fa4f4c036809d008604bc81588770ad6137c7c6910505b60e5411582c902920bb425542db80da07f4014805f1f1a441422c838125420c549ea814104420b248c68cb8859346346778c83192e093c08a93688283062470e941d240504be03684df1f1a0c240018cef26b24c54097822119e23d5c09b83b4825f000c677814126b10276036805f09be3e34882845905b6385c7b1812f005207f41dc82c927a6039c147822103e609cc126825527aa3a7c43b817f005e04f41df809d18f10efe036805f03fa09cc12a8e9f0302044412683bf0bd24da464e43bf878e0efa0f9c28f03fa00a402f837d1fe209940f993d4878f1a0c781428f83fa00a402f926d16ea0a3a1dfcccd191232741ed8037015a045427843b985b6385c26f84591ec60fbc036805f025e00a41d28d2886334dec678412f85b61704036805f1f1a04bc01a85e70bd20c6466343b3856e206a16dc06d1f1a441401a8ccb0bba0b6a18dc137239e1a849478a1913e50c2626f854d0a424504184431589be4562184c06d1f1a32b42c38507262a4df465782210702504433c93eb0cf2327c4da831b053218dc4f742c984163fa41c0944909ca4fbc21b82550ca64f52097c06d08b23e3426f8e171ec60c5418483b9041604bc16483771eae4a3413942c980da137c7c6850f077e168c2d483b305920f1c7f388b0878f0a2c34183c319390efe1188efa877323a42a9430980da3e342e09105000631dc1f08fe706110c568a0806d1f1a441463b8ca107c248741f88423062a136465743b5a39e1a849f4439184960e4211ac377046a10dc1da869b1da90ed61c88377046a13947e3435186a2000a1d4c4d308c50e461c086c509ca1cea1c3cce70bce33921c1c69d09d612221b4c38511610d6e1158efa86a3383c98e8d968607030427742f59b0a442c6e442ef849e31d2170cc751ff6322a14dc6471e0908761c884ba84330e4483b421589a611820dcc7bf19bd062e0748b66810743345fc406d810601b40ce818b037208520f4c533228906e611e8133011e0ef41dd927700120034121903d24a60ddc1a881b916b20bbc0f482e105360fc42f391ef043204241ad813d18ca04e462e421996b208741fc90250431087662d916304390b865ac8c45188e3124224821c83d30bbc5ac81e90536) (q (ReplayFast.packedGroup 6 0x328c11893c280d331fc0978cdc80c30c24731403d804631f466990511981008e01180c10a9a247c0364023807a008c1f78069001601b40b090c9190d00f603680f5007a12b4060403d82c200f403080c1004601a403683ef219231fc00d930d033e322463c8c77289201be2c5818504464d8a01ec06107be0304011806900da432463f819f0196178c01e8c8880c3030401180690b32018403690c9069e01a41e980c1004601b4864806f18ee4c3463c8329012d0306060811907de01a4005802302c2354a08cc1610182008c1f780690016065c6a2811900da41ac68b81fd0476451425181210595065e01180c107de01a4005811900da06e40e081fd0476065c8a28d4d094647da0e0c3ef004601a40058d170382356c1618d4d17b6486469341b987de01b403480230182002c58d859900c206e401481fd04762c847f8926c8373030408c81b903830fbc03483d3001613ac34e8345249a4c3c0cc41b98182008c1f780690016128ca26416181ea01b208cc06d01ea030401183ef00d2002c643806d219201a2066d32715a9032e01180cc818301b403490c90046460c3d240358c921ae446c402382c21d9c01a802300d2030411d806d03fa032c1f083ef001646c48a292cd1cfd008e03480c102c2024c2cc806107de094c0cb8022806b0fbc034800b00da0304014823b270e0f840658161006a04640fe8e47074a094c8c5912112b905860b080c107de01a4005855f00d9058606080690e72032c1f780690016058467084d3018208ec03681fd19de0f848a283f719ed05860b08069018208ec03681fd01960fbc0059145032e124419e416180d2032c1f7800b0571032e0658160832f01b40218197205505867b58160833f01a439c806d07de002c2af823b03fa11b48a283a9067505860b0806d037201a4864874d00da010c060902b033e065e075856b032d058603681b9008605820dcc069018208ec03690c903fa00d404983ef198645140378281199a0abc1d2927c833f01a4060873900da010c0b0941b07de002c193419780da40ac034823b03fa00a42cc806110ee2f6c8738141003e007474f837102a609ac0f593c482c301b4060902b00d208ec0fe809307de002c137827506e6171208cc03507de01a400582fe81c3063c01240c18182024c8c584ad01c205841f783e1012601a42cc80610016035c2f5807d022201fc1f98221098a04640b4c381228a4fbc3ca4161812635ca070c161012601a406b825317a203820b0c3ef00d2002c129849881bf4cc439681a88197024c2c140c1a31601b403483ef2192002c0658161085e030498680df19c233a494d8cbc81bf01b41f78069261a006c06f836900da082c034930d219251248a2824d044205a4905907482d30e1406fc06d00d24c34864842f194a329c94d8c9e818301b403483ef219210bc0058491090a0e040b48cad19d233bc2858449030a2dec2398111018232f406f819682d30fbc034800b090a17842c7416187de01a4065801b00da43240058161033e33dc03683ef00d24c3400d88b1070a05a20cfc06907a60fbc036800b07025124275869d0c9e1c741b286d70c1a19bc20e838282d301b4034930d219216640308acd037232bc09588ce82c301a41e980cb00da0fbc864800b092213ac079869d249a05846748cbd099a0c2a0b0c5e119ca32e47d08c96819701b403483ef2192002c2cc80cb038232b46708af315ee134c0c2816119de4c3465e80df02d2048c23a94910d0e1a1433e844b0a0a17b20b0c06d00d20fbc864800b0bd633dc1c084e5033e058465e41c180da01a406580930bc2178c0e081d5261a0da401ec3ef00da082c034930d0bc2178c0e090c9001651248a294b104420a4401e841910e107562f185e107de01b403490c907c2002c2428cf10b160e0427283b7070a113465c82d5192d07061f7806d00d243240058ca5195e000c269838109ca512498694b1193e1064148816913da0c5c4de40cb80da01a41f790c900160f4c5ed8329019617842f181c100d20fbc0368bdb2192002c1c28ffb072a08843cf40978446025a0e0c06907a601b41948bdb219216640308caf193e322c00184ff0f3e0bac12781110442085a0dccca7193e07546454161a93e1a7c3ce8bc881974cfc6564097807a4c74170406980da03d4144809700d24f5c0364069812e032c0348b0701ca01b432683d5211a0444034804f038208540b08865148a11243c2416180da03d40348d431b323e4473740cb80d22c1c04b80cb00d2025c0b081b91992337c269806d01ea32140fe819102d2048c432917708321a1464c8ce719ea052478e8493070213944a68cf313da258c1a585e10a62079a0b0c06919be134c03680f51e763212065c069160e032c0b081b980da01a457881fd0052184c67685e119e63fa416d416180d213f2065c06900da03d464283e123ee339c1f884d919ea0e0418a8c99015a045406280e3087240ac90e80431991025e03680cb06320c6c03680f500d232ac0dc830d012d032e0b080cb06b6134c1c3416185da0b3a065c06d01ea01a464283e12362032c1674097830a05841bb806900da03d46428af100c2025c18a82f119ce4094664416180d233b40798246812f01a403680f5190a2bc40308c99015a001c01780371992025c0b0831f19ea46842f58cec812f) (ReplayFast.packedGroup 6 0xd2218ed2db108e031c1c7831d018e3ed442383950b0e0fb407483b7078640942288d7f024e0f821e1c3c307c31cd481743c38222049c7d38d94872b370c8128dd4871f316c8128c44869337d47d08d7e8327183c9ba8d608063316c1a48c36800f054c0038659043602bc0f380310676494c0ca8085024e1032057c0e9015d00c632c821b01d200c42e081e70a1e015c0f183e1064e176c2a9400782a61064003833b21921ce49298241074e079c04282231321001e116803707da0f0c10d80e926fe4b9c1c78eb90a5e001c057c24301ca02147f782c2800f078c1ca85c103ce143c1f0832727e250540c9867b0cfe02bc00343e1870245141398221049a0f821e1c22d06320214812832103620a84011c02307860b0a206d10b05850fee034803d07f60cf41ce93df20ca338c66f84190817176c50943fb80d231fc1fd8bf119860cf49738cdb09c6100649d824f14750fee034803d067a0e8c5a940c7873a4742036c2310516031a034c03d00d201b48cd83fb22d20f5409a8f8b02c220ec11080e70b0e42242878679268e3cf406d84eb056210021fdd00907f5100609a8381156e4cda1fdd16906b6161c1f6813507aa20ec7c583fb044207ac2878679076e4d1c22390fd042d0fee09a83d510763e2c110908903d501b68cd806c87f34b9c65841b7a49a45bc351841d081e1f72011c023036d0fde011866687eb008c4d542078046081a1f9c0231f750fc601188fe87df008ca5d43e180464cd21efc02315450f760118e6887b7008c55243c780462c9a1dfc02317510ee60118b9e810b008c04243b580462b621d4c02319ad0e860118cd4872b008c5ce439180462fba1c3c02319210e0e0118cd886ff008c5d9437380462e8a1b4c0231cc50d6e0118c5486a3008c6e8434f804638ba1a5c0231cb90cf60118cce8677008c72a432780463962190c0231ca10c7e0118cd08637008c73043178046314218ac0231cbd0c360118c568617008c72b4309804639aa17fc0231b190bc60118cfc85db008c6c742e180463642167c0231abd0b2e0118d8a8587008c6c442b98046364a146c023182909b60118d7c84d7008c62942538046310a123c023198108b60118e288437008c62742178046316210ac0231b9907ae0118c2483cf008c6e541d58046328a0e1c0231ba507060118b428373008c66941af80462b720cfc0231a75065e0118d3482f3008c69b4161804634320a9c0231a6504fe0118b088233008c60040fd804631f2073c0231a71036e0118d3c812f2fb48128bf280db008c63e803d045a01a620080231f1a2b7463e8ad907da01b41d08dcf05e201cc6518c9101c602b40348cd50b0e29dc6688fef018a137c042811125020ddc0be853d02a61f3a036c0231f1a3304105806d1946469466a902519a2137c04b8377026e50c4559817c812f008c2c38f8d010a039c127822b0d1e086a036c0231f1a01a480d8cd480d3008c7c68ad9261a021414580690786006c6488cd9025613fa034c02305160f0c0bc8c90807b01b401e8069027e025a04dd00918b9025e63f900917e101a6036803d00d20f4491a94cd0266025c7da8350812f00f4034806d21923ed474e8221246a04cc1e894cd27861e2a034c06d007a01a41cf8b5280d301a4036d19b007901868288ca0807b03f4030803d004631f41168023012e31f4036823b15b2170408c802903fa33448a28cd9040e0c4c12786b910d24b1446c406d804608b40118cd319aa17642c383ed15b2010c0fe902b01c64f0c28383b700da08843b7826f049a16842e4809b09ba0d4c25084450c9218ea04bc02318fa334c65180971d8e2fba04bc02318fa05841f68ad90b82010c08c8cd1049e025c06d8c910136117c93a813d169e4714216934119b2081c00690af0d72401445a8be1051905860118cd319aa17640d7413f9f6a17049898161027e39d462e8e790006161c2ed8eeb0b4608840288111205d05867da8195260a09040b9827506fe09c209fcfb5083214847da813f01d205846ec8e7d0a16192447b8ed7149d05862ec81418a0e293209fcfb5184e317c9e18221046240bc0998c36825f0f449604103873e36fc75189fe81fb008c6678e531a6603f439c90c91b963b1c62740fd8046394c72a85072786504407e8c4f053e03a429080e5048636247f7808481fb008c11083191c4e0214093832107863622030d169004620ec11080611a724f0c69b406180463da4015903d010a03f4011806081fb008c41d82211ed200ac9e183851ba1036e228813f004602b407e8103022a0ba406d80848233008c56e804307a631f42e0845909be2f6c0428329192204541c28ca3005207f411d902b04da03041899279040e3cf43dc80cb8022070a060cbdb03fa08ec815816f02c6050474f826b06ca4f1204bc023022204ac7c88c9080db008c66a8cd30a0e17642c383ed15ae2b6c1db94110cc201b426f84eb19a23364103844f0cfe158c295874480db008c66a858707da334c1db84472786088403685d915ba025c6688a77192249d45d58edf04de09347569001093e125c66c8d210881025e011806d19aa334c28394110cf212342c383ed076e19842ec8ad715b6093c75685c70d6e14ac89f93c51df2052430c845b192101b60118043022204ac09b8c91010a02b40368fbf205501b60118cd519a6))))) (q (q (q (ReplayFast.packedGroup 6 0x7640d88239211a07f41d280430ad6017a001c0030126003c7f683a31f1a106401382f91976138c8de807b000e4b1c98989690d62022458382f520a20e62044ceeb1349000e0448093001e009c93b8085219201ec00380030c260a841f882d5055e015c167400380060c941b440898126003c0139277010a4324049807b000e0ae4044822106910ae609382b905ab219417642b98a9a3bac2ec8a6681f3089c07c415982b20dd2157c23106a90aa6014831282730f8c09c424f878a30aa10fc3c314c908461e186de836b0aa40da41ef878648420f0c3c3231105ae1e190d081f7119c92040a5814a002a068c92f0015032e1e186a681834c1400540639d46002a010c46d0041007603182892012086c5ed83e0801f00c4256803d0062003c031846d0b8207f420c801d008640ac07180d7051208ec8a2827d0f0640cc86982b904523104042401d83fa00a406b83a516420a244ac8041047645142a483131422156450a400f833a00c401e8063005207f400780430ad6035c144823b228a0c4c00e8419064e177c3248a52803b08ec0149005205607f422c84df07a62f6c06090e71e7a49e400e80ca801f07f401480d7074a0a247cb800f0476439c5ed90510459015e1f6906e806300f410f805701a200c42718cb681a3015c00380d109c64b1c0b5814908ca3fcc25f842b05ba04440948f9d021e02ac8a380fb075a2faa0b5d2c709c6001c1f682d5000e11b420c816a834f50dc38581ef034d05ae2c383ed076e113464b85070bb250442378a4881a3001c23685c1075e0e441278419042203444d14057800e015c00383ed03fe05ac27192c712764f4c06c81e1055e0b569488c98855f001c9db82ef147503661dd81491fe60364402416ba3fa139c1c84057855e138c1d583ed0b824b1c9ef816b00ae162c8289031191d0abe12390510371087e003803d043e506c6df804307da06e40fe902b01c6162c8188387055e0e8411d91450706081c26a8444855f17649e185a5044202148698c40843f067401e85c1043e081488d8246843f001c157821e83c3078466442afa58e138c1578401198d0abe1f690511992161c28385d92062299c64783eb1961087e014846d0b8206bc1d28247037234a429682b50a92106450841ed8cc61aaa0d3d4b1034d05a6276816883c332c49a28c8e82d70524232816a81a352c41d980ee810f11a4043406587da41b201ec21f00ca00f425690cd01a106b634083070a124b2c53640d185120a1c8058419000637742ef88ae80e701ac0f04063a58e0a22030c71f1ee21c8202bccc719da4edc64b403d80ca087c0038061007a4b1c031807300ae41942c74057935e47f49638bf301d2015c0f1873525ea451405d8ceb0d0a048c749407388320f3c9638061260a13b40398ec70b822fec3f885df0d723c8c0d640739d8e2fca031c21f007a0f3c9638065000e4b0420c806316c20cac1574063a5821704031807301a2177c35c880b035b02dc52b40d1a04a3332039c4c709da22aa031d051198900f6032821f000e01840ce803d00e610641a28063073a32dc9ef93f901a22fdc67a8ce70422126c0ba8a130dee2792068c587035a4b7c675406380c62fdc66492e719ce138c5808b7f08463fcc64c4063883201841f6806303da034418e85db0d0229544f5850f149903462c384e301a240c41928c9d116232fc16a41ed812e2fec27180d18bb6135452440638b0e0fb42e084ed070207b41c2806320e63312031d2e7076e40c41928447192a02ec03181292166060406893c8870b0e0427693ef127603541dd92a10a664d3c13940d981b240ea0f6c09703da0c9416a8366868b0fb46768587064a0edc65c903108920ddc64b8ce502522ee218ecbd7199906b62ed868114263f6c51a416b9fe60c7425f407388320d141d18a0b0416491c203940300e627a40d6817502d603ac076904702123c44509892713ca285c3758670868b148447488ac807b001c030803d08320d147638bf6868b153429085090bb2293201ec54d000e0184828803d02830e7c4ff406180c24b1c6538141000641948128ca0828301849638ca7098e11242e09305083213b423a8a45195e48540888c9f0bbe295c11f896080c30184655814100060d141ce93df0832102c657434597d2161c1f68ca125ce329c271903119164ebc7f94141995615342ec84190a420502030ccab00c2000c5ef8a0b0442508c65740618a9a040c030421f80ca087c84990cd03cd087e00381d507da093c2c58385135e061410f9031010a0c7c1748669070d0b7e042914f051901a67f5835a80cb019423684ad00d1019603282df08da424c03442dfa3360e3a032c46d00d2402c236806900ca0b7c5e8828880cb01941f784e9068a0a221f7c2cf05122f6c86a821485bf117c09583e109d20f34a09916f175618bc144841d0c22263c29182de80cb000c1f08b3305124b1ca028fb320a201921f0c08507de3eca1e1c3cf00150e3e80481ea86934f0c1c28350840b07fc0148dbf24de0e8c30f8205080e0104270831128de19445c3403597e62fd42e087d1050200d45fd41e583ca3eb218ed1150e6503ee5fa85d917ed00f680d8cc88063429c1c84007807a01a41fd8007018e211c96d80311a56300c9738d3e80634b6c4238fb5018e0c742cc9253032a049c01880fb25ce) (ReplayFast.packedGroup 6 0x466c290893b077a01ac2e88529092632846638cc3017a3332059c01f00ba466c0ce80ab016606946628ca7034e3392059cca51986069ca5b405d966646840a04029953e00a402e8bf680e7282c063405d803e466c0fe8dbf19be4f4c6648b07204a21946738c9909c6036449d403f873a042ca2b93df077a509a01bc01f23360a945fa8507144e0cac1288bfb09c64fe449d86c507560eec1de821c8053007c8cd8419006e00a4152836710ca1a245a68be71166094478e86b08053007c8cd84191132099c0ce81fd1b7e0e8c7f4805d0052038c8158ff1007e09cc039824d1f1224ec753814f035900a600f81fd11320e8c02e8dbf233620dc01480b281570e8c19b405d8c8617e4302863f15622bb2014c19d03fa3fa40148d2901da03ac74f805d28c606240129043015606b409180c48167466c049917d196a32c413e90251162031c05d4037833a007c8cd8377046e3aec9368271151e0a94a318589144e0354128401fa0122a7c1d0839103aa0f6419e83b5035e0b240dc820b2342091c7f483e7006e40941c68493063e108c2948589210640c4223838700f2052430e859509864c8c2e5800d002a007c059877083ab0e441d081af06aa06e410591a1048e3fa41f38037204a0e3418f842309be3f847f9813d070e47e407c824d03aa07cc823435587420e44164c507059207541a4d349044e44e459a824d03c602141bb8272859315341da81af005207f47f482c88083162428782270d02169a008c0790082004210cc3bd04310d162c4832b8d0217942d0432780f2117c1e5421d843a173a18ec58d05f215c412281e0862718b427a8522862315a40314307848240ba17cc71304fe461a17ac94904ca44aa177c39d284d0b5600583cf0b1a150c2b885b48597000c2be42a1854202ea15ed0251c7509be001826f19d10ae61e683bb0d8a138483b88051f260374824421989c2086420342a1a04a37d210cc6c509c23e1c2e783bb0431042e1ce853928ae41fc08584068537000c804830c84df40946654261a0120d6a10acb350429081e11586830b4d06c659a81e6835b32d466e8cdf19c61ac415485e50c921a0c53841a78b12141c11381850a9e168a0a7ccc514b23332085c3bd2841031e36284e11f0e201420383bb077a2b4c83b839f0b9e037458a40bd8bca06b2020c46708d249ac8b8400380064334020403da73e0a3201acb7f0595000e8538002800b088c4bc4003800a000c04985c1017a0f3c01e8fb5047601940078287006900f602080050006024c01e90c924a60654088812722c641f41e440bd808211b400280030126170405e803d063e0e4411d84c703fa157c8a28207055213bc20c8a4a817b432492982a080cb0f3c4cf404180ca0014049800700f600f411d80410006170405e83cf2336469420c82870fa240246318c5d0d72177c52b40bd808202f4804821a817b0014049800700f600f4020819d0006053c1d780d70b8208ec2cc807d0222047c05e808505020ddc3548961114a223c45388a90c960a6a032c041000601948cd90a718b501960018041214e0c5a020c5c1000a024c003807b007a024c007c23b03fa49b49e9826f06fa0dc40fe823b005206c48734005801e00147da8093000a01ec00389af00ca0104049800500f6001c00783d10006319c6f08b7f1b42049c39a808e80cb024c002807b000e161c96f8005001e3ed40078005012601ec003846d0832019404ec3d1018e4c4c7c080898a4211b40444065800601042c3800f000a024c03d800708da10641e883ed00ca32ec093800d011e08f405d83b7088e37cc49a40658b0e0fb4085850f00ca11348b182bd1d72437419281e31b4a027405d40418126001403d8007001e0f440018027246a533417c811100822c1c84788651b41010691a8111211e02ec15791c1089a3ed46b14005953e01040028003135e339a020c093153e001a002c58701263fac00392df012600f40d38feb000e0104001825103fe4f4c05d8e210246451c4858005228a0e04110911f04e5069e0498feb000e01042c3803d001e000c1f685c1076e112467285070bb243742d08ceb0d12069c05d40418b0e024c01e800f000617046df8feb0082001c96f8cc520a23392118c133041b08f481741a7846e13b40d3404183fa36fc0148a0b0746187c9378f97008251bc188400f801e0834015809300f6001c00180e5211a49dc1fa8111010a470483e834a841b024c007807b000e000c10689af06950836049807b000e000c2c3820d010a04cc11e92df24aa0852106c5870d12015c106821480af143c11885a6801f024c0018289001d00760348390801f0c7c00383a10892161ca12400380ae4b1c007805724a6024c007807b000e015c0018085054200740a4846504c1007604283f105e61ce4145801c8543021439c819503d6049c885828c80af003c423805681131ac404440578126003c03d80070006015c1ad82a1010a0ddc93b800d1882430c17642a190ca075c17680ab0ef5015e804805684c3049c08480ab03af048c8a341b183ae098202bc093001e01ec00380030362021493b800d1882015c14641b18126003c03d800700060c9402b81eb01ca0a32018c4e302921194093927505b900765bf82ce801f024c0018031219a0072001c093001e000c7da805f8486009c03a864d01ca)) (q (ReplayFast.packedGroup 6 0x18c00583cf0b1a15b42b9845710561c142da401f801a018c0118031001a004c00f803f018205cc006801f0046004c018803f08da002c1e7858d009a10f42da404d80160f3c2c685690aee093c13a83cb047e076a01fc00b0b1a11b420c83cf007e0dac14e81c900f21ecc338881310161bbc407403f80160f3c88e858d009a00fc03985b4807f461c04c803e80e7002c1e7858d0ad215dc127882b04ea0f2c8c3823f0fce034a026c00b0b1a0bbc20c83cf0b32013429d91ed0b6a461c4968923126624c41a381ce809b208c127882b0796461c3de87ab0f720db43d74031801a44ac01880d104ca0034005858d002600c400f80d10442008c177855d1bee40cc66640318026003418884568027003400583cf0b1a007c2368023002600c402685b500e6461c15a80d11056151c2fe8f0c80e7003400f8023002600c400583cf0b1a11b402685b501a2422c11f834c809b002c1e7858d0ae20c74389827f05f206440e481e1037a06cc026403f856e0a9c0554031801a008c009801f08da002c81a803100e6199436987f3047600fa039c00d003e11b401180130062002c81a83cf0806163489585cf072601cc068816b047e098c0169111016611b420c81c708e2210a039c00b079e14fc0ce84190b1a47bc2d8862d0626084c0088073102e04ec35a87b30cc501ce2c691ef042201ca018c00b206a0f3c201858d03c216d40f7823f005a17cc85d803f01ee0bd436981a915a6173c06988b109ee0e4c0598186803f003400583cf0b1a007c011803105de447485b9009188900c600680230026024400f800b0b1a00c481a809b007e025c8c3912b0b9e0c4c0688263038d02ce09d807907960414012409780160f3c2c681e10b6a08fc2f982f50da606a406981f48063163416a857101a208fc018402380460032048c00d00160f3c2c69039003e003401181ef002602442c6800b23de0f3c11d816b033a1fcc40b8011230e198c09d86b50f821edc3dc86e303e90246006801f0832008c0f786930b1a091406882f9042647bc352851500e502362c685cf105617d2039d3d3033a3aec3f981ab1506185c75080b508521052026c07902760aec35a87bd0f6e1eac3dc87a909521bbc1634031869a422c58c918680470a1c005401f801a466c005400d8062007c1e8893b009a00c400f83d11f12008c20284c5001a08c4039939f1b4101ce3fe8b06801b0f4420284c508da10647c1800d160e4a6c743404d809a00c400f83d11f12008c8cd84191cfa37647378185001a366405690251c7204bc8508c5e801b0f4420280751976049c7c180b3001a1ac40df81c9131a05b4083404d80623ed400f403180460984011801f00620cec20c804d00be0d440139277010a2194176812708ca0322026c02300620cec00f834b098e40949cf834f009a0bb2018c01f00463e3413040238046007c1e88f89006211b420c80730d6227d44594073803e08c40114031803e008c039823123360f440188f8923a224ec046839d072a2cd4150408d8aa20244097808c81231ac4150852101221a0c20c8eeb14a102360468763166a064a018c0730046007c1e88f8900ea32ec09394cd001a023c01882211f060cd435891d1080a025c1ce82a1016606fc0e48621020e093c0b6856d03520242059c3d1299a049c15b82a706e2051c055c0ef02ed025e19a86b1011a00fc0df81c9020e05b420c898d01232cd46ee408d916240347074073803e3ed4011d009004500f6048830e8047007c01e808d00e602140ce830f012e0d8c01183f1055e21941674097810a06c404286891dd616242a885a680e740f418c8133047a01ac039821b083207ac1468117044e244a046c02b0472090c7b4849d010900de09a903d211a021410a8037008501ce093819d047a0ddc3f98275011e0eec1de927523de14ca035c24300d500f6804803c80d71484775829e80872cd4167403d803e01ac0398043011a0c5c10d84c7007902361058319010a3fa404b83f501560ef48f7808d169a0852055c319010a1a241c48182812f0c6404283b90362023611c828e808701cc0358097003e0c6404681d900860e92046c01f0632021404683f50155010e021856b047207f452d82da81571a247758479023a0d24167408d803e0c640428321006e0b0a039c06b003e023405983bb015602f40398316817b049c1058319004e03940c68085017a13bc7a186b1118606c205ec20b1fd249d4446838128920954a3181f90ca600540868df30b8502ae00f812700d602cc1dd9275111a0ef404683a5012e0c6401380e50a4202ac2778f431dd62882055c38104d234a412c80aa8167049c0c18096811b007c0358097009b049ca66907b004e010c1dd83bd0ad6401493a9463015613bc5d582c10a82013404685d710460772055d04303e2174a04bc317034a086a035c01f1f1a01ac18b4073a04a094a035c01f1f1a0ac4146903d006e021202ec5ff283100fe7768fe8806f02b408a8f34805324ec1de84e3080e0e0401482350572086420240298702046c2b68436803f402454f802900ba007c5fb8be9006e2fb48fe809707ce138c1c684231fe603e45f34037803e00fc014805d17ee162401b405d953e0174577801f233602ac0818cc9204a124c673852912760ef449d806b0ba1017600f80b3248e007c059807300ba) (q (ReplayFast.packedGroup 6 0x3660018d1081ab000c0a940d380062a42064c0031621031e0018b0c818b000c09f40c18006046205ec003157d02d600180fc8167000c56040af8006039a055c00301b5027607a801280eb000c23685c100c5004e001801302c201d407e8f8d063203940a9808510ca0bc203ac3e1095a000c03a815300c6002c82580e680eb000c0098161046e07f403a914501b501d6001801302c21b641548289000604dc0098161046e0ddc00586a917b6120c0d44013800601d406d801301ce002c04d809d06ee08fc98686a9026e2f6c4b080de813b000c00980e7010a000c864921901f9004e00180db013a0214287801280eb000c0558f8d01fa01d47f580e68157000c0a9809b01ce02ac19280848157000c04d80e7013b0c647f580fc80eb0e040c8809b09d62f4434e80850e3a1c847ce82970ac9007604d835b043600740018119254e0a349a2939f010a131403a409b8006002c031400f8006025c07a81530b82026463f891f051240d4695852d001e1eb428591071a7e51c46a385df1695003e07a800e8133000c07a81531f6a4324557876b1a85025e04c8bf10436025c98281d28133025c7e1821a812f025c62f8587043602642ed84ed18c5026610d8feb17e23ed49d58c26812f000c601821b012e2fc418391ad0012433a04bc0990006316c601821b079e025c62281cd013623cc613930700060c8c601409b8006025c6228425180606d42e087970a9214b445c40998132000c2c58c0304360f3c04b81b515522ab44798c27030a089483490c5049a0ba405392a521f2305c3fb914f186d026610d8ea30756025e001821b180606d403b85c100923b4c04b8c5f260a0f3c832809912d6316a04cc0031806162c02491b9221e305a04bc0031806086c8cb824d1fd64d245f88fb50f59024e8f99340812318442fe851502f5023e0f6866328f50226939829105a609d203cc507282101d6099837726ca05f2039c44d022e11e2036c12723961dea031c06300d600d40a9925301ce01b418c811880db08f45bf82f1025a4954072816080c701ac01a808502a6048c03180e7055e058443280e505e1018e8648063023101ae01a8153219a03f201ac0f5006a086c035806d045a00cc95380af0586419c0f3406da48601ac1619197049a03d410d91db015e0c840f393491f420cec929808480d701b4035822d01ea086c04192e7064101b6921806b81ea086c19e818b058500d601a806b01ea0aca035ced3027a012497b932700da03d4953915502961064039807501ea3b4c09e92a700e6067451e83f100d608f45ba407587ea06748e0808500d608f409981e9033501ce8df82ec80db03d420c806d074e09044c891ad00121ce4953925325ee021477989cf04460bac167406d8832490c769813d01ea01b48df828c80db46b400492f71da64c9c1eb8241011e067407a816502c6052c97f9476806b03d401a806d00ea490c0948fcd011201e40908fe300e501d607a8075024202447f1835a812304845bf8fe305d901e6825835a80db01e4921808301ea02241fb9193010900d60488377006a0514094808300d900d604880f500ea08fc1bb819d01ea00d413c91db22aa057412b802f01260c341ed825325fe425c135409384f2095c0ae91db06ee024c86182e0812708fc1bb819d16fe0f1c13692ff21360bfa01ac12101ea00d48478316806b423c01a409181ea021403c924301063ec4044c39100be091a041c27922aa095c00a815880f3021407a8fb100eb0e445bf838680e70d2c973834e80db0c0c0be406389ce00040eb405fa5ce0c7a028c0770ec100fe028807e806301248ed91971da6410425b859a8047034418981e0802716241034003a012000a006c6790351000e00680030062008c0418013001a000c9298c3f032a049c4328c1c8047008c009800d258e40d486490cd04dd00de27486a9048a534409b93bd282646442bc40318046004c0068003258e00c46308e71206a0af2018d19b004700c4001800d002643241d490cd001a000c00990c907520c2c0118067006e0c541858bdb010a43248c983a8806f003400182e10026432486a83a88047004c1e98329001a000c009845f02562d3c00d83088027008c009800d000600dc1ee8e7b07a23ed41188ded160e048c14582f318de533498e8daa806f008c20c803700260034001803f1f6a08c4026805f26261ac202fc2311f6a0f44006800301d2017c287806d1c2602746fe893b1879017e3078ddb10ca24d40938d68809b31846178325187d00fe185830d16fe0b8409380e5007e4d7c0e1403f8616021419281c2806f008c20c80130632009c0068003006e0f447da92db19761d6c775852101121b642768a471276131c3c18da2806f0c2c0428325169a070c02f83148063003414d4023801a000c011919b07b9008e009813507aa01d4006802309be2c0c6b2862f083a183430885970c45008e00982b1233600da009ca9f004600c4009800d0006332c0068003204a33a449d83bb249d008e54f80130062008c00682ca80470e7c2034013801a000c00984e30006003400984ed09d2003400180930512008a018c003001a004a011cce119e633a452c8cf680270f747f583a8801b0034009801f803e002c929919b262601d41e78663102e0904068401f84820782009c00d00164b1c0068013003e) (ReplayFast.packedGroup 6 0x13940a8817d02ba2d9414391db086218342ff8721228a0ce4359404782a213949cb80770152011c8ed8b6522aa47940ae8279002a002446d8ee902fa3df489880f108424c4c9e980830275011e02880471df202a2028c0470152476c5c2815109ca4e5c300924a808f02a40a884e5272e44cc8aa8015001201240238045000610c422c84fb0bfe1834308861525423ba40288a8322a245d42cb82d703d23fdc24381df0a3d02a62728151097a0eec8b99133080a000a04dc0db022e1ae40e34079800a2c1c09181c2807f02246f2807918d6041418d919b1ce61e0c6d292a719d6048401f4089863604140448fb519d6456c9218da4811301e463591291c8901e607a810480eb0f148dc8145002a029c087835d264501ce04e821680e3057c995406d800a058a02ac6d102be155a013c005004e042a029c09d062d013e6738bf725ce3322025d1690135010696182fb06be02a200fd17b0aae1b5a003c00f18c1001600f8005000e1ce407340078322001c020800524a6049c0d6827705220a640d282a70bf60bac17d8882800f0014183800680830014020925303590106002873901ce0a2c1209380800f002c096400580720c1c7da824100f6494c044883b258e049c20c8007007600140cd8db901b100ee05d8db9035500161458004804f009c01cc075006500ae7da8178804f009c01983d1197601b40158231007205ec5a680d880730c946db4027806600e49a28033004e08c45bf818280733ed4118819b064a06aa019c07b000d009e01982210026013c2c38039001e009c01d85a30bb2169c34492db025100ee5578012804f004c0198599004e0e8c11c81d4804f004c7f68039009e003c0099235022204bc0138587197600ec847811c80770f948479031032d00e603d846d000d00ce74e8012805300a40bb803903160f9403881b10082053c01d80b5009602f4270805302ca08140b18033276e01541c64053805205dc01c818b07ca01040a7858700761764296909b2786171c0b18221049a4c6a025c02902ee00e40c580ff0082053c03881b102c21a0401481770bb600e40c585870076012c0b180eb03fe4dac11085a1250a14042948b6f0c11012e05a8029007608140754039809602d4020814f02ca141c01481770b0e01c40d8832b02c201cc0a484e100f21a240ca93c3044219e401c83790e421cb41b0404b80a6012c0b14053a83600ea025c04b084602d41ce805327be0582029c071036213549b8404b816a0e74014817700e206c4020814f007602cc0ac8397002a012c02981610bb61a04039814909aa4dac2398221089a505423d81a70a0204444e18fb902b6072a029c053017b0524039c071036200a44d7817680a702d45ea8163073a0e5c01780b302b213841ff83bb09761b24750865300a6038c47340398082053c03881b10cf21a2438e8379032900a605a8041029e01c40d8807300520584340803903160e742038071036202d426284e3143a052201cc0b500e206c401c84e3017900e6020814f00e206c401481610d0202d403981f10746058c01c84d5029211cc1d8844d00aa46ca075c16500e206c4020814f02c2141c1a2407382ca01040a780730052058432485e50a0e3b8c9778a4c8053010401480b480e701040a7858902ca01c40d880b50a020cac0b0802980e600a40a4407380e206c4020814f007602cc05a908f169a04440ca823702d1010603881b1007602cc0ac804102ee07bc11d816b0cf2004403981a6808302d498280b500e206c427189af029100ee01d818b016a01040bb80eb029e4b1c07fc1490072001a075c04102ee03ac01d818b016a001c01c8b890292059427193dd02c64edc580805580aa069a020c0eb0076062c07f814f016a466c0d88039029200a4020816081ff02d48cd81b1258e02f601c8148807702d401d839d1d4602d401d839d00e206c40a780bd02c21a0420384e30936052205ec0b500760e749ef403b8076058c05e80b5079e05949828f89098a058432480e9088902f601d816301d6059428580ff029d01c68cd80b4807703ac01d81650a1602d41cf90350a42283c20183cd083100ee05a839f250214e40bb93dd041601c40ba827515a209ca01cc0bd03a6000621283e3098e11247fc838b0272129421f844108e6000401c803b06a6197c30d82d125d2102415184f30bed07c620380b483d301dc31c406384b640a40538d13008a055c4c440038006018a035c00300d5077600185f083b7000c3da41d980061e220ebc0030f210756001891083a7000c56141cf800630220e3c0031815070e0018d42837b000c67f41b3800634ba0d8c00318fd06b60018d268357000c67d41a7800631d20d2c0031a09067e00182f08337000c67c4197800634020cac00318f1064e0018d1e8317000c63d4189800634aa0c3c0031805060e0018bfe82f7000c684417980062ff20bbc003190d05960018c8282c7000c5f24161800632220acc0031589054e0018d40829f000c6424149800632020a3c0031a9905060018d5a827f000c6a2412d8006067a094c0031a4504760018d2c8237000c0cb41198006352208bc003180904360018d3e8217000c6a541058006353a081c0031a6103f60018d5681f3000c0bc40f78006301a076c00302c103ae0018c7681cf000c68b40df8006343a06dc0031819)))) (q (q (ReplayFast.packedGroup 6 0x3b4009800d00160c9405740518026003400580af010a08ac8469033005100f600b811b002600340058a59015d00de0d487e7039100be090811f0325003e007813e804f08ec14087d1239900767f580ae801b00f40068017135e009a006c001001a00a400e813f005e2dfc09381a4805f0034014801d027e001407e812d1f6a0834073832503590076000800d005204b40748fb5207a0ac407381ad034a0a2c056811501850036006813f233604b2006c289001a3ec40d6400d825a0f3c11f80d70a9a005c143837725ea051c3e881411dce003424d40078bf651ea000c007003a015c003801d005e000462f402b873a4a72000c1cf15722ad44d78c6f25120004624401d9fd6007400b802b17e600dc5fc928920524c1c5f64037805e00ac5f88017024900be8cd802b0722001c034402386ae0bea00ec02b00520a24003c02300160c342c5800700560e440428229002e014c00e8047110a0a3408f83f308a23eda011c007002e0f3c011806d022e060c7c4919b01b652ac0c34023814a01c41438007002e11b401192d5211e02ec63586851d25008e0158bfb17e602fc5f54007800e005c18b80231852045c01b8c5b00562fcc090828701120f3c26a939f08ea30642238145010e01d402d4007805e466c01782870046001c6188c270996112454c8a9500562fa40bc8001045e490c6114007805e091402880070b1a02948f780d1260a01b40698187002213140414007805e0a1c02886a5002e3c940038287079e005c0ce93d306ee3aec8af8f3700ce026c07b91cd038d019e2018a3d0755001e017828718e626bc0034051848a16dc28c8245005e0f3c2dd81e10b22001c0288095080a01d4051804102ce05b41a04051935e071a017c023003a0f6c1ef81eb0d5204dc1228091005e2d3c8e78fdd0c6609ea017c01d004607ac12281370d52002c023801700e625845b483770491008e0178023002e0f7c0158391003a006c03984ff026e04ac16f402f80a2005c01183cf0806019c017823f261615dc97a402f850e0f3c03b80670796111c98284c500de466c003802f18d602ec3428472805f008c832806f2336001c015802f151a2a240008bec805f008c832802e80cf01bc0338071a336001a033c585004606741e7806f0056014483281b500ce2a345478a8903ae2fb41f28001076e2fcc226815d00e22f9c1608533254a0404026406780a24c142628591002e01d4033405180a2008a037c023014a01462a6802b03b9008e849809d00460f3c0378191005600a45f580a50d3e014411f85bf06f22f240da83590b22083c171904e80a30274a388023813a01bc015802317d6022c0158bf517f600a40528bf90bbe2a2c54783cf260a100c0da815d00e201441608bed0a921924080852d1dca29ba045c02b00462fd45fd8029014a2fe42ef806f17d606445f9823f036a0a4c98f4023844a008c0509033012d019e033916308e9008e050809d00de064400b8023014a4c140038c690892022a011c183038e08fc0f08023011902868cd809d80de02140158391002e014c00e86a9026e002c18683d3032202741468067033211448878faf0442161417483430b790276005830d00560e4400e8047277e0ba4089406fa43200ac014839124320294751802b17f24cf40378ed0812b4cf4201408b802e31a455d8abd00562fe40e384c509d2001c000822f2486312a041c449045d016e03b83ca80ab1634058402fa3360a1c00b802f000e3114065824f07c61094294838a805f0f3c20284c5089211cc23a86790222019c0a291b9002a00bc37d81071ff20f14234846705062a84162404d837e055c1ae80a6805700ac026804b06b500ae01590e500aa01348cd8c5e80ab11b400e802b21ca015402689af00af005c6334055833a00ac02a879b08da00741e8805528ae2af455d8c4b0002211c634405588da00748e8802b009a0eac94490e518dd0136015805b003a01341188566809b016c00e8fb500aa001c17e804d00ae020c84f89af03b5015e2c3868900ad020e61885db0b49016e01587b1207a159c8cd8b3503d5015601580550a6a007202ac02b205200241e8802b0116239480f402b800a073c023802b044e06142878b35269206847b681d880a301dc0248ed3096612bc1cd85452969011e00980c0807b43340144017807a24ec01e92c7002e0f441448028807b005c0238029219a00f2023c017013a03040628005007202bc0968047033e0d8c07280f911f603b2023c03d013a005c5bf80c0807b005c01e80d509c64c1400b803d03863fac00b803d01aa211c014403d802e011c0148847002e116426f883b04420f5409a848f0cf200140628033015e1624096803d211203b2023c0170512136c26f80171fd602bc5ed83d3008e06dc0cf404797b6453c0424017808e057427191db002e44cc0a8893b0776201402884bc808f476c8998003008e3d2400b913302ba01468248054808f44cc9078002802f067427281512266005c0018f770d863dec22c8051008e4e5c03b91db0702145c050915102ba492c2188b85010a0bdc94b861109f6165c12583cb090e0252028d133002e054427291730005005e0a884e523b6057413c8017216a0d947bf401789ca05440ae939723ca3ba4925827922aa002400a8077065a0b940549155002e005403b800900b6) (ReplayFast.packedGroup 6 0x4200ec3fd0405004e0029029033a097c3cd9289002e06d404a83bd003a00ac2a3860b00261b4a01cd349194900de0048c9d199a4edc67b4035800a06740da800905822b2457080cd276e2be2015c00504b6174a00dc59700b5002e0028e3109f2410402d400380160674001801700361ec484682390486044401a802b06fe0dcc3f883b8805700140da823906b2068c155837d005500d600281b506b20e04134914503f6068a00dc00b0006005c0ce8009006a40f41bb8133047a09c413a801b077e0bb401b833a8037093400d824d269207040f380378602074201ac009010a00d404280371f42085201bc009008500d61768fa10695006e9a482ce8007001401b80050092002c1d08009070e06bc0ce92891da6465c0da92f7075204f40a58f19002e0df418f8003006a006c1c1806100520b940798181010a0444910401b800a161c024801a806b001400b831f0b0e0124275838300371ae42ed8dde801700140058035000a012c00d8037848e005c07a805f0001006e002804b033a28f41be800b002e0f4c02492f7006e528c00d8382806f003c36b866d065d002601b800900720f8201bc037000900e60028039006f00dc00480f500024a9c0a292430372091c80f909b075100e6002928b000a05140028039026221e201cc07b001201aa01bc00500120674953879b009a01aa017c3050b9a00bc37c86f1140100be2e68a030dfe29c2015c00504720d642a5401389da00ea004c0050012004c00b8039005e06d40ce91b9028a13b41c080a7007600a603093ef1f790026002801304ba005c01c8009005e06d407a800120524a2412d81cd014e0f040ce8ee900c60b04813802904e2148401d83ab03c64724171822123a2100c0dd83bd0832174c74d802b1d7200dc2ce89f1199100de3ea88ea802700149458012805723c451c843b143d00560028049229a0e6a009c005002e004c01786d50012067401e8015005600fa00ac005007203d401b83bb000a46e40a28015021203bc0b7817105ca020201bc005001e005c01c8009005e100c2028175009a46e40a28171002a029c0848107052a01142998ee50bf207b401b4045800a06d413a93d3066206340d482e5034500f60028885000a005c022803d001200bc36a837d28861064358898c808b001400b8013007e0024015c0f5000201340158047073a01149538004808f001407a80010012004c00b803f005647440a292430866226c023402b800a39f47468449098e4b9c1f4802b1c9901364428004808b0114023cfeb1999011600280f525ce000201ec005002e00bc0ce8039036a03d400082c1264e00f401f92e7173100f60028039036a002400b802f0daa0674160863f0c0e17e478a919b237205143558417002a06a4487837702e650ea01cc005008a05540514013800a011c01c80a3036a3b4c2a4802f002e1b5404a8005014600ec05380151da600bc1dd83fd021e0424991801302e617ec32a8759035200f2023c0050072028c00a8009005e011c1dd88732645011e00280391da603d4a1a403d800a005c01f80f500024b9c724403b800a4cf42034039828a0012004c005028a00140178009014600141e78094805f001412b8157014d002600291b9001206740174009800a180c00a8ea3028a4c8c004823f25ea15dc8b84009800a180c03a814523360a1c31f85f9001246b400a8017260a0f3c02686af020e16ec0b98221006e2bf48198bc6805f00140228015260a0f3c0da82c10a660404017804d050e05141be810f020e0f14233846902e23cb42da8f1f0d5e18941734033994a32d49498ce0805f001400783cf0202013400a801720ca073498281b5064e117c8b38055021e120404f80fb04e619dc9c54029800a096c139401d9ffa0012009c33321ad004666682cd19e1003e03b8004801b11f42da4005802e00740088029001e004c20c802f211e131c22480050066000407492e708e6111401c800d07a23e24a2b81028073003434086ef247a06ca017c00d25b600045bf8197222e048c7c180ba803b004c00780110052007400683d1000a00bc0008fb5155e533401d908f02160abc06c402f801a0f44074908f023209f47c4803e803b00340919313022200341068079017629644584011a19a003e0088029001e035a008c00d0026003c0a9810d07a24b6c00092e728ae0622007c00f00260044000801d005e0264014402f80220004064823305110076009800f002200042a680df003a00a490c8193001a0a2481a823f01a2087c18e401d8026003c00880990001004600881e501bd004600680111f6a00a2008c0c9018e456c0de82890476078400880d0801f004c007801d01d200a403e807f005e088402c81e325e900ce0068111024248d4014401d806604fa009d19b001b005c00680d5008e046c01e812d003a004c02880ab0d7203a401c84cf00a608040494053918a20e423f88df02ea06a2028c00d01aa007434e83d309d6493401cc03d025a00e40cf915b0051004e01e812d007200a400980d70a9a129a00ec03d025a00e400e8028807b0714014800d01aa046c158903d033e3e84042400d8026003400580af007a412c014403d80a200f40558013001a002c057837b026608f48468271269e03b2028c0170236112402881110026003400580af23820212028c08500a2)) (q (ReplayFast.packedGroup 5 0x5c001930509d2001407a80010006002c007819d00ca0f3ca2b81b5001200440d1837d16ea0824110823f04e600641268033002a3314010908e802b001400480f500024b9c64a848b19d1003e00280cd25ce2b92005c00501ea0004005801506de33a2005c00500063a8c98281b5001201249938ed3232e4bdc005819d07360374417868b06fa003c11d854a801f003c0028003001206d41e780f502860a1200ac005001e000c75183cf01ea000400a8cc5198e0a1c05b8ccd0d72009c2ef91cd19423b940a64015800a03d4000801525ce336a00ac00501ea00042c5909b25d23392006d0e50009002e00783cf1e821514006800a800f001c008c4c10009001e001919b0b32004c0ce801700120044201801b05560ab41be80150a66001c1398fb50462002c00e82d90a4d007600780032336004420284ed0b32100c00d82ab002a001c118801d11620024358837d0046159200ec0050b32000c008840509da466c201801b0556005400382310d62106400b801306fa12d44c64015800a004c00b800901ea4cf41d58ed10062002c00a805a800f001400180112336006c1be840509da16640098017096a0024a2b801d003e001c2ff861100ba165c02d841b1319007e007919b1dc2198c4c64007801e001420284ed2336005c235805b000e023c20b898c8037001400185990026067400b81b50012068c30186050c0e11ac00d4011800a000c8cd8013033a06d41e8801103460afc01a401d8006004c01b8ce280330fe405d40118022000c1e880032336002435e4011800a003c1be82ab00060f448cd8013002e06d400480f500023aec016801d014600ac00f804100320094888818f0c2217f45e7801112fe00a2008c00507a2466c2cc84ed02ce0ff406786ab00210066002801d000600240da82ab1d7616648cd80f507a200b401580410026005c00f80a306fa000484380b9081e00bc276816707fa0174008d229067e263400c8010805f00141558003001202e43089087003a3b440098407005238c41cd402b801e183430580b901c100a6002837d00060f44009801701ea0004014827516ea0b8c859802a8053001400183d123360074768824d1d7600e40028003080e06d48cd819d06fa0aac009801701ea10641d58029258a00bc040898d06723cba017c003002600da00ec0050006466c75d837d05560f440098017001203d4024801d25ea09cc01d824d013e0b9420c8039007a0b748598339005e00da01ec00507a2466c00b84ed02e212d41fe8927132a19c201dc0050006466c139809f02fe0ff45a9401d8b32000c8cd8ebb07a2082429088e9003a00ea015c6d50102) (q (ReplayFast.packedGroup 2 0x24003800d000a08c40058017160e003c8b28fa11cdd003e6d0908f1b31002e5838123022a3662002d19b0005000600b8005000e002c001800104ba33d4679800f19da177c07a8ce7009e1ae40fb400f800a000c00083cd0016001c07a8b6528ae013a000c00b000a001c07a8001001232645bf8cde8017) (ReplayFast.packedGroup 0 0x400487268003000c009800300023f0c0018001098a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35102 : (runProg 6 (evenMask 217) (s35102,get4 s35102 0) p35102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h80 h85 h88 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u146 := (R Z3495 u202 202)
  have u149 := (R Z3517 u193 193)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s35102 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4584 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,(R Z5747 u120 120),Z1029,Z1029⟩,⟨(R (R Z2059 u72 72) u103 103),Z6740,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u121 Z2934 121),Z7706,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R Z4839 u8 8) u36 36) u72 72),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5930,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2368,Z6896,Z2368,Z2368⟩,⟨Z3172,Z7844,Z3172,Z3172⟩⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z5066,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨Z1502,Z6113,Z1502,Z1502⟩,⟨Z2541,Z7063,Z2541,Z2541⟩,Z3284⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R Z5444 u36 36),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z6525,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R Z2698 u120 120),Z7365,(R Z2698 u120 120),(R Z2698 u120 120)⟩,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z5768 u36 36),Z1095,Z1095⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6795,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2951 57),Z7729,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1371 27),Z5996,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2398,Z6950,Z2398,Z2398⟩,Z3200⟩,⟨⟨(R u10 Z689 10),Z5136,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1518,Z6249,Z1518,Z1518⟩,⟨(R Z2590 u98 98),Z7123,(R Z2590 u98 98),(R Z2590 u98 98)⟩,(R Z3316 u120 120)⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R Z5505 u120 120),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨Z1854,Z6610,Z1854,Z1854⟩,⟨(R (R Z2774 u38 38) u182 182),Z7389,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,(R Z4086 u42 42)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1137 88),(R (R Z5792 u42 42) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z6838,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7788,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z471 10),(R (R Z4886 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1393 91),Z6030,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2433 u103 103),Z7001,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3239⟩,⟨⟨(R Z749 u16 16),(R Z5183 u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1550,Z6370,Z1550,Z1550⟩,⟨Z2639,Z7159,Z2639,Z2639⟩,Z3619⟩,⟨⟨Z930,(R Z5639 u120 120),Z930,Z930⟩,⟨(R u101 Z1898 101),Z6665,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,Z7531,Z2806,Z2806⟩,Z4186⟩⟩,⟨⟨⟨Z181,(R (R (R Z4803 u8 8) u36 36) u72 72),Z181,Z181⟩,⟨(R Z1200 u85 85),(R Z5849 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2313 101),Z6872,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3111 57),Z7811,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z560,(R Z4982 u42 42),Z560,Z560⟩,⟨(R u91 Z1428 91),Z6080,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2469,Z7025,Z2469,Z2469⟩,Z3268⟩,⟨⟨Z776,(R Z5379 u36 36),Z776,Z776⟩,⟨(R u91 Z1592 91),Z6497,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2665,Z7314,Z2665,Z2665⟩,Z3861⟩,⟨⟨Z985,(R Z5704 u120 120),Z985,Z985⟩,⟨(R u37 Z1962 37),Z6706,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2865,Z7558,Z2865,Z2865⟩,(R Z4476 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4600 u42 42),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1033 88),Z5751,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z6745,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨(R u121 Z2938 121),Z7710,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4845 u8 8) u72 72) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1307,Z5953,Z1307,Z1307⟩,⟨Z2376,Z6900,Z2376,Z2376⟩,⟨Z3178,Z7849,Z3178,Z3178⟩⟩,⟨⟨Z666,(R Z5084 u120 120),Z666,Z666⟩,⟨Z1506,Z6138,Z1506,Z1506⟩,⟨Z2554,Z7084,Z2554,Z2554⟩,Z3294⟩,⟨⟨(R u65 Z859 65),Z5458,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1765,Z6532,Z1765,Z1765⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7371,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4716 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1103 21),(R (R Z5775 u36 36) u120 120),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2211,Z6801,Z2211,Z2211⟩,⟨(R u121 Z2975 121),Z7770,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1380 91),Z6006,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2406 u175 175),Z6955,(R Z2406 u175 175),(R Z2406 u175 175)⟩,Z3204⟩,⟨⟨(R u80 Z700 80),(R (R Z5153 u36 36) u120 120),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1530,Z6270,Z1530,Z1530⟩,⟨Z2594,Z7127,Z2594,Z2594⟩,Z3508⟩,⟨⟨Z911,Z5591,Z911,Z911⟩,⟨(R Z1867 u98 98),Z6620,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2779 u38 38) u182 182),Z7394,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4766 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,(R (R Z5798 u42 42) u120 120),Z1141,Z1141⟩,⟨(R u37 Z2278 37),Z6853,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u44 Z3069 44),Z7793,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R Z4890 u8 8) u72 72) u120 120),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u27 Z1399 27),Z6040,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2437,Z7006,Z2437,Z2437⟩,Z3247⟩,⟨⟨(R u80 Z754 80),Z5190,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1554 27),Z6382,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2645,Z7163,Z2645,Z2645⟩,Z3776⟩,⟨⟨Z934,(R Z5659 u120 120),Z934,Z934⟩,⟨(R u101 Z1903 101),Z6673,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2830 u183 183),Z7536,(R Z2830 u183 183),(R Z2830 u183 183)⟩,Z4292⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4823 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1238 88),Z5854,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u101 Z2322 101),Z6876,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3137 121),Z7815,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z5014 u36 36),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1447,Z6086,Z1447,Z1447⟩,⟨(R u80 Z2476 80),Z7029,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3272⟩,⟨⟨(R u80 Z809 80),Z5405,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1606,Z6509,Z1606,Z1606⟩,⟨Z2676,Z7318,Z2676,Z2676⟩,Z3879⟩,⟨⟨(R Z1012 u24 24),(R Z5714 u36 36),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u37 Z1972 37),Z6717,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2873,Z7562,Z2873,Z2873⟩,(R Z4540 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4612 u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1043 21),(R (R Z5756 u36 36) u42 42),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u121 Z2102 121),Z6768,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),Z7720,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z298,(R (R (R Z4855 u8 8) u72 72) u120 120),Z298,Z298⟩,⟨(R Z1354 u74 74),Z5958,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2380,Z6924,Z2380,Z2380⟩,Z3192⟩,⟨⟨Z671,Z5091,Z671,Z671⟩,⟨Z1510,Z6148,Z1510,Z1510⟩,⟨Z2563,Z7090,Z2563,Z2563⟩,Z3302⟩,⟨⟨Z883,(R (R Z5464 u36 36) u42 42),Z883,Z883⟩,⟨Z1799,Z6580,Z1799,Z1799⟩,⟨(R u101 Z2734 101),Z7375,(R u101 Z2734 101),(R u101 Z2734 101)⟩,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4724,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1113,(R Z5780 u36 36),Z1113,Z1113⟩,⟨(R Z2220 u108 108),Z6805,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2979 121),Z7774,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z4873 u8 8) u42 42) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1384 91),Z6014,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,Z6983,Z2414,Z2414⟩,Z3208⟩,⟨⟨Z707,(R (R Z5161 u42 42) u120 120),Z707,Z707⟩,⟨Z1535,Z6284,Z1535,Z1535⟩,⟨Z2613,Z7144,Z2613,Z2613⟩,Z3539⟩,⟨⟨Z921,Z5596,Z921,Z921⟩,⟨(R u37 Z1879 37),Z6626,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2797,Z7513,Z2797,Z2797⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R Z1173 u24 24),(R Z5805 u42 42),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z2291 37),Z6858,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3093,Z7803,Z3093,Z3093⟩⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1404 27),Z6060,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2443,Z7011,Z2443,Z2443⟩,Z3259⟩,⟨⟨(R u80 Z759 80),Z5321,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1570 27),Z6387,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2649,Z7167,Z2649,Z2649⟩,Z3830⟩,⟨⟨(R u27 Z954 27),(R Z5667 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1935 101),Z6689,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7543,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,(R Z4388 u42 42)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z4829 u8 8) u42 42) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z5869 u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z2345,Z6882,Z2345,Z2345⟩,⟨(R u121 Z3144 121),Z7835,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z618,(R Z5019 u36 36),Z618,Z618⟩,⟨Z1483,Z6092,Z1483,Z1483⟩,⟨(R u57 Z2490 57),Z7033,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3276⟩,⟨⟨(R u80 Z816 80),(R Z5414 u120 120),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6514,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2683,Z7347,Z2683,Z2683⟩,Z3884⟩,⟨⟨Z1018,(R (R Z5721 u42 42) u120 120),Z1018,Z1018⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z6725,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨(R Z2885 u24 24),Z7566,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4660 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),(R Z5761 u36 36),(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6774,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2946,Z7724,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R Z1358 u74 74),Z5975,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2388,Z6929,Z2388,Z2388⟩,Z3196⟩,⟨⟨Z679,Z5116,Z679,Z679⟩,⟨Z1514,Z6162,Z1514,Z1514⟩,⟨Z2580,Z7094,Z2580,Z2580⟩,(R Z3311 u120 120)⟩,⟨⟨Z896,Z5488,Z896,Z896⟩,⟨(R Z1814 u103 103),Z6600,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2753,Z7385,Z2753,Z2753⟩,(R (R (R Z4036 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4750 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1133 88),(R Z5786 u36 36),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u44 Z2230 44),Z6834,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7784,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4878 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1389 91),Z6019,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,Z6988,Z2427,Z2427⟩,Z3219⟩,⟨⟨Z717,Z5171,Z717,Z717⟩,⟨Z1546,Z6358,Z1546,Z1546⟩,⟨Z2626,Z7149,Z2626,Z2626⟩,Z3575⟩,⟨⟨Z925,(R (R Z5608 u36 36) u42 42),Z925,Z925⟩,⟨(R u101 Z1890 101),Z6659,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2802 u120 120),Z7518,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z4178⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R Z4796 u8 8) u72 72),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 Z1183 88),(R Z5814 u42 42),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z2304 101),Z6862,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3101 u108 108),Z7807,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4902 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1424 91),Z6070,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2452 44),Z7015,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3264⟩,⟨⟨Z765,(R (R Z5373 u36 36) u42 42),Z765,Z765⟩,⟨(R u91 Z1585 91),Z6393,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2656,Z7171,Z2656,Z2656⟩,Z3841⟩,⟨⟨(R u91 Z977 91),Z5691,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1957 u98 98),Z6696,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2860,Z7554,Z2860,Z2860⟩,(R Z4436 u42 42)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4835 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5890,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6890,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨Z3158,Z7839,Z3158,Z3158⟩⟩,⟨⟨Z637,(R (R Z5025 u42 42) u120 120),Z637,Z637⟩,⟨(R Z1498 u85 85),Z6096,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2525 121),Z7054,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3280⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R Z5434 u42 42),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u88 Z1647 88),Z6521,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2693,Z7351,Z2693,Z2693⟩,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z1025,Z5735,Z1025,Z1025⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),Z6729,(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨(R u121 Z2930 121),Z7701,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4570 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4592 u42 42),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1030,(R Z5748 u120 120),Z1030,Z1030⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z6742,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2935 121),Z7707,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R (R Z4840 u8 8) u42 42) u72 72),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5938,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2369,Z6897,Z2369,Z2369⟩,⟨Z3173,Z7845,Z3173,Z3173⟩⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z5072,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨Z1503,Z6114,Z1503,Z1503⟩,⟨(R u34 Z2547 34),Z7065,(R u34 Z2547 34),(R u34 Z2547 34)⟩,(R Z3290 u192 192)⟩,⟨⟨Z830,Z5448,Z830,Z830⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6526,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2699 u120 120),Z7366,(R Z2699 u120 120),(R Z2699 u120 120)⟩,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4710 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1100 21),(R (R Z5770 u36 36) u120 120),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2170,Z6797,Z2170,Z2170⟩,⟨(R u57 Z2953 57),Z7730,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u27 Z1377 27),Z5998,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2401,Z6951,Z2401,Z2401⟩,Z3201⟩,⟨⟨(R u10 Z690 10),(R Z5139 u42 42),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1519,Z6250,Z1519,Z1519⟩,⟨(R Z2591 u98 98),Z7124,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3339⟩,⟨⟨(R (R Z907 u2 2) u146 146),(R (R Z5542 u36 36) u42 42),(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨Z1863,Z6612,Z1863,Z1863⟩,⟨(R (R Z2776 u38 38) u182 182),Z7390,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,(R Z4088 u42 42)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4759 u8 8) u42 42) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,(R Z5793 u42 42),Z1138,Z1138⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z6848,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7789,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R Z4887 u8 8) u72 72),(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨Z1394,Z6031,Z1394,Z1394⟩,⟨(R Z2434 u103 103),Z7003,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3240⟩,⟨⟨(R u80 Z751 80),Z5184,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1551,Z6372,Z1551,Z1551⟩,⟨Z2641,Z7160,Z2641,Z2641⟩,Z3620⟩,⟨⟨Z931,Z5641,Z931,Z931⟩,⟨(R u101 Z1899 101),Z6666,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2811,Z7533,Z2811,Z2811⟩,Z4206⟩⟩,⟨⟨⟨Z182,(R (R (R Z4804 u8 8) u42 42) u72 72),Z182,Z182⟩,⟨(R u88 Z1228 88),Z5850,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u101 Z2316 101),Z6873,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),Z7812,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z565,(R Z4993 u42 42),Z565,Z565⟩,⟨(R u91 Z1429 91),Z6082,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u80 Z2470 80),Z7026,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3269⟩,⟨⟨(R u80 Z804 80),(R Z5383 u42 42),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u91 Z1596 91),Z6498,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2668 u36 36) u180 180),Z7315,(R (R Z2668 u36 36) u180 180),(R (R Z2668 u36 36) u180 180)⟩,Z3862⟩,⟨⟨Z989,Z5707,Z989,Z989⟩,⟨(R u37 Z1969 37),Z6708,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2867,Z7559,Z2867,Z2867⟩,(R Z4516 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4606 u42 42) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1034 88),(R (R Z5753 u36 36) u42 42),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u121 Z2093 121),Z6746,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),Z7711,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4847 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u10 Z1324 10),Z5954,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2377,Z6918,Z2377,Z2377⟩,⟨Z3180,Z7850,Z3180,Z3180⟩⟩,⟨⟨Z668,Z5085,Z668,Z668⟩,⟨Z1507,Z6145,Z1507,Z1507⟩,⟨(R u34 Z2557 34),Z7086,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3296⟩,⟨⟨(R u65 Z866 65),(R Z5460 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z6570,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7372,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,(R (R (R Z4016 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4718 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1104 21),(R Z5776 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2214,Z6802,Z2214,Z2214⟩,⟨(R u121 Z2976 121),Z7771,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z406,(R (R (R Z4869 u8 8) u42 42) u72 72),Z406,Z406⟩,⟨(R u91 Z1381 91),Z6007,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2407 u175 175),Z6956,(R Z2407 u175 175),(R Z2407 u175 175)⟩,Z3205⟩,⟨⟨(R u80 Z701 80),(R Z5158 u42 42),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1531,Z6272,Z1531,Z1531⟩,⟨Z2595,Z7139,Z2595,Z2595⟩,Z3509⟩,⟨⟨Z913,Z5592,Z913,Z913⟩,⟨(R (R Z1868 u98 98) u108 108),Z6621,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2784,Z7395,Z2784,Z2784⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4781 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1146 u85 85),(R Z5799 u42 42),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z2281 37),Z6854,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u44 Z3072 44),Z7794,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R Z4891 u8 8) u72 72),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u27 Z1401 27),Z6046,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2438,Z7007,Z2438,Z2438⟩,Z3251⟩,⟨⟨(R u80 Z755 80),(R (R Z5273 u36 36) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1559 27),Z6384,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2646,Z7164,Z2646,Z2646⟩,Z3787⟩,⟨⟨Z935,Z5661,Z935,Z935⟩,⟨(R (R u101 Z1904 101) u103 103),Z6678,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2847,Z7540,Z2847,Z2847⟩,Z4324⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4826 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z5857 u120 120),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z2325,Z6877,Z2325,Z2325⟩,⟨(R u121 Z3138 121),Z7817,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z596 80),(R Z5015 u36 36),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u21 Z1455 21),Z6087,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u80 Z2477 80),Z7030,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3273⟩,⟨⟨(R u80 Z810 80),(R Z5408 u120 120),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1628 u24 24),Z6510,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2677,Z7319,Z2677,Z2677⟩,Z3880⟩,⟨⟨(R Z1014 u24 24),(R Z5716 u36 36),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1973 37),Z6720,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2876,Z7563,Z2876,Z2876⟩,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4614 u42 42),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1051 21),(R (R (R Z5757 u36 36) u42 42) u120 120),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u121 Z2106 121),Z6770,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),Z7721,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z300,(R (R Z4856 u8 8) u72 72),Z300,Z300⟩,⟨Z1355,Z5966,Z1355,Z1355⟩,⟨Z2381,Z6926,Z2381,Z2381⟩,Z3193⟩,⟨⟨(R u10 Z676 10),(R Z5093 u42 42),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1511,Z6154,Z1511,Z1511⟩,⟨Z2568,Z7091,Z2568,Z2568⟩,Z3303⟩,⟨⟨Z884,(R Z5468 u36 36),Z884,Z884⟩,⟨Z1801,Z6588,Z1801,Z1801⟩,⟨(R u101 Z2738 101),Z7376,(R u101 Z2738 101),(R u101 Z2738 101)⟩,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4726,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R (R Z5783 u36 36) u120 120),Z1114,Z1114⟩,⟨(R Z2221 u108 108),Z6830,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2980 121),Z7775,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4874 u8 8) u42 42) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1385 91),Z6016,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,Z6984,Z2415,Z2415⟩,Z3209⟩,⟨⟨(R u80 Z711 80),(R Z5162 u42 42),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1536,Z6285,Z1536,Z1536⟩,⟨Z2616,Z7146,Z2616,Z2616⟩,Z3563⟩,⟨⟨Z922,Z5601,Z922,Z922⟩,⟨(R u37 Z1880 37),Z6628,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2798,Z7514,Z2798,Z2798⟩,(R Z4154 u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R Z4793 u8 8) u72 72),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 Z1180 88),(R (R Z5811 u42 42) u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u37 Z2294 37),Z6859,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3096,Z7804,Z3096,Z3096⟩⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1421 91),Z6066,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2446 44),Z7012,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3260⟩,⟨⟨(R u80 Z760 80),Z5325,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1572 27),Z6388,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2651,Z7168,Z2651,Z2651⟩,Z3833⟩,⟨⟨(R u91 Z967 91),(R (R Z5668 u36 36) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1939 101),Z6690,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7544,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z4402⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4832 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R Z5870 u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z6883,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z3149 121),Z7836,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z621,(R Z5021 u42 42),Z621,Z621⟩,⟨(R Z1494 u85 85),Z6093,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u57 Z2499 57),Z7034,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3277⟩,⟨⟨(R u80 Z819 80),Z5431,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u88 Z1641 88),Z6516,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2687,Z7348,Z2687,Z2687⟩,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z1019,(R Z5723 u42 42),Z1019,Z1019⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6726,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u57 Z2918 57),Z7697,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4662,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R Z5764 u36 36) u120 120),(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6776,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 Z2947 57),Z7725,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z4860 u8 8) u36 36) u72 72),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u27 Z1362 27),Z5986,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2389,Z6930,Z2389,Z2389⟩,Z3197⟩,⟨⟨Z680,(R Z5118 u42 42),Z680,Z680⟩,⟨Z1515,Z6164,Z1515,Z1515⟩,⟨Z2582,Z7119,Z2582,Z2582⟩,(R Z3312 u120 120)⟩,⟨⟨Z898,(R Z5490 u120 120),Z898,Z898⟩,⟨(R Z1817 u103 103),Z6606,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2755,Z7386,Z2755,Z2755⟩,(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4753 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1134 88),(R Z5787 u36 36),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z2233 44),Z6835,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7785,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z460 10),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u91 Z1390 91),Z6021,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2429 u103 103),Z6989,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3233⟩,⟨⟨(R Z722 u74 74),(R Z5174 u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1547,Z6366,Z1547,Z1547⟩,⟨Z2627,Z7150,Z2627,Z2627⟩,Z3579⟩,⟨⟨Z926,(R Z5612 u36 36),Z926,Z926⟩,⟨(R u101 Z1891 101),Z6660,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2803 u120 120),Z7519,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z4180⟩⟩,⟨⟨⟨Z175,(R (R Z4800 u8 8) u72 72),Z175,Z175⟩,⟨(R u88 Z1184 88),(R Z5816 u42 42),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u101 Z2307 101),Z6869,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3102 u108 108),Z7808,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4903 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1425 91),Z6071,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2463,Z7022,Z2463,Z2463⟩,Z3265⟩,⟨⟨Z766,(R Z5376 u36 36),Z766,Z766⟩,⟨(R u91 Z1586 91),Z6394,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2658,Z7172,Z2658,Z2658⟩,Z3858⟩,⟨⟨(R u91 Z979 91),Z5692,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1959 37),Z6697,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2861,Z7555,Z2861,Z2861⟩,Z4448⟩⟩,⟨⟨⟨Z247,(R (R Z4836 u8 8) u72 72),Z247,Z247⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5910,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z6892,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨Z3160,Z7840,Z3160,Z3160⟩⟩,⟨⟨(R (R Z639 u5 5) u141 141),(R Z5026 u42 42),(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R Z1499 u85 85),Z6098,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2529 121),Z7057,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3281⟩,⟨⟨(R u80 Z826 80),Z5437,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u80 Z1648 80),Z6522,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2695 u120 120),Z7352,(R Z2695 u120 120),(R Z2695 u120 120)⟩,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u88 Z1026 88),Z5736,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z6730,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u121 Z2931 121),Z7702,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4574 u36 36) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4594 u42 42),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1031,(R Z5749 u120 120),Z1031,Z1031⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z6743,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2936 121),Z7708,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z292,(R (R Z4843 u8 8) u72 72),Z292,Z292⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5946,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2374,Z6898,Z2374,Z2374⟩,⟨Z3174,Z7846,Z3174,Z3174⟩⟩,⟨⟨Z651,(R Z5079 u42 42),Z651,Z651⟩,⟨Z1504,Z6125,Z1504,Z1504⟩,⟨(R u34 Z2551 34),Z7066,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3291⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5452,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6529,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2700,Z7367,Z2700,Z2700⟩,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4712 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1101 21),(R Z5771 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 Z2175 44),Z6798,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2973 121),Z7731,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1378 91),Z6000,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2403 u175 175),Z6953,(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z3202⟩,⟨⟨Z691,Z5146,Z691,Z691⟩,⟨Z1520,Z6262,Z1520,Z1520⟩,⟨(R Z2592 u98 98),Z7125,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3341⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R Z5545 u36 36),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6616,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R (R Z2777 u38 38) u182 182),Z7391,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4762 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,(R Z5794 u42 42),Z1139,Z1139⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z6850,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7790,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R Z4888 u8 8) u72 72),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u27 Z1397 27),Z6032,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2435,Z7004,Z2435,Z2435⟩,Z3245⟩,⟨⟨(R u80 Z752 80),(R Z5187 u120 120),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1552,Z6377,Z1552,Z1552⟩,⟨Z2642,Z7161,Z2642,Z2642⟩,Z3739⟩,⟨⟨Z932,(R Z5649 u120 120),Z932,Z932⟩,⟨(R u101 Z1901 101),Z6668,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2813,Z7534,Z2813,Z2813⟩,(R Z4274 u36 36)⟩⟩,⟨⟨⟨Z183,(R (R Z4807 u8 8) u72 72),Z183,Z183⟩,⟨(R u88 Z1229 88),Z5851,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u101 Z2317 101),Z6874,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3132 121),Z7813,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z567 10),(R (R Z5012 u36 36) u42 42),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1430 91),Z6084,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u80 Z2471 80),Z7027,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3270⟩,⟨⟨(R u80 Z806 80),Z5403,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1597 91),Z6502,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2670 u36 36) u180 180),Z7316,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,Z3864⟩,⟨⟨Z1005,(R (R Z5708 u36 36) u42 42),Z1005,Z1005⟩,⟨(R u37 Z1970 37),Z6713,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2870,Z7560,Z2870,Z2870⟩,(R Z4520 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4608 u42 42) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,(R (R Z5754 u36 36) u42 42),Z1035,Z1035⟩,⟨(R u121 Z2096 121),Z6747,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),Z7718,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4848 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1329,Z5955,Z1329,Z1329⟩,⟨Z2378,Z6921,Z2378,Z2378⟩,⟨Z3186,Z7852,Z3186,Z3186⟩⟩,⟨⟨Z669,Z5089,Z669,Z669⟩,⟨Z1508,Z6146,Z1508,Z1508⟩,⟨(R u34 Z2558 34),Z7087,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3297⟩,⟨⟨(R u65 Z872 65),Z5461,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z6572,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨(R u101 Z2729 101),Z7373,(R u101 Z2729 101),(R u101 Z2729 101)⟩,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R Z4720 u120 120),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u21 Z1105 21),(R Z5777 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2217 u108 108),Z6803,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2977 121),Z7772,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R (R Z4870 u8 8) u42 42) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1382 91),Z6008,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2411,Z6957,Z2411,Z2411⟩,Z3206⟩,⟨⟨Z705,(R Z5159 u42 42),Z705,Z705⟩,⟨Z1533,Z6274,Z1533,Z1533⟩,⟨Z2600,Z7140,Z2600,Z2600⟩,Z3510⟩,⟨⟨Z914,(R Z5594 u120 120),Z914,Z914⟩,⟨(R Z1869 u108 108),Z6622,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2788,Z7396,Z2788,Z2788⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4784 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R (R Z5803 u42 42) u120 120),Z1148,Z1148⟩,⟨(R u37 Z2285 37),Z6855,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3074,Z7795,Z3074,Z3074⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),Z6048,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2440 44),Z7008,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3257⟩,⟨⟨(R u80 Z757 80),(R Z5278 u42 42),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1560 27),Z6385,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2647,Z7165,Z2647,Z2647⟩,Z3828⟩,⟨⟨(R u27 Z941 27),Z5662,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1933 101),Z6682,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2850,Z7541,Z2850,Z2850⟩,Z4348⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4827 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z5858 u120 120),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2329,Z6878,Z2329,Z2329⟩,⟨(R u121 Z3142 121),Z7833,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z5017 u36 36) u120 120),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u21 Z1461 21),Z6088,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u80 Z2481 80),Z7031,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3274⟩,⟨⟨(R u80 Z813 80),Z5409,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1629 u16 16),Z6512,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2681,Z7344,Z2681,Z2681⟩,Z3881⟩,⟨⟨(R Z1015 u24 24),(R Z5718 u42 42),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u37 Z1974 37),Z6722,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2881 u24 24),Z7564,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4616 u42 42),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1053 21),(R (R Z5758 u36 36) u42 42),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z2112,Z6771,Z2112,Z2112⟩,⟨(R u121 Z2944 121),Z7722,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),(R (R Z4857 u8 8) u72 72),(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨(R Z1356 u74 74),Z5973,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2382,Z6927,Z2382,Z2382⟩,Z3194⟩,⟨⟨(R u10 Z677 10),(R Z5106 u42 42),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1512,Z6158,Z1512,Z1512⟩,⟨Z2574,Z7092,Z2574,Z2574⟩,Z3306⟩,⟨⟨Z888,(R Z5472 u36 36),Z888,Z888⟩,⟨(R Z1812 u103 103),Z6590,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u101 Z2740 101),Z7383,(R u101 Z2740 101),(R u101 Z2740 101)⟩,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1115,(R (R Z5784 u36 36) u120 120),Z1115,Z1115⟩,⟨Z2222,Z6831,Z2222,Z2222⟩,⟨(R u121 Z2981 121),Z7782,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4875 u8 8) u42 42) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1387 91),Z6017,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,Z6986,Z2418,Z2418⟩,Z3210⟩,⟨⟨(R u80 Z712 80),(R Z5163 u42 42),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1537,Z6286,Z1537,Z1537⟩,⟨Z2621,Z7147,Z2621,Z2621⟩,Z3564⟩,⟨⟨Z923,Z5602,Z923,Z923⟩,⟨(R u37 Z1885 37),Z6654,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2800 u120 120),Z7516,(R Z2800 u120 120),(R Z2800 u120 120)⟩,(R Z4156 u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R Z4794 u8 8) u72 72),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 Z1181 88),(R (R Z5812 u42 42) u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u37 Z2296 37),Z6860,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3099 u108 108),Z7805,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1422 91),Z6068,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2447 44),Z7013,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3262⟩,⟨⟨Z761,(R Z5342 u36 36),Z761,Z761⟩,⟨(R u91 Z1580 91),Z6390,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2652,Z7169,Z2652,Z2652⟩,Z3837⟩,⟨⟨(R u91 Z971 91),(R Z5673 u42 42),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1940 101),Z6691,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7552,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z4404⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4833 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R Z5871 u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z6885,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z3150 121),Z7837,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z628,(R Z5022 u42 42),Z628,Z628⟩,⟨(R Z1495 u85 85),Z6094,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2516 121),Z7035,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3278⟩,⟨⟨(R u80 Z822 80),Z5432,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u88 Z1643 88),Z6517,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2688,Z7349,Z2688,Z2688⟩,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R u88 Z1021 88),(R Z5724 u42 42),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z6727,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u57 Z2927 57),Z7699,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4564 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4668,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),(R Z5765 u36 36),(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6777,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2948 57),Z7726,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z326 u5 5) u135 135),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R Z326 u5 5) u135 135),(R (R Z326 u5 5) u135 135)⟩,⟨(R u27 Z1364 27),Z5988,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2392,Z6931,Z2392,Z2392⟩,Z3198⟩,⟨⟨Z681,Z5125,Z681,Z681⟩,⟨Z1516,Z6238,Z1516,Z1516⟩,⟨Z2585,Z7120,Z2585,Z2585⟩,(R Z3314 u120 120)⟩,⟨⟨Z901,(R Z5495 u120 120),Z901,Z901⟩,⟨Z1850,Z6607,Z1850,Z1850⟩,⟨Z2764,Z7387,Z2764,Z2764⟩,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4755 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1135 88),(R Z5789 u42 42),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u44 Z2242 44),Z6836,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7786,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z462 10),(R (R Z4880 u8 8) u72 72),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u91 Z1391 91),Z6023,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2430 u103 103),Z6990,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3234⟩,⟨⟨Z724,Z5176,Z724,Z724⟩,⟨Z1548,Z6368,Z1548,Z1548⟩,⟨Z2630,Z7151,Z2630,Z2630⟩,Z3614⟩,⟨⟨Z927,(R Z5618 u42 42),Z927,Z927⟩,⟨(R u101 Z1892 101),Z6662,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2804,Z7520,Z2804,Z2804⟩,Z4182⟩⟩,⟨⟨⟨Z176,(R (R Z4801 u8 8) u72 72),Z176,Z176⟩,⟨Z1193,(R Z5847 u120 120),Z1193,Z1193⟩,⟨(R u101 Z2310 101),Z6870,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3103 u108 108),Z7809,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4943 u42 42),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1426 91),Z6072,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2464,Z7023,Z2464,Z2464⟩,Z3266⟩,⟨⟨Z768,(R Z5377 u36 36),Z768,Z768⟩,⟨(R u91 Z1590 91),Z6396,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2660,Z7309,Z2660,Z2660⟩,Z3859⟩,⟨⟨(R u91 Z980 91),(R Z5702 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1960 37),Z6700,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2862,Z7556,Z2862,Z2862⟩,Z4468⟩⟩,⟨⟨⟨(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R Z4837 u8 8) u72 72),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5918,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2358,Z6893,Z2358,Z2358⟩,⟨Z3168,Z7841,Z3168,Z3168⟩⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R Z5027 u42 42),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨Z1500,Z6100,Z1500,Z1500⟩,⟨(R u121 Z2532 121),Z7060,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3282⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5441,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6523,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R Z2696 u120 120),Z7362,(R Z2696 u120 120),(R Z2696 u120 120)⟩,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R u88 Z1027 88),Z5737,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2048,Z6734,Z2048,Z2048⟩,⟨(R u121 Z2932 121),Z7703,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4576 u36 36) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R Z4596 u42 42),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129)⟩,⟨(R u88 Z1032 88),Z5750,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z6744,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2937 121),Z7709,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z293,(R (R Z4844 u8 8) u72 72),Z293,Z293⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5950,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2375,Z6899,Z2375,Z2375⟩,⟨Z3177,Z7847,Z3177,Z3177⟩⟩,⟨⟨Z665,Z5083,Z665,Z665⟩,⟨Z1505,Z6126,Z1505,Z1505⟩,⟨(R u34 Z2553 34),Z7067,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3293⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5454 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6530,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2703 37),Z7369,(R u37 Z2703 37),(R u37 Z2703 37)⟩,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4714 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1102 21),(R Z5774 u36 36),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2207,Z6800,Z2207,Z2207⟩,⟨(R u121 Z2974 121),Z7732,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1379 91),Z6005,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2404 u175 175),Z6954,(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3203⟩,⟨⟨(R u80 Z699 80),(R (R Z5148 u36 36) u42 42),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1528,Z6264,Z1528,Z1528⟩,⟨(R Z2593 u98 98),Z7126,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3460⟩,⟨⟨Z910,Z5587,Z910,Z910⟩,⟨(R (R Z1866 u98 98) u108 108),Z6618,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R (R Z2778 u38 38) u182 182),Z7392,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,(R Z5796 u42 42),Z1140,Z1140⟩,⟨Z2276,Z6851,Z2276,Z2276⟩,⟨(R u44 Z3066 44),Z7792,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R Z4889 u8 8) u72 72),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u27 Z1398 27),Z6038,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2436 44),Z7005,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3246⟩,⟨⟨(R u80 Z753 80),(R Z5189 u120 120),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1553,Z6378,Z1553,Z1553⟩,⟨Z2644,Z7162,Z2644,Z2644⟩,Z3763⟩,⟨⟨Z933,Z5656,Z933,Z933⟩,⟨(R u101 Z1902 101),Z6672,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2829 u183 183),Z7535,(R Z2829 u183 183),(R Z2829 u183 183)⟩,(R Z4280 u42 42)⟩⟩,⟨⟨⟨Z187,(R (R (R Z4809 u8 8) u72 72) u120 120),Z187,Z187⟩,⟨(R u88 Z1232 88),(R Z5853 u120 120),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z2320 101),Z6875,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3136 121),Z7814,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z579 10),(R Z5013 u36 36),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1446,Z6085,Z1446,Z1446⟩,⟨Z2475,Z7028,Z2475,Z2475⟩,Z3271⟩,⟨⟨(R u80 Z807 80),(R Z5404 u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u91 Z1598 91),Z6504,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2675,Z7317,Z2675,Z2675⟩,Z3875⟩,⟨⟨(R Z1011 u24 24),(R (R Z5713 u36 36) u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1971 37),Z6715,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2871,Z7561,Z2871,Z2871⟩,(R Z4538 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4610 u42 42),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1039,(R (R Z5755 u36 36) u42 42),Z1039,Z1039⟩,⟨(R u121 Z2100 121),Z6765,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2941 121),Z7719,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1344,Z5956,Z1344,Z1344⟩,⟨Z2379,Z6923,Z2379,Z2379⟩,Z3187⟩,⟨⟨Z670,Z5090,Z670,Z670⟩,⟨Z1509,Z6147,Z1509,Z1509⟩,⟨(R u34 Z2560 34),Z7089,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3300⟩,⟨⟨(R Z878 u85 85),Z5462,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z6578,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨(R u101 Z2732 101),Z7374,(R u101 Z2732 101),(R u101 Z2732 101)⟩,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z4722,Z88,Z88⟩,⟨Z1112,(R (R Z5779 u36 36) u120 120),Z1112,Z1112⟩,⟨(R Z2219 u108 108),Z6804,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2978 121),Z7773,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R (R (R Z4872 u8 8) u42 42) u72 72) u120 120),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1383 91),Z6010,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2412,Z6958,Z2412,Z2412⟩,Z3207⟩,⟨⟨Z706,(R Z5160 u42 42),Z706,Z706⟩,⟨Z1534,Z6282,Z1534,Z1534⟩,⟨Z2606,Z7142,Z2606,Z2606⟩,Z3512⟩,⟨⟨Z918,Z5595,Z918,Z918⟩,⟨(R (R Z1870 u98 98) u108 108),Z6624,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2796,Z7397,Z2796,Z2796⟩,Z4146⟩⟩,⟨⟨⟨Z141,(R (R Z4787 u8 8) u72 72),Z141,Z141⟩,⟨(R u21 Z1164 21),(R Z5804 u42 42),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2287 37),Z6857,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3089,Z7796,Z3089,Z3089⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4895 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1403 27),Z6058,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2441 44),Z7010,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3258⟩,⟨⟨(R u80 Z758 80),(R Z5317 u36 36),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1564 27),Z6386,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2648,Z7166,Z2648,Z2648⟩,Z3829⟩,⟨⟨(R u27 Z945 27),(R (R Z5663 u36 36) u42 42),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1934 101),Z6688,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7542,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z4368⟩⟩,⟨⟨⟨Z191,(R (R (R Z4828 u8 8) u36 36) u72 72),Z191,Z191⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z5863 u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z2332,Z6881,Z2332,Z2332⟩,⟨(R u121 Z3143 121),Z7834,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5018 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1476,Z6090,Z1476,Z1476⟩,⟨(R Z2482 u108 108),Z7032,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3275⟩,⟨⟨(R u80 Z815 80),(R Z5412 u120 120),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z6513,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2682,Z7345,Z2682,Z2682⟩,Z3883⟩,⟨⟨(R u88 Z1016 88),(R Z5719 u42 42),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2011,Z6723,Z2011,Z2011⟩,⟨(R Z2884 u24 24),Z7565,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4658 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R Z5760 u36 36) u42 42),(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6773,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2945 121),Z7723,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R (R Z4858 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R Z1357 u74 74),Z5974,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2385,Z6928,Z2385,Z2385⟩,Z3195⟩,⟨⟨(R u10 Z678 10),Z5115,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1513,Z6161,Z1513,Z1513⟩,⟨Z2578,Z7093,Z2578,Z2578⟩,Z3309⟩,⟨⟨Z894,(R Z5473 u42 42),Z894,Z894⟩,⟨(R Z1813 u103 103),Z6594,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2748 u85 85),Z7384,(R Z2748 u85 85),(R Z2748 u85 85)⟩,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4742 u8 8) u42 42) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1132 88),(R (R Z5785 u36 36) u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u44 Z2229 44),Z6833,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2982 121),Z7783,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4876 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1388 91),Z6018,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,Z6987,Z2421,Z2421⟩,Z3211⟩,⟨⟨(R u80 Z713 80),Z5165,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1539,Z6357,Z1539,Z1539⟩,⟨Z2623,Z7148,Z2623,Z2623⟩,Z3572⟩,⟨⟨Z924,Z5606,Z924,Z924⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),Z6658,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165)⟩,⟨(R Z2801 u120 120),Z7517,(R Z2801 u120 120),(R Z2801 u120 120)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z4795 u8 8) u72 72) u120 120),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R u88 Z1182 88),(R (R Z5813 u42 42) u120 120),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2299,Z6861,Z2299,Z2299⟩,⟨Z3100,Z7806,Z3100,Z3100⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4901 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),Z6069,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2449,Z7014,Z2449,Z2449⟩,Z3263⟩,⟨⟨Z764,(R Z5363 u36 36),Z764,Z764⟩,⟨(R u91 Z1584 91),Z6392,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2654,Z7170,Z2654,Z2654⟩,Z3840⟩,⟨⟨(R u91 Z973 91),(R Z5689 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1941 101),Z6692,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2858 u103 103),Z7553,(R Z2858 u103 103),(R Z2858 u103 103)⟩,(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1254,Z5874,Z1254,Z1254⟩,⟨(R (R Z2353 u38 38) u174 174),Z6887,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨Z3155,Z7838,Z3155,Z3155⟩⟩,⟨⟨Z630,(R Z5023 u42 42),Z630,Z630⟩,⟨Z1496,Z6095,Z1496,Z1496⟩,⟨(R u121 Z2523 121),Z7036,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3279⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z5433 u36 36),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6518,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2689,Z7350,Z2689,Z2689⟩,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R u88 Z1022 88),(R Z5734 u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6728,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨(R u57 Z2929 57),Z7700,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4568 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),(R Z5766 u36 36),(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6778,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2950 57),Z7727,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z343,(R (R (R Z4862 u8 8) u36 36) u72 72),Z343,Z343⟩,⟨(R u27 Z1368 27),Z5994,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2394,Z6948,Z2394,Z2394⟩,Z3199⟩,⟨⟨(R u10 Z688 10),Z5127,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1517,Z6240,Z1517,Z1517⟩,⟨(R Z2588 u98 98),Z7122,(R Z2588 u98 98),(R Z2588 u98 98)⟩,(R Z3315 u120 120)⟩,⟨⟨(R (R Z904 u2 2) u146 146),(R Z5504 u120 120),(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨Z1851,Z6608,Z1851,Z1851⟩,⟨Z2768,Z7388,Z2768,Z2768⟩,(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4756 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1136 88),(R Z5790 u42 42),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z6837,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7787,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z465 10),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u91 Z1392 91),Z6029,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2432 u103 103),Z6991,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3236⟩,⟨⟨Z739,Z5177,Z739,Z739⟩,⟨Z1549,Z6369,Z1549,Z1549⟩,⟨Z2632,Z7158,Z2632,Z2632⟩,Z3616⟩,⟨⟨Z929,Z5636,Z929,Z929⟩,⟨(R u101 Z1893 101),Z6664,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2805 u120 120),Z7521,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z4184⟩⟩,⟨⟨⟨Z177,(R (R Z4802 u8 8) u72 72),Z177,Z177⟩,⟨Z1194,(R Z5848 u120 120),Z1194,Z1194⟩,⟨(R u101 Z2311 101),Z6871,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),Z7810,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4957 u42 42),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1427 91),Z6078,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u80 Z2465 80),Z7024,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3267⟩,⟨⟨Z770,(R (R Z5378 u36 36) u120 120),Z770,Z770⟩,⟨(R u91 Z1591 91),Z6400,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2662,Z7312,Z2662,Z2662⟩,Z3860⟩,⟨⟨(R u91 Z982 91),(R Z5703 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1961 37),Z6701,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2864,Z7557,Z2864,Z2864⟩,(R Z4474 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R Z4838 u8 8) u72 72),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5922,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2367,Z6895,Z2367,Z2367⟩,⟨Z3169,Z7842,Z3169,Z3169⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z5065,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨Z1501,Z6106,Z1501,Z1501⟩,⟨Z2537,Z7062,Z2537,Z2537⟩,Z3283⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5443,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u88 Z1650 88),Z6524,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2697,Z7364,Z2697,Z2697⟩,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u88 Z1028 88),Z5741,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z2058 u103 103) u120 120),Z6737,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨(R u121 Z2933 121),Z7704,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4578 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35102 ok35102)
