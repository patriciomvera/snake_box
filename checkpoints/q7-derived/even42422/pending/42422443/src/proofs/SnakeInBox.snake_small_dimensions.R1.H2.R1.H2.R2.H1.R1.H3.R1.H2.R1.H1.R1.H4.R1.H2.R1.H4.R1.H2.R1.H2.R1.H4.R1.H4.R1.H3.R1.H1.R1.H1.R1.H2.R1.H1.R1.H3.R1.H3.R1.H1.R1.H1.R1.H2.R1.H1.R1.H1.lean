import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29845 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 34637770743823) (lf 9372026936926361485336) (lf 34637770743823) (lf 34637770743823)) (node (lf 12544308434414017740820) (lf 13154312260) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007267) (lf 7305757414586021543962) (lf 2007267) (lf 2007267))) (node (node (lf 1155211) (lf 3375485) (lf 1155211) (lf 1155211)) (node (lf 1564857) (lf 7084387486198430908456) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 9395585036) (lf 14698569883) (lf 14698569883)) (node (lf 17114816747) (lf 11006509092) (lf 17114816747) (lf 17114816747))) (node (node (lf 8043618172539944263818) (lf 1080971124227833896) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103916399665309) (lf 1144024268998164538) (lf 103916399665309) (lf 103916399665309)) (node (lf 55531981545509) (lf 8117360104038119899150) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926889590849) (lf 8117459201921619902512) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8412526037914533249156) (lf 139651399532555) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1459221260487139394) (lf 98417296834580) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132507057873125) (lf 130849266024468) (lf 132507057873125) (lf 132507057873125)) (node (lf 3293467) (lf 9445723866517553774662) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 1071961176731410598) (lf 13423050796) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967038151) (lf 16577511494) (lf 14967038151) (lf 14967038151)) (node (lf 8121131061) (lf 990876586591518746) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879440525) (lf 878294296514854936) (lf 11879440525) (lf 11879440525)) (node (lf 3825639465) (lf 1135006070465789996) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218653) (lf 107761535320076) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 96762392346666) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2080563215) (lf 136352529055788) (lf 2080563215) (lf 2080563215)) (node (lf 8523358271) (lf 9298276011418640646208) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820260036) (lf 8707754993589701623822) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304224751841) (lf 7305793462074738245692) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1384489) (lf 131956428636227) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 2023444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076833839) (lf 107757508788244) (lf 61030076833839) (lf 61030076833839)) (node (lf 3195179) (lf 1153043558988234832) (lf 3195179) (lf 3195179)))) (node (node (node (lf 565253) (lf 3391845) (lf 565253) (lf 565253)) (node (lf 106114751783081) (lf 1135009371148746810) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101239497) (lf 16577708126) (lf 15101239497) (lf 15101239497)) (node (lf 16443416757) (lf 846766893926006820) (lf 16443416757) (lf 16443416757))) (node (node (lf 10182836929063844724740) (lf 107214867234874) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416524441) (lf 136354475212844) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 8707863078881247084556) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104127525053) (lf 1153029265336860714) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 999903581552459918) (lf 1080971125033140276) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 9150621006130030886998) (lf 17114325151) (lf 17114325151)) (node (lf 1108012517094375590) (lf 130851414065166) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 8191246189211708604484) (lf 3318163) (lf 3318163))) (node (node (lf 90068884478223274941366282) (lf 1144039662764933220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 846775147242684452) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762365821102) (lf 655380) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3522869) (lf 130857722298476) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 1466531) (lf 7084360459103108497438) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 1062926485121302540) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 8117414159328276348964) (lf 16712114361) (lf 16712114361))) (node (node (lf 3825410069) (lf 1026927928028200990) (lf 3825410069) (lf 3825410069)) (node (lf 35738222026805) (lf 9297996781644673400884) (lf 35738222026805) (lf 35738222026805)) (node (lf 140752589668572) (lf 6936669404126758780942) (lf 140752589668572) (lf 140752589668572)) (node (lf 140204578824415) (lf 14898937898) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 55528088969251) (lf 123158390112320) (lf 55528088969251) (lf 55528088969251)) (node (lf 869299194305118384) (lf 98415820308494) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16846282987) (lf 891802890870751252) (lf 16846282987) (lf 16846282987)) (node (lf 3162383) (lf 122058944790596) (lf 3162383) (lf 3162383))) (node (node (lf 59926672416805) (lf 109961633005592) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698586323) (lf 140754065293354) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363565) (lf 738675004102967322) (lf 141303419363565) (lf 141303419363565)) (lf 3309885)))) (node (node (node (node (lf 90119) (lf 3260753) (lf 90119) (lf 90119)) (node (lf 61027123585039) (lf 1080950782457413662) (lf 61027123585039) (lf 61027123585039)) (node (lf 121510330785989) (lf 1112519962998456388) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023603) (lf 882790194729222170) (lf 2023603) (lf 2023603))) (node (node (lf 147335430619140) (lf 3539325) (lf 147335430619140) (lf 147335430619140)) (node (lf 1564851) (lf 123158725460008) (lf 1564851) (lf 1564851)) (node (lf 68725718605909) (lf 7305703363693911605260) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 120957285662756) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 107214061027372) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472885) (lf 9372026955618059157562) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328208785445) (lf 8117414147233648443406) (lf 64328208785445) (lf 64328208785445)) (node (lf 14167680482238421401664) (lf 990888681219424304) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 3154452519) (lf 1026937276360065108) (lf 3154452519) (lf 3154452519)) (node (lf 1026937276696404162) (lf 96760446189588) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1135039063399416036) (lf 96762392346644) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277089) (lf 129755660517446) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3195229) (lf 1597575) (lf 1597575)) (node (lf 26941189365801) (lf 138548935098412) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976533143) (lf 1466448) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 1071941381092147226) (lf 7852564565) (lf 7852564565))) (node (node (lf 1441934) (lf 123155503407128) (lf 1441934) (lf 1441934)) (node (lf 4362543129) (lf 1135009369000722476) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232520860) (lf 8117459182130410602508) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224768189) (lf 882808885621522474) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6375858207) (lf 109964250431534) (lf 6375858207) (lf 6375858207)) (node (lf 4228243487) (lf 1144031966519083094) (lf 4228243487) (lf 4228243487)) (node (lf 9003074083391570215076) (lf 9530114062) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141303956250849) (lf 9445615774628938547260) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 3825541157) (lf 138553498501131) (lf 3825541157) (lf 3825541157)) (node (lf 876635) (lf 140746079264788) (lf 876635) (lf 876635)) (node (lf 13503521126143666995246) (lf 1062957271447273492) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3408175) (lf 1071986461069115472) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 2483200005) (lf 2483200005)) (node (lf 16174686383) (lf 123159530668116) (lf 16174686383) (lf 16174686383)) (node (lf 14295834777) (lf 16577839214) (lf 14295834777) (lf 14295834777)) (node (lf 974951) (lf 990882084149346340) (lf 974951) (lf 974951))) (node (node (lf 2080579607) (lf 116561320050772) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 1135039055815114796) (lf 1531963) (lf 1531963)) (node (lf 140202699612319) (lf 140746884644876) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872513899808129212) (lf 13288128554) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 19327598616) (lf 878307492936286266) (lf 19327598616) (lf 19327598616)) (node (lf 4362575929) (lf 1144046261780856944) (lf 4362575929) (lf 4362575929)) (node (lf 7449976939) (lf 846761396367736852) (lf 7449976939) (lf 7449976939)) (node (lf 3178761) (lf 9445624786226239815748) (lf 3178761) (lf 3178761))) (node (node (lf 26941055131685) (lf 1144040762276560998) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714383) (lf 11006271524) (lf 16040714383) (lf 16040714383)) (node (lf 70926084202605) (lf 999920069864292372) (lf 70926084202605) (lf 70926084202605)) (lf 3473719))) (node (node (node (lf 13355835527) (lf 3424627) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299797) (lf 8855301933377975222302) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241869851) (lf 693631313797922828) (lf 6241869851) (lf 6241869851)) (node (lf 8523849851) (lf 882795692287361060) (lf 8523849851) (lf 8523849851))) (node (node (lf 50031738740763) (lf 810740296400142376) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860085) (lf 8855301945472603127860) (lf 68723570860085) (lf 68723570860085)) (node (lf 6778806307) (lf 8707556835206096961550) (lf 6778806307) (lf 6778806307)) (node (lf 9445881521099734106302) (lf 15972810794) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894341157) (lf 1116999922857476160) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231119024) (lf 806234502782550030) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 68726792478821) (lf 11006148628) (lf 68726792478821) (lf 68726792478821)) (node (lf 3293455) (lf 130855037943876) (lf 3293455) (lf 3293455))) (node (node (lf 33538124849165) (lf 6641584554839210524696) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 12013928496) (lf 14698569875) (lf 14698569875)) (node (lf 140753663541484) (lf 882790193923702810) (lf 140753663541484) (lf 140753663541484)) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 97318524477583) (lf 837761900137103400) (lf 97318524477583) (lf 97318524477583)) (node (lf 134705007206597) (lf 135802974240838) (lf 134705007206597) (lf 134705007206597)) (node (lf 1859795) (lf 8781532969282489057306) (lf 1859795) (lf 1859795))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 1564823) (lf 1026943871617892392) (lf 1564823) (lf 1564823)) (node (lf 1567320846287716436) (lf 7231970430594467725324) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 68727732019293) (lf 8707863092075386617892) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 120958896808090) (lf 107215269134380) (lf 120958896808090) (lf 120958896808090)) (node (lf 1135012671898730676) (lf 1026943873228505152) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 13134604257418382180388) (lf 882783597659455502) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 141304359002337) (lf 8191345257408394657840) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11745435815) (lf 123159665205334) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 107764152565780) (lf 1630279) (lf 1630279)) (node (lf 138554573168868) (lf 1071953475719790612) (lf 138554573168868) (lf 138554573168868)) (node (lf 3227941) (lf 999920069864292432) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3342685) (lf 1335443) (lf 1335443)) (node (lf 62126769446959) (lf 123157383184436) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711868629) (lf 135805658841168) (lf 16711868629) (lf 16711868629)) (node (lf 16712114405) (lf 8781641055673546145818) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812127763) (lf 1116999920173121560) (lf 1812127763) (lf 1812127763)) (node (lf 8120639513) (lf 1080969471201902636) (lf 8120639513) (lf 8120639513)) (node (lf 52232909938719) (lf 990868890010124300) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224719085) (lf 1071960072789655594) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 87421577519247) (lf 1116999921649516590) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575599) (lf 139653010751614) (lf 12953575599) (lf 12953575599)) (node (lf 13208400242012121219110) (lf 120955809267726) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 9482770506747171700928) (lf 12617121852) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 101716705222821) (lf 139653010145291) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925327) (lf 882803943590625306) (lf 1925327) (lf 1925327)) (node (lf 140203907735783) (lf 990900775847247892) (lf 140203907735783) (lf 140203907735783)) (node (lf 3211569) (lf 8781650099156684619868) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 16174817457) (lf 139653010391166) (lf 16174817457) (lf 16174817457)) (node (lf 16711950489) (lf 639588118269378572) (lf 16711950489) (lf 16711950489)) (node (lf 2023655) (lf 1153011673150603300) (lf 2023655) (lf 2023655))) (node (node (lf 10671562903) (lf 136352529350776) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665754) (lf 1144052852273938476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194654) (lf 78070694445070) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023726687) (lf 122052099571754) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2885984291) (lf 1116999922454822970) (lf 2885984291) (lf 2885984291)) (node (lf 8657575993) (lf 9298276037806919712880) (lf 8657575993) (lf 8657575993)) (node (lf 7449960547) (lf 999883785980035092) (lf 7449960547) (lf 7449960547)) (node (lf 3293449) (lf 1062957271447371844) (lf 3293449) (lf 3293449))) (node (node (lf 33538124898341) (lf 1144046259834699888) (lf 33538124898341) (lf 33538124898341)) (node (lf 22549495889) (lf 103366105989162) (lf 22549495889) (lf 22549495889)) (node (lf 70926084202545) (lf 14898937876) (lf 70926084202545) (lf 70926084202545)) (lf 3391803))) (node (node (node (lf 145137145528324) (lf 3252619) (lf 145137145528324) (lf 145137145528324)) (node (lf 103916265447589) (lf 9372080983420424912926) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255135771) (lf 7305649320498383061004) (lf 8255135771) (lf 8255135771)) (node (lf 8523833451) (lf 8707745998485074772004) (lf 8523833451) (lf 8523833451))) (node (node (lf 10404369013426501148682) (lf 954870334661230632) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 68723839311917) (lf 1035951071677956148) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772459235) (lf 738668409583337486) (lf 15772459235) (lf 15772459235)) (node (lf 2105473) (lf 103365904662576) (lf 2105473) (lf 2105473))) (node (node (lf 125905424130211) (lf 117661167542358) (lf 125905424130211) (lf 125905424130211)) (node (lf 581699) (lf 882803942785318926) (lf 581699) (lf 581699)) (node (lf 62129722662957) (lf 96760244813844) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195157) (lf 990900775847329862) (lf 3195157) (lf 3195157))) (node (node (lf 1433647) (lf 864774695634173976) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1112497972228702268) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663525040) (lf 10335109146) (lf 140753663525040) (lf 140753663525040)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 131403519221903) (lf 95667980976172) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104422856248672278) (lf 1112511167039520838) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 108861986488346) (lf 2007157) (lf 2007157))) (node (node (lf 11745353871) (lf 3211649) (lf 11745353871) (lf 11745353871)) (node (lf 2023575) (lf 9372026945722454507560) (lf 2023575) (lf 2023575)) (node (lf 139103053766869) (lf 8781496932788888633356) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329366109) (lf 9445795905419894161444) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2080595991) (lf 125357412614188) (lf 2080595991) (lf 2080595991)) (node (lf 1135012671898681500) (lf 1144037463540351040) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 134706081079493) (lf 8781532962685419290638) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304358904033) (lf 8781650074967428808752) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11745419399) (lf 125359359549540) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489772093634) (lf 16576544788) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 69826572574823) (lf 990895278289027092) (lf 69826572574823) (lf 69826572574823)) (node (lf 3408169) (lf 1153042459476590672) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 62126769446953) (lf 109963646304314) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101255833) (lf 14764925020) (lf 15101255833) (lf 15101255833)) (node (lf 16980549845) (lf 129752707727386) (lf 16980549845) (lf 16980549845))) (node (node (lf 945853788618670227) (lf 10470121516) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622837) (lf 123159664312364) (lf 16711622837) (lf 16711622837)) (node (lf 12913288357382577635358) (lf 1071933684510752780) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 141304224522429) (lf 999906875724562474) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122608365592719) (lf 109964250480692) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 1144052857240010876) (lf 12819325087) (lf 12819325087)) (node (lf 127008828350631) (lf 8707863079980758712334) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195139) (lf 129754989428796) (lf 3195139) (lf 3195139))) (node (node (lf 101166882300070) (lf 1035953271707844708) (lf 101166882300070) (lf 101166882300070)) (node (lf 1794187) (lf 1071955127940530202) (lf 1794187) (lf 1794187)) (node (lf 140203773452463) (lf 1071965570347876372) (lf 140203773452463) (lf 140203773452463)) (node (lf 3391797) (lf 140752253354076) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3211631) (lf 188423) (lf 188423)) (node (lf 417827) (lf 864777994169057310) (lf 417827) (lf 417827)) (node (lf 1117015867253227672) (lf 76971182817292) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13872528070710259515448) (lf 96768029491236) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429708439) (lf 878307491057238046) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150620029082) (lf 1080987067549089838) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321437) (lf 1071934784021889038) (lf 15101321437) (lf 15101321437)) (node (lf 115457101795695841518534718) (lf 140746078945322) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11208532131) (lf 954870336271843392) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 98415686582284) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040960235) (lf 1153006175592333332) (lf 16040960235) (lf 16040960235)) (node (lf 3244301) (lf 120959433146436) (lf 3244301) (lf 3244301))) (node (node (lf 59927477723179) (lf 756690509506084888) (lf 59927477723179) (lf 59927477723179)) (node (lf 6107603027) (lf 120958292295722) (lf 6107603027) (lf 6107603027)) (node (lf 62129722499121) (lf 15972810772) (lf 62129722499121) (lf 62129722499121)) (lf 3178813))) (node (node (node (lf 106507) (lf 3473785) (lf 106507) (lf 106507)) (node (lf 1098979476296319140) (lf 109962437427240) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853147) (lf 882782497342308364) (lf 14832853147) (lf 14832853147)) (node (lf 17114833147) (lf 108862657576996) (lf 17114833147) (lf 17114833147))) (node (node (lf 120407194837147) (lf 1026927928699289640) (lf 120407194837147) (lf 120407194837147)) (node (lf 11658900736126696718380) (lf 9371972909123995729972) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 8634112179769926238370) (lf 78070694625294) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808625) (lf 8191237171017337569328) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 125906229436549) (lf 131954818023435) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 16577052686) (lf 1630403) (lf 1630403)) (node (lf 13429734148749317144620) (lf 5369053204) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162395) (lf 1071965570347958342) (lf 3162395) (lf 3162395))) (node (node (lf 61026184060971) (lf 7084387477402337886232) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327135043605) (lf 107764152664132) (lf 64327135043605) (lf 64327135043605)) (node (lf 811091) (lf 8191147086930162090010) (lf 811091) (lf 811091)) (lf 3162443))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 61027123585067) (lf 86871887937566) (lf 61027123585067) (lf 61027123585067)) (node (lf 12544308438262509764628) (lf 16577495108) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007251) (lf 103364428267546) (lf 2007251) (lf 2007251))) (node (node (lf 1171595) (lf 3391869) (lf 1171595) (lf 1171595)) (node (lf 1515687) (lf 900822191330246696) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 1071933684510441484) (lf 16846119067) (lf 16846119067)) (node (lf 17114816731) (lf 1062939679261327396) (lf 17114816731) (lf 17114816731))) (node (node (lf 8043618171440365453450) (lf 1116999921246863400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021045) (lf 1035951072080609338) (lf 139100906021045) (lf 139100906021045)) (node (lf 64328745918533) (lf 96766553096206) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889525313) (lf 8191246178216592326704) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1026919682161262724) (lf 139651399532611) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1459212463387459588) (lf 3422896148) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 139104396091627) (lf 140746078634004) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326235) (lf 122059079008326) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715618958) (lf 15033663532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967038103) (lf 1112519963132674118) (lf 14967038103) (lf 14967038103)) (node (lf 8389566565) (lf 999883785980477466) (lf 8389566565) (lf 8389566565))) (node (node (lf 1163404) (lf 878300893584719896) (lf 1163404) (lf 1163404)) (node (lf 3825639449) (lf 1144013269854748716) (lf 3825639449) (lf 3825639449)) (node (lf 139103053717661) (lf 8781532961585907662860) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852565098911132447113276) (lf 999895880608120874) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6375596055) (lf 138551552344108) (lf 6375596055) (lf 6375596055)) (node (lf 4228341807) (lf 9372062987713613070400) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260004) (lf 8781541969884674048014) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304224751809) (lf 8117450201319434911804) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 2751782949) (lf 131956429316208) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 129754385448980) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324271) (lf 990899676335603732) (lf 69826438324271) (lf 69826438324271)) (node (lf 3244331) (lf 15838576720) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 1409392645) (lf 1409392645)) (node (lf 11879702697) (lf 123158188490816) (lf 11879702697) (lf 11879702697)) (node (lf 16711950549) (lf 1062971569863491678) (lf 16711950549) (lf 16711950549)) (node (lf 9298276040562678857908) (lf 882795691481841700) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10182981044251920580612) (lf 107215269888064) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622825) (lf 138553498501164) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 8781650055176219508748) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131228) (lf 108857020432426) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581552427150) (lf 1116999922052169780) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9371810785588751483038) (lf 9372026971011221946454) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1108016365720617126) (lf 140747018862606) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326211) (lf 108864805060676) (lf 3326211) (lf 3326211))) (node (node (lf 90068884532267570048622602) (lf 1080990367493259366) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893165199) (lf 882803944261713956) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762097385646) (lf 129749620490260) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3359031) (lf 140753327095916) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 1466515) (lf 7084387480700872769566) (lf 1466515) (lf 1466515)) (node (lf 6376104027) (lf 1071933684510261260) (lf 6376104027) (lf 6376104027)) (node (lf 17249018041) (lf 103365099356196) (lf 17249018041) (lf 17249018041))) (node (node (lf 466969) (lf 1116999920575774750) (lf 466969) (lf 466969)) (node (lf 35738222026797) (lf 7896071253637961613364) (lf 35738222026797) (lf 35738222026797)) (node (lf 1859683) (lf 7231817309306648477710) (lf 1859683) (lf 1859683)) (node (lf 140204578824383) (lf 1071978764487606314) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 29140078370853) (lf 1026927930309902400) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933595545776) (lf 693632411363393550) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1126030764565946594) (lf 90165322481684) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3211535) (lf 8707863109667572662340) (lf 3211535) (lf 3211535))) (node (node (lf 33538393350157) (lf 123155772538904) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916691) (lf 1112496871911751728) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107185) (lf 7231862351899992031258) (lf 132507192107185) (lf 132507192107185)) (lf 3350935)))) (node (node (node (node (lf 155655) (lf 3293521) (lf 155655) (lf 155655)) (node (lf 91276186993368266130636814) (lf 1144001177240715294) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14832804037) (lf 1153057307447263300) (lf 14832804037) (lf 14832804037)) (node (lf 2056419) (lf 8191237158922709663770) (lf 2056419) (lf 2056419))) (node (node (lf 1206988890263601156) (lf 3359103) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466535) (lf 1144024267790204968) (lf 1466535) (lf 1466535)) (node (lf 1567320846287716436) (lf 792710505600253964) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9372081034554964132026) (lf 8781641061171104284708) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121508719730843) (lf 107214463729708) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472861) (lf 123158725656640) (lf 139101174472861) (lf 139101174472861)) (node (lf 13134604257418382426180) (lf 103363622961166) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 14167680482238152966208) (lf 999895880608383024) (lf 14167680482238152966208) (lf 14167680482238152966208))) (node (node (lf 6912548903) (lf 1080980466318344203) (lf 6912548903) (lf 6912548903)) (node (lf 954873085387358340) (lf 96765009592340) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131957302051044) (lf 990888681219162132) (lf 131957302051044) (lf 131957302051044)) (node (lf 3326241) (lf 130855172161606) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204363) (lf 3244381) (lf 1204363) (lf 1204363)) (node (lf 35737416622125) (lf 139648446742572) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798001593970114710) (lf 974928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 1153006175592775706) (lf 7852564533) (lf 7852564533))) (node (node (lf 1441932) (lf 123158389784600) (lf 1441932) (lf 1441932)) (node (lf 8120705081) (lf 1144016568389681196) (lf 8120705081) (lf 8120705081)) (node (lf 1135028616763703452) (lf 8191246158425383026700) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067180253) (lf 891816085010481194) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52228882915343) (lf 123158389964846) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 131956429357168) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820014244) (lf 1071934784022380558) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 141303956119745) (lf 8117459208518689669180) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 3825606697) (lf 138553498624124) (lf 3825606697) (lf 3825606697)) (node (lf 1486246157188874250) (lf 140754065293332) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 13503584177088541573166) (lf 1071964470836232212) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3440943) (lf 1153051255569743952) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630683653) (lf 3506535) (lf 4630683653) (lf 4630683653)) (node (lf 12953460905) (lf 131956428996720) (lf 12953460905) (lf 12953460905)) (node (lf 16711852185) (lf 17181892736) (lf 16711852185) (lf 16711852185)) (node (lf 974935) (lf 999889283538305060) (lf 974935) (lf 974935))) (node (node (lf 5838675991) (lf 117660831678550) (lf 5838675991) (lf 5838675991)) (node (lf 33539064422427) (lf 1144046255204073516) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202699579551) (lf 693632409685622798) (lf 140202699579551) (lf 140202699579551)) (node (lf 9335178535360133824700) (lf 1062958370958917674) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 19327877150) (lf 109964250529850) (lf 19327877150) (lf 19327877150)) (node (lf 4362575921) (lf 1135043460572610680) (lf 4362575921) (lf 4362575921)) (node (lf 7315742819) (lf 882790193923571732) (lf 7315742819) (lf 7315742819)) (node (lf 3211529) (lf 990899676335702084) (lf 3211529) (lf 3211529))) (node (node (lf 33538393350187) (lf 1117024657037197323) (lf 33538393350187) (lf 33538393350187)) (node (lf 22549495889) (lf 12013830180) (lf 22549495889) (lf 22549495889)) (node (lf 62129856946257) (lf 14764703764) (lf 62129856946257) (lf 62129856946257)) (lf 3506487))) (node (node (node (lf 13355901063) (lf 3473779) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 1080987066475347998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8255168603) (lf 84671790792716) (lf 8255168603) (lf 8255168603)) (node (lf 8389615723) (lf 8117450188125295378468) (lf 8389615723) (lf 8389615723))) (node (node (lf 50031738707987) (lf 878300894658461736) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723570860077) (lf 9298023803242437673012) (lf 68723570860077) (lf 68723570860077)) (node (lf 7181492323) (lf 8781343811501069385742) (lf 7181492323) (lf 7181492323)) (node (lf 9445881521099733975230) (lf 17180917802) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88253503491431971867082756) (lf 1135014321366990912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620096901296) (lf 98415820488718) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 59930565189677) (lf 1062939679260966932) (lf 59930565189677) (lf 59930565189677)) (node (lf 3326223) (lf 140750642741316) (lf 3326223) (lf 3326223))) (node (node (lf 59927477723173) (lf 8855193843688383250456) (lf 59927477723173) (lf 59927477723173)) (node (lf 8043744303020015894674) (lf 11812134960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990128) (lf 891797393312661530) (lf 132507124990128) (lf 132507124990128)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 131403519221927) (lf 864783497901375528) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653364932) (lf 990900775847247923) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1859763) (lf 9445615755937240875034) (lf 1859763) (lf 1859763))) (node (node (lf 1215988393071165446) (lf 3473791) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 2023615) (lf 1080987067146436648) (lf 2023615) (lf 2023615)) (node (lf 191323345494100) (lf 7305757406889440149516) (lf 191323345494100) (lf 191323345494100)) (node (lf 70926889492573) (lf 129753378816036) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 990895282651873420) (lf 13423370284) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697948) (lf 1080987068757049408) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681093) (lf 8191237152325639897102) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304359002305) (lf 120958090969136) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15503532199) (lf 1080981571400237142) (lf 15503532199) (lf 15503532199)) (node (lf 1468220762288046086) (lf 135802974158868) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1957999) (lf 1153018270220419092) (lf 1957999) (lf 1957999)) (node (lf 3260709) (lf 14764703824) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3162463) (lf 1597587) (lf 1597587)) (node (lf 35737416605737) (lf 1080962877085319220) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150809) (lf 999920075568562268) (lf 14430150809) (lf 14430150809)) (node (lf 16712114389) (lf 9445723842328297963546) (lf 16712114389) (lf 16712114389))) (node (node (lf 82814444134824463330082835) (lf 1134990677303123992) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526453) (lf 1116998268757737516) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 999876089399083020) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719069) (lf 891820483057057834) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105014032031887) (lf 1135014320159031342) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 1144039663100477540) (lf 12953575583) (lf 12953575583)) (node (lf 13208400238163494748198) (lf 8781641049076476379150) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 9482770506747171569856) (lf 120958896275516) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 828759099802173604) (lf 139653010251902) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794243) (lf 135800021450778) (lf 1794243) (lf 1794243)) (node (lf 132507192058031) (lf 999907975236206612) (lf 132507192058031) (lf 132507192058031)) (node (lf 3244337) (lf 9445732885811436437596) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 1080969475564880040) (lf 1144046257217454192) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16711753881) (lf 78074720927756) (lf 16711753881) (lf 16711753881)) (node (lf 2023639) (lf 7231916400593078714404) (lf 2023639) (lf 2023639))) (node (node (lf 14429659287) (lf 138551552606332) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559963) (lf 9150422825756193669166) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161129118) (lf 999877188910219278) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 69826438225983) (lf 655402) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2886000675) (lf 1135014320964337722) (lf 2886000675) (lf 2886000675)) (node (lf 8657575985) (lf 9372063014101892137072) (lf 8657575985) (lf 8657575985)) (node (lf 8255299691) (lf 10334978068) (lf 8255299691) (lf 8255299691)) (node (lf 3326217) (lf 1071964470836330564) (lf 3326217) (lf 3326217))) (node (node (lf 24741897609229) (lf 1135043458626453624) (lf 24741897609229) (lf 24741897609229)) (node (lf 22549495889) (lf 107764152565802) (lf 22549495889) (lf 22549495889)) (node (lf 62129856716849) (lf 1062971565098647572) (lf 62129856716849) (lf 62129856716849)) (lf 3440955))) (node (node (node (lf 145138219270148) (lf 3375481) (lf 145138219270148) (lf 145138219270148)) (node (lf 134702859460773) (lf 810740295393443880) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967087323) (lf 738667310071709708) (lf 14967087323) (lf 14967087323)) (node (lf 8523833435) (lf 8781532974780047196196) (lf 8523833435) (lf 8523833435))) (node (node (lf 10404369013426299748362) (lf 963877533915988008) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 68723570810925) (lf 1080987067951743028) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772475619) (lf 90169483231246) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841401) (lf 9445579739234849751088) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125906229436579) (lf 15034024131) (lf 125906229436579) (lf 125906229436579)) (node (lf 680003) (lf 990890333842407438) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 103358119886868) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227925) (lf 999907975236288582) (lf 3227925) (lf 3227925))) (node (node (lf 26941189349415) (lf 109961363685400) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045637) (lf 990895278289027123) (lf 64327672045637) (lf 64327672045637)) (node (lf 958547) (lf 1071941381091835930) (lf 958547) (lf 958547)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 131403384938639) (lf 98966515908652) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419007622332438) (lf 13288128563) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389599349) (lf 8707755000186771390490) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892837519) (lf 3309953) (lf 13892837519) (lf 13892837519)) (node (lf 9076653869361316282518) (lf 837768490630152236) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053766813) (lf 7305793435686459179020) (lf 139103053766813) (lf 139103053766813)) (node (lf 68726792364093) (lf 9445804912619148918820) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2080595983) (lf 126456924258348) (lf 2080595983) (lf 2080595983)) (node (lf 4362592315) (lf 9150666030031676768320) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 9445615749340171108366) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358904001) (lf 129754184122416) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15503581351) (lf 126458871177318) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 122057803939860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856897071) (lf 12616957972) (lf 62129856897071) (lf 62129856897071)) (node (lf 3424553) (lf 14898937936) (lf 3424553) (lf 3424553)))) (node (node (node (lf 106501) (lf 3342687) (lf 106501) (lf 106501)) (node (lf 11216124826914795126824) (lf 123157785837626) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16711868617) (lf 16577691740) (lf 16711868617) (lf 16711868617)) (node (lf 16980549813) (lf 130852219371546) (lf 16980549813) (lf 16980549813))) (node (node (lf 29138736029715) (lf 10469531692) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953526441) (lf 1144031961552699436) (lf 12953526441) (lf 12953526441)) (node (lf 1576329145188302878) (lf 1152998479011381260) (lf 1576329145188302878) (lf 1576329145188302878)) (node (lf 139104664527069) (lf 13153894442) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 855771350710796430) (lf 954870335466537012) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325179) (lf 1080987070099226708) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 8781650056275731136526) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227907) (lf 130854501072956) (lf 3227907) (lf 3227907))) (node (node (lf 101166882300068) (lf 1080989267981631588) (lf 101166882300068) (lf 101166882300068)) (node (lf 1925259) (lf 98417296883748) (lf 1925259) (lf 1925259)) (node (lf 9372026984762366017742) (lf 1153030364848504852) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3424565) (lf 9445795936206219739228) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 417811) (lf 109961766338590) (lf 417811) (lf 417811)) (node (lf 1117010369560772760) (lf 990868890009632780) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1693419988264583224) (lf 9445525689442251440164) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1253401) (lf 109964250300446) (lf 1253401) (lf 1253401)) (node (lf 1126003273486450842) (lf 1144037462332391470) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345490653) (lf 1152999578522517518) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985951) (lf 999920069864292394) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15235063971) (lf 963877535526600768) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 135799081926668) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906726115) (lf 90162772344852) (lf 15906726115) (lf 15906726115)) (node (lf 3260685) (lf 8707854102468317904964) (lf 3260685) (lf 3260685))) (node (node (lf 59926403964941) (lf 85772107874328) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107619411) (lf 135804450734122) (lf 6107619411) (lf 6107619411)) (node (lf 70926083956785) (lf 17180917780) (lf 70926083956785) (lf 70926083956785)) (lf 3195197))) (node (node (node (lf 122891) (lf 3539321) (lf 122891) (lf 122891)) (node (lf 1098981675319574692) (lf 123156576960552) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967070931) (lf 891789696731267084) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 8781541981979301953572) (lf 16980599019) (lf 16980599019))) (node (node (lf 120407194820755) (lf 1035935127954047016) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115557187765) (lf 9372026952319524274228) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 9529802766) (lf 1876069) (lf 1876069)) (node (lf 70927023808577) (lf 107763951239216) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 810740302977712260) (lf 131954818703472) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1728707) (lf 1112518859862933518) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314407980) (lf 120952453414932) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195163) (lf 1153030364848586822) (lf 3195163) (lf 3195163))) (node (node (lf 61026184060943) (lf 1144024266716463128) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262509879364) (lf 999906881429028932) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 111830139851395718072385586) (lf 96767358402586) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 61026049810447) (lf 123155906789406) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832804051) (lf 1062957276212330564) (lf 14832804051) (lf 14832804051)) (node (lf 2007219) (lf 8781496940485470027802) (lf 2007219) (lf 2007219))) (node (node (lf 1269899) (lf 3416479) (lf 1269899) (lf 1269899)) (node (lf 1515671) (lf 1008908582387138600) (lf 1515671) (lf 1515671)) (node (lf 9224371956933029675162) (lf 1152998479011069964) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816699) (lf 1071946878650286116) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043618172539877081226) (lf 1135014319756378152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100906021021) (lf 1080987068354396218) (lf 139100906021021) (lf 139100906021021)) (node (lf 64328745918501) (lf 7231970431693979353102) (lf 64328745918501) (lf 64328745918501)) (node (lf 70926621089857) (lf 108863462883376) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 1026919682362613892) (lf 139651400097918) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1459221259480481796) (lf 12012830740) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104127639781) (lf 882802288551657492) (lf 139104127639781) (lf 139104127639781)) (node (lf 3178785) (lf 8781650087062056714310) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 131951865233452) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430036119) (lf 135804584968272) (lf 14430036119) (lf 14430036119)) (node (lf 8389566549) (lf 10335420442) (lf 8389566549) (lf 8389566549))) (node (node (lf 11812323468) (lf 878307490654584856) (lf 11812323468) (lf 11812323468)) (node (lf 8120639541) (lf 864793387331960876) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520916) (lf 9445615748240659480588) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224768237) (lf 11811553322) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 4228112399) (lf 139651063988268) (lf 4228112399) (lf 4228112399)) (node (lf 4228341791) (lf 9372081002112122585152) (lf 4228341791) (lf 4228341791)) (node (lf 1062975421309026468) (lf 990869989521752078) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 141304224686305) (lf 107764756545596) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 3288670247) (lf 136354475368568) (lf 3288670247) (lf 3288670247)) (node (lf 13490503876) (lf 135805524606996) (lf 13490503876) (lf 13490503876)) (node (lf 69826438291503) (lf 999906875724562452) (lf 69826438291503) (lf 69826438291503)) (node (lf 3309867) (lf 15972810832) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 2483134469) (lf 2483134469)) (node (lf 12953460911) (lf 1080969474155085888) (lf 12953460911) (lf 12953460911)) (node (lf 15101239449) (lf 15839158380) (lf 15101239449) (lf 15101239449)) (node (lf 991351) (lf 891802890870800420) (lf 991351) (lf 991351))) (node (node (lf 10182981059645284720658) (lf 13423050891) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 16711622809) (lf 139653010145324) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612375) (lf 129751768203276) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345131196) (lf 990900775847247914) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4362330137) (lf 1135014320561684532) (lf 4362330137) (lf 4362330137)) (node (lf 1581121) (lf 1117024664016584816) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 84665214124052) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 8707755023276515573828) (lf 3547567) (lf 3547567))) (node (node (lf 90068884532266470469812234) (lf 1117019164512288870) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040845519) (lf 990882084149420068) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 130849266335764) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3408183) (lf 140753461313646) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134610055) (lf 3359091) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 9371783745845017919518) (lf 1482805) (lf 1482805)) (node (lf 6241869907) (lf 1152998479010889740) (lf 6241869907) (lf 6241869907)) (node (lf 1153058410315284664) (lf 8781496945983028166692) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12349284502) (lf 107213658357800) (lf 12349284502) (lf 12349284502)) (node (lf 68723839311931) (lf 1008911881727377460) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913040483) (lf 693632413309550606) (lf 6913040483) (lf 6913040483)) (node (lf 140203773386943) (lf 1153043558988234794) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528357437477) (lf 1035935129564659776) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231151800) (lf 806229005224329230) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941613) (lf 990882084149297172) (lf 1941613) (lf 1941613)) (node (lf 3244303) (lf 8781650085962545086532) (lf 3244303) (lf 3244303))) (node (node (lf 59927477755949) (lf 1080949682677350424) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698602707) (lf 1112497971423395888) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363505) (lf 738675006653104154) (lf 141303419363505) (lf 141303419363505)) (lf 3522881)))) (node (node (node (node (lf 286727) (lf 3342673) (lf 286727) (lf 286727)) (node (lf 91277957943850287122169894) (lf 92369446076456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443482325) (lf 108863664291910) (lf 16443482325) (lf 16443482325)) (node (lf 2056403) (lf 107762474844186) (lf 2056403) (lf 2056403))) (node (node (lf 10537246853) (lf 3383707) (lf 10537246853) (lf 10537246853)) (node (lf 1466519) (lf 8855392010868080934952) (lf 1466519) (lf 1466519)) (node (lf 191321265094740) (lf 96766418878476) (lf 191321265094740) (lf 191321265094740)) (node (lf 2072701) (lf 9445723847825856102436) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730829) (lf 102263909990444) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905971869) (lf 1080973874617516096) (lf 139100905971869) (lf 139100905971869)) (node (lf 13134604257418382426148) (lf 8781496933888400261134) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141304359002361) (lf 11811815472) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6912532515) (lf 1080980471888609364) (lf 6912532515) (lf 6912532515)) (node (lf 1026930679425286276) (lf 103366105989140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 138554573168874) (lf 999895880608120852) (lf 138554573168874) (lf 138554573168874)) (node (lf 3391779) (lf 140750776959046) (lf 3391779) (lf 3391779)))) (node (node (node (lf 1335435) (lf 3277149) (lf 1335435) (lf 1335435)) (node (lf 35737416622121) (lf 837768497206870068) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101255893) (lf 2023504) (lf 15101255893) (lf 15101255893)) (node (lf 7852433461) (lf 8191345245313766752282) (lf 7852433461) (lf 7852433461))) (node (node (lf 1204243) (lf 1026927927625547800) (lf 1204243) (lf 1204243)) (node (lf 3825541145) (lf 109964048203820) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232471708) (lf 108861046964236) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067180221) (lf 990895278289027114) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52228882882575) (lf 1026927929101942830) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 136354475868280) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 1152999578523009038) (lf 1892455) (lf 1892455)) (node (lf 141303419248833) (lf 108864268189756) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10920724719606218145828) (lf 138553498501187) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695939) (lf 806234503587856410) (lf 1695939) (lf 1695939)) (node (lf 13503584177088541540398) (lf 1153029265336860692) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3457327) (lf 1153052355081388112) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630814725) (lf 3539303) (lf 4630814725) (lf 4630814725)) (node (lf 132504104607913) (lf 136354475507832) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711950537) (lf 1153057310265835630) (lf 16711950537) (lf 16711950537)) (node (lf 2040055) (lf 11006197796) (lf 2040055) (lf 2040055))) (node (node (lf 5838725143) (lf 15033983132) (lf 5838725143) (lf 5838725143)) (node (lf 67623924883483) (lf 1135043453861691436) (lf 67623924883483) (lf 67623924883483)) (node (lf 9371954918371161194702) (lf 78068144308238) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872510601273245884) (lf 1071965570347876394) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 19327877144) (lf 123158390063162) (lf 19327877144) (lf 19327877144)) (node (lf 70922862567473) (lf 1144050659827368056) (lf 70922862567473) (lf 70922862567473)) (node (lf 8255283307) (lf 891797393312530452) (lf 8255283307) (lf 8255283307)) (node (lf 3227913) (lf 999906875724660804) (lf 3227913) (lf 3227913))) (node (node (lf 26941055131661) (lf 1117024662070427760) (lf 26941055131661) (lf 26941055131661)) (node (lf 2752593) (lf 11006828580) (lf 2752593) (lf 2752593)) (node (lf 62129856946225) (lf 1071977664975962132) (lf 62129856946225) (lf 62129856946225)) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3506547) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 1144037461258649630) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376087579) (lf 8707556834106585333772) (lf 6376087579) (lf 6376087579)) (node (lf 8389615707) (lf 8191237164420267802660) (lf 8389615707) (lf 8389615707))) (node (node (lf 10404224882845061103626) (lf 878307491728326696) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738221977645) (lf 9371810779537410097204) (lf 35738221977645) (lf 35738221977645)) (node (lf 6913024035) (lf 9445426598155821203470) (lf 6913024035) (lf 6913024035)) (node (lf 9445881518900173848766) (lf 1153051255569743914) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88255274378863047984037892) (lf 1144021520621748288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 846775145766289422) (lf 1597507) (lf 1597507)) (node (lf 68726792478765) (lf 1071946878649925652) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391763) (lf 9445795923012080205892) (lf 3391763) (lf 3391763))) (node (node (lf 59926403915789) (lf 810731499300421656) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 16577331248) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837104) (lf 84667764391962) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3227973)))) (node (node (node (node (lf 548899) (lf 3473749) (lf 548899) (lf 548899)) (node (lf 105015240155279) (lf 123156577878056) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 990900777659367494) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 891797393983979546) (lf 1728691) (lf 1728691))) (node (node (lf 1215997189164187654) (lf 3506559) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1368215) (lf 1144037461929738280) (lf 1368215) (lf 1368215)) (node (lf 139103322218715) (lf 8117414146134136815628) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492541) (lf 130852890460196) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 120958896808076) (lf 116561319460908) (lf 120958896808076) (lf 120958896808076)) (node (lf 1135012671898730652) (lf 1117015865776078912) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 130307497681061) (lf 107761669537806) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358969569) (lf 8781641067768174051376) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11745419427) (lf 1117010368419266646) (lf 11745419427) (lf 11745419427)) (node (lf 1468229558381068294) (lf 5369126932) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 69826572574827) (lf 882808885621522452) (lf 69826572574827) (lf 69826572574827)) (node (lf 3309861) (lf 1062970465587003472) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 3211615) (lf 1597603) (lf 1597603)) (node (lf 62125695672361) (lf 1135006072613863476) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101255881) (lf 14764703795) (lf 15101255881) (lf 15101255881)) (node (lf 16712114357) (lf 122056126218266) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403111059) (lf 107212988186654) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 1135012667535654956) (lf 12416622761) (lf 12416622761)) (node (lf 1576329145188302934) (lf 9395896332) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 141304224653533) (lf 107757508788266) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606218076303) (lf 1144021519413788718) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 1144040762612105318) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 9445723835731228196878) (lf 131407143526599) (lf 131407143526599)) (node (lf 9482770506746634698944) (lf 8781641074365243818044) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 828759099802173604) (lf 139653010145347) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925315) (lf 990890334647713818) (lf 1925315) (lf 1925315)) (node (lf 140203907735727) (lf 13288128532) (lf 140203907735727) (lf 140203907735727)) (node (lf 3309873) (lf 129757136912476) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3260781) (lf 1105927) (lf 1105927)) (node (lf 434227) (lf 1135043456009207928) (lf 434227) (lf 434227)) (node (lf 1117015867253227720) (lf 882782497342128140) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2039929) (lf 7305703376888051138596) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 139651064234110) (lf 10671546515) (lf 10671546515)) (node (lf 855787295844221082) (lf 8855301942174068244526) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918370892693662) (lf 9529622542) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747966) (lf 129749620490282) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6644129827) (lf 1144021520219095098) (lf 6644129827) (lf 6644129827)) (node (lf 96718788228421268288241712) (lf 9372081028500401651824) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449960491) (lf 1062934181702746132) (lf 7449960491) (lf 7449960491)) (node (lf 3178765) (lf 1153029265336959044) (lf 3178765) (lf 3178765))) (node (node (lf 59926403964965) (lf 1144050657881211000) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 107760126033962) (lf 1728595) (lf 1728595)) (node (lf 70926084186193) (lf 1071978764487606292) (lf 70926084186193) (lf 70926084186193)) (lf 3473723))) (node (node (node (lf 145138219417606) (lf 3408249) (lf 145138219417606) (lf 145138219417606)) (node (lf 9002857885867424759972) (lf 837761893560320040) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853203) (lf 90169349013516) (lf 14832853203) (lf 14832853203)) (node (lf 8523833403) (lf 891802891542118436) (lf 8523833403) (lf 8523833403))) (node (node (lf 85232590957989897410068490) (lf 123156577148968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11658630518499585720364) (lf 1144037462735044660) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 15504007331) (lf 846754799298101262) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841393) (lf 7305793455477668479024) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 125906229469349) (lf 125357748936804) (lf 125906229469349) (lf 125906229469349)) (node (lf 811075) (lf 1112511163281424398) (lf 811075) (lf 811075)) (node (lf 68726792429613) (lf 107756703268884) (lf 68726792429613) (lf 68726792429613)) (node (lf 3277077) (lf 13288210502) (lf 3277077) (lf 3277077))) (node (node (lf 34637904994347) (lf 1080947480969183256) (lf 34637904994347) (lf 34637904994347)) (node (lf 51132995510293) (lf 999902483382517820) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007715) (lf 7231916395095520575514) (lf 1007715) (lf 1007715)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 131404458745999) (lf 102265050841132) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038163) (lf 13289021510) (lf 14967038163) (lf 14967038163)) (node (lf 8121131109) (lf 8781541976481743814682) (lf 8121131109) (lf 8121131109))) (node (node (lf 13892968591) (lf 13423370251) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 864790088797028396) (lf 1515577) (lf 1515577)) (node (lf 139103322218709) (lf 882782498147827724) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658419804) (lf 882802288551657514) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4228112411) (lf 131948912074796) (lf 4228112411) (lf 4228112411)) (node (lf 4362592303) (lf 9298239982621621616704) (lf 4362592303) (lf 4362592303)) (node (lf 130307497435301) (lf 8117459183229922230286) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304358772929) (lf 130853695766576) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15503515783) (lf 131956428636171) (lf 15503515783) (lf 15503515783)) (node (lf 8486430125394151096454) (lf 417812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826572574767) (lf 1071960072789655572) (lf 69826572574767) (lf 69826572574767)) (node (lf 3457321) (lf 1062971565098647632) (lf 3457321) (lf 3457321)))) (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (node (lf 11216124835161333678124) (lf 1080966175620202554) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430052505) (lf 1071977665580089436) (lf 14430052505) (lf 14430052505)) (node (lf 16443547861) (lf 140747824168986) (lf 16443547861) (lf 16443547861))) (node (node (lf 46730922074131) (lf 13087506476) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526425) (lf 125359358771244) (lf 12953526425) (lf 12953526425)) (node (lf 1576329145188270110) (lf 120955675049996) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 139104664527037) (lf 1062957271447273514) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999886538786652302) (lf 123158390014004) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 9372026969911710318676) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846534) (lf 9445732842930482954254) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3252619) (lf 140750105870396) (lf 3252619) (lf 3252619))) (node (node (lf 32438747504683) (lf 1117018065000661092) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173398139018) (lf 1112485875990003748) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 9372026984762366017710) (lf 120952453726228) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3473717) (lf 129757271130206) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (node (lf 1482931) (lf 123155905871902) (lf 1482931) (lf 1482931)) (node (lf 1117015867253129368) (lf 999876089398591500) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1693423836756623416) (lf 7231970443788607258660) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 204823) (lf 123155906060318) (lf 204823) (lf 204823)) (node (lf 1126004372998078618) (lf 9372026949020989390894) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248821471) (lf 6051225688587089690638) (lf 17248821471) (lf 17248821471)) (node (lf 141304358887647) (lf 14764703786) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1017911383462019235) (lf 123158188351552) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197728433) (lf 12013633548) (lf 141300197728433) (lf 141300197728433)) (node (lf 16846266603) (lf 846766893925957652) (lf 16846266603) (lf 16846266603)) (node (lf 3293453) (lf 8781641078763290329156) (lf 3293453) (lf 3293453))) (node (node (lf 33538393350181) (lf 837755302798901272) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107586579) (lf 122057803939882) (lf 6107586579) (lf 6107586579)) (node (lf 13577380161132323242032) (lf 1153051255569743892) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3244349))) (node (node (node (lf 221195) (lf 3187075) (lf 221195) (lf 221195)) (node (lf 93696104730989123072213014) (lf 1080956277062205480) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 76971182997516) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 990882084149657636) (lf 16980599003) (lf 16980599003))) (node (node (lf 6862900449933387776138) (lf 1080956277062172683) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557187741) (lf 8855301948771138011194) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930162520133) (lf 1062927584633110542) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023743041) (lf 8707746005082144538672) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1026919682362613922) (lf 136352865214584) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1859779) (lf 98416625664020) (lf 1859779) (lf 1859779)) (node (lf 13429788191944845590572) (lf 122052099260436) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244315) (lf 120959567364166) (lf 3244315) (lf 3244315))) (node (node (lf 25841409253391) (lf 1080987066072694808) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544200348022960848916) (lf 13153894451) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023669) (lf 9445525683944693301274) (lf 2023669) (lf 2023669)) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 61026049777679) (lf 1026907586928869406) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916741) (lf 1112518863486812228) (lf 14295916741) (lf 14295916741)) (node (lf 2056439) (lf 7305793443383040573466) (lf 2056439) (lf 2056439))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 2023609) (lf 1008911880922071080) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 7231916387398939181068) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 1153011673150914596) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186381) (lf 1144021519011135528) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138589) (lf 1144037463137697850) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930162274341) (lf 7305757407988951777294) (lf 59930162274341) (lf 59930162274341)) (node (lf 14167680482238421467248) (lf 9445624775231123537968) (lf 14167680482238421467248) (lf 14167680482238421467248))) (node (node (lf 1368103) (lf 123159530987604) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 16576233492) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091621) (lf 891809487940616212) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211553) (lf 9445732873716808532038) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 136349911810092) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 655411) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 1062934181703188506) (lf 8389566517) (lf 8389566517))) (node (node (lf 11812323468) (lf 109964250251288) (lf 11812323468) (lf 11812323468)) (node (lf 4362543145) (lf 123157785034796) (lf 4362543145) (lf 4362543145)) (node (lf 1008927827197329564) (lf 891789697402585100) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224768221) (lf 1153018270220419114) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6375596047) (lf 878307492130979886) (lf 6375596047) (lf 6375596047)) (node (lf 8523341883) (lf 1144030867007455316) (lf 8523341883) (lf 8523341883)) (node (lf 1099004218327990436) (lf 999877188910710798) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 141304224555201) (lf 8781532987974186729532) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 3288670245) (lf 136354475827320) (lf 3288670245) (lf 3288670245)) (node (lf 745539) (lf 140746078707732) (lf 745539) (lf 745539)) (node (lf 13503584177088541573222) (lf 13153894420) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3326251) (lf 17180917840) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 4630618117) (lf 4630618117)) (node (lf 132504104607919) (lf 1144019868938387520) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711852233) (lf 16577822828) (lf 16711852233) (lf 16711852233)) (node (lf 1040503) (lf 90165322530852) (lf 1040503) (lf 1040503))) (node (node (lf 10182981059645284720644) (lf 13423370396) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9150449853405299277976) (lf 1117024657037197356) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 122610245099679) (lf 130851279847436) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345000124) (lf 999907975236206634) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 158333969612824) (lf 1144021519816441908) (lf 158333969612824) (lf 158333969612824)) (node (lf 8657575999) (lf 1135039062526099568) (lf 8657575999) (lf 8657575999)) (node (lf 1925227) (lf 792718200033984532) (lf 1925227) (lf 1925227)) (node (lf 3383707) (lf 8781541999571487998020) (lf 3383707) (lf 3383707))) (node (node (lf 90068884532267569981440010) (lf 1135033563021803622) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972559) (lf 990890335318802468) (lf 14966972559) (lf 14966972559)) (node (lf 1974385) (lf 140746078945300) (lf 1974385) (lf 1974385)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3391859) (lf 11208351879) (lf 11208351879)) (node (lf 33538661720085) (lf 1008911880250982430) (lf 33538661720085) (lf 33538661720085)) (node (lf 8255152219) (lf 7305604284502109274124) (lf 8255152219) (lf 8255152219)) (node (lf 2056315) (lf 7305793448880598712356) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 878297596123529256) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 8412580087702768582708) (lf 33539064504365) (lf 33539064504365)) (node (lf 7181475939) (lf 84671925010446) (lf 7181475939) (lf 7181475939)) (node (lf 9445881521099734106334) (lf 15838576682) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894308389) (lf 1080971125838446656) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231151792) (lf 693632415926796302) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 68727060930667) (lf 999889283538255892) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260687) (lf 129755526299716) (lf 3260687) (lf 3260687))) (node (node (lf 59926672416781) (lf 756688303235072024) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 11811577904) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347121) (lf 90170288537626) (lf 141303419347121) (lf 141303419347121)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3375445) (lf 548871) (lf 548871)) (node (lf 91277957943850287122137102) (lf 783718704608559144) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443416773) (lf 108859637760070) (lf 16443416773) (lf 16443416773)) (node (lf 2056371) (lf 8707745992987516633114) (lf 2056371) (lf 2056371))) (node (node (lf 85771370446980) (lf 3408255) (lf 85771370446980) (lf 85771370446980)) (node (lf 1564839) (lf 8855401018067335692328) (lf 1564839) (lf 1564839)) (node (lf 191323345494106) (lf 8781442889593360089100) (lf 191323345494106) (lf 191323345494106)) (node (lf 70926889607277) (lf 122056797306916) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 103364630364300) (lf 107214866432044) (lf 103364630364300) (lf 103364630364300)) (node (lf 864795044787683484) (lf 1144024269400817728) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 13134604253569890156580) (lf 7305793436785970806798) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 141304359002353) (lf 1071953475720052784) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6912598055) (lf 1135023667417153620) (lf 6912598055) (lf 6912598055)) (node (lf 1026937276495052932) (lf 135802302988308) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 138554371817700) (lf 11811553300) (lf 138554371817700) (lf 138554371817700)) (node (lf 3195173) (lf 8781713137456840015942) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3293533) (lf 1597579) (lf 1597579)) (node (lf 62125695688745) (lf 864790094971142196) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430150857) (lf 130853897093200) (lf 14430150857) (lf 14430150857)) (node (lf 16980582645) (lf 120956614574106) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812111379) (lf 1080971123154092056) (lf 1812111379) (lf 1812111379)) (node (lf 8120639529) (lf 123158187737132) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 8781541968785162420236) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 12616957994) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 52231030431759) (lf 1080971124630487086) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953575611) (lf 138553499123836) (lf 12953575611) (lf 12953575611)) (node (lf 13208400242012121219142) (lf 8191345238716696985614) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 9482770506747171700960) (lf 8781541995173441486908) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 97318121824421) (lf 138553499082876) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794255) (lf 98416625795098) (lf 1794255) (lf 1794255)) (node (lf 132507192090855) (lf 108857020432404) (lf 132507192090855) (lf 132507192090855)) (node (lf 3178801) (lf 122060555403356) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 16174686377) (lf 138553498763388) (lf 16174686377) (lf 16174686377)) (node (lf 15101141145) (lf 7231763265011608305676) (lf 15101141145) (lf 15101141145)) (node (lf 2089207) (lf 1071946878649974820) (lf 2089207) (lf 2089207))) (node (node (lf 10268893331) (lf 131954482839664) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665770) (lf 1144050653250650156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8265145767599913156766) (lf 846754799297921038) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2089087) (lf 120952453726250) (lf 2089087) (lf 2089087))) (node (node (lf 1335331) (lf 1080971125435793466) (lf 1335331) (lf 1335331)) (node (lf 8657575997) (lf 1144052858850623612) (lf 8657575997) (lf 8657575997)) (node (lf 7315742763) (lf 84667764260884) (lf 7315742763) (lf 7315742763)) (node (lf 3260681) (lf 13153992772) (lf 3260681) (lf 3260681))) (node (node (lf 59926672416811) (lf 1135039060579942512) (lf 59926672416811) (lf 59926672416811)) (node (lf 22549495889) (lf 16577232932) (lf 22549495889) (lf 22549495889)) (node (lf 70926084202577) (lf 1153042459476590612) (lf 70926084202577) (lf 70926084202577)) (lf 3359035))) (node (node (node (lf 1188972293469028356) (lf 3539315) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 93091568007182266614972436) (lf 9372026940224896368670) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107586587) (lf 7231862344203410636812) (lf 6107586587) (lf 6107586587)) (node (lf 8389615675) (lf 107763145932836) (lf 8389615675) (lf 8389615675))) (node (node (lf 10404368998033136959498) (lf 109964250382376) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 68723839311925) (lf 1144024268595511348) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504023779) (lf 7231862345302922264590) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 7305757426680649449520) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414894044026257412) (lf 116561655914580) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 1112492471583473678) (lf 565315) (lf 565315)) (node (lf 68727060930661) (lf 1153011673150554132) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178773) (lf 9445804930211334963268) (lf 3178773) (lf 3178773))) (node (node (lf 59927477723149) (lf 837753097467297816) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995625029) (lf 891816085010481203) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663541424) (lf 999883785980166170) (lf 140753663541424) (lf 140753663541424)) (lf 3260741)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131404458762415) (lf 1144006674798854184) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232641470535) (lf 1112510067527876678) (lf 52232641470535) (lf 52232641470535)) (node (lf 9224480056518695862450) (lf 8117459189826991996954) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1215997190170861578) (lf 3539327) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 2023591) (lf 8855464068462118993960) (lf 2023591) (lf 2023591)) (node (lf 123709890977949) (lf 103363488743436) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889361469) (lf 140748495257636) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1302559) (lf 15033983020) (lf 1302559) (lf 1302559)) (node (lf 1135011022429913244) (lf 1135030264285593664) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 125909316706469) (lf 8707745986390446866446) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304358969537) (lf 122057602613296) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15503515811) (lf 1135024766928781398) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520135) (lf 7986610196) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129856929839) (lf 891816085010481172) (lf 62129856929839) (lf 62129856929839)) (node (lf 3375401) (lf 1071977664975962192) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62126769446957) (lf 864793393506025530) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711950551) (lf 14765416540) (lf 16711950551) (lf 16711950551)) (node (lf 16980549861) (lf 8781650062872800903194) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 107213659275304) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 1144019866924613676) (lf 12416622745) (lf 12416622745)) (node (lf 1576312102422495262) (lf 1062926485121794060) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 141304224653501) (lf 990899676335603754) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122606218043535) (lf 878307492533633076) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 1144046260170244208) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526567) (lf 122055320911886) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162371) (lf 122058407919676) (lf 3162371) (lf 3162371))) (node (node (lf 96768366002340) (lf 139653010710654) (lf 96768366002340) (lf 96768366002340)) (node (lf 1925339) (lf 12013748250) (lf 1925339) (lf 1925339)) (node (lf 140203773485287) (lf 1062958370958917652) (lf 140203773485287) (lf 140203773485287)) (node (lf 3375413) (lf 130856648556636) (lf 3375413) (lf 3375413)))) (node (node (node (lf 122887) (lf 3309933) (lf 122887) (lf 122887)) (node (lf 483379) (lf 837756396002181150) (lf 483379) (lf 483379)) (node (lf 1008923978503880856) (lf 891789696731086860) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1693423836756623476) (lf 792723699739787300) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14429642899) (lf 878294296917508126) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065261234) (lf 1144024268192858158) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371950412022486253726) (lf 1062927584632930318) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 130849266335786) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 87650737709102135901454371) (lf 109964250579008) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115691421873) (lf 9372081032898448162936) (lf 106115691421873) (lf 106115691421873)) (node (lf 8255266859) (lf 1071941381091704852) (lf 8255266859) (lf 8255266859)) (node (lf 3195149) (lf 8191345268403510935620) (lf 3195149) (lf 3195149))) (node (node (lf 33538124898317) (lf 1144052856904466556) (lf 33538124898317) (lf 33538124898317)) (node (lf 5839167571) (lf 120952453488682) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186161) (lf 15838576660) (lf 70926084186161) (lf 70926084186161)) (lf 3522875))) (node (node (node (lf 145138219417604) (lf 3449251) (lf 145138219417604) (lf 145138219417604)) (node (lf 1098981675520925874) (lf 864783491727196200) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16846135515) (lf 8781388846397831544844) (lf 16846135515) (lf 16846135515)) (node (lf 8255135803) (lf 8117459195324550135844) (lf 8255135803) (lf 8255135803))) (node (node (lf 102815008792731) (lf 123158389915688) (lf 102815008792731) (lf 102815008792731)) (node (lf 11658900736126696767532) (lf 9150611980239078457396) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15772442787) (lf 882783596853936142) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841345) (lf 882802289357127728) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125905424130181) (lf 126457260564582) (lf 125905424130181) (lf 125905424130181)) (node (lf 1614019) (lf 12013649934) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408036) (lf 108856349114388) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326229) (lf 1062958370958999622) (lf 3326229) (lf 3326229))) (node (node (lf 26941189349391) (lf 6862999526919656341528) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327672045589) (lf 1112497972765573188) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007699) (lf 792718202181648410) (lf 1007699) (lf 1007699)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 855780697969049742) (lf 105563585773612) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430134471) (lf 13288529990) (lf 14430134471) (lf 14430134471)) (node (lf 8121131093) (lf 9445624763136495632410) (lf 8121131093) (lf 8121131093))) (node (node (lf 7600842271574514024582) (lf 107212853936152) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362543157) (lf 123157382332460) (lf 4362543157) (lf 4362543157)) (node (lf 123709890928797) (lf 8191237151226128269324) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419772) (lf 891809487940616234) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6375596059) (lf 131954482479148) (lf 6375596059) (lf 6375596059)) (node (lf 4362592287) (lf 9372026958916594040896) (lf 4362592287) (lf 4362592287)) (node (lf 134705543946405) (lf 108861181181966) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304224751857) (lf 140749300564016) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8486285992611741450374) (lf 131956428857456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 974868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438324327) (lf 891820483057057812) (lf 69826438324327) (lf 69826438324327)) (node (lf 3162411) (lf 1071978764487606352) (lf 3162411) (lf 3162411)))) (node (node (node (lf 303109) (lf 3375461) (lf 303109) (lf 303109)) (node (lf 11216124835161333661736) (lf 1116994972639232058) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16711868569) (lf 1153057309057876060) (lf 16711868569) (lf 16711868569)) (node (lf 16443547829) (lf 792723697592254500) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801155093) (lf 107214464581684) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711688377) (lf 131956428636204) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 122055186694156) (lf 123710025195679) (lf 123710025195679)) (node (lf 139104664395965) (lf 1071964470836232234) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 999903581552459926) (lf 1026927929504596020) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 1080987070233444438) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720846502) (lf 129751902421006) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293443) (lf 8117459212916736180292) (lf 3293443) (lf 3293443))) (node (node (lf 90067113590792198824411146) (lf 1135032463510175844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 846766893926080548) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 122052099571732) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506485) (lf 130856782774366) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1543626759) (lf 3342703) (lf 1543626759) (lf 1543626759)) (node (lf 1532083) (lf 1144001175226777630) (lf 1532083) (lf 1532083)) (node (lf 1117015867118911640) (lf 9395404812) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249018101) (lf 7305757420083579682852) (lf 17249018101) (lf 17249018101))) (node (node (lf 204821) (lf 123158389833758) (lf 204821) (lf 204821)) (node (lf 1548349) (lf 7084387492795500675124) (lf 1548349) (lf 1548349)) (node (lf 17248821469) (lf 693632410759413774) (lf 17248821469) (lf 17248821469)) (node (lf 141304358887615) (lf 1153042459476590634) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1351717) (lf 123158187761728) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 16577036300) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040943843) (lf 882795691481792532) (lf 16040943843) (lf 16040943843)) (node (lf 3326221) (lf 9445723865418042146884) (lf 3326221) (lf 3326221))) (node (node (lf 26941055082509) (lf 864776900563173400) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 1466410) (lf 14430150867) (lf 14430150867)) (node (lf 13577380161132323012656) (lf 1153052355081388052) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3277117))) (node (node (node (lf 352267) (lf 3219847) (lf 352267) (lf 352267)) (node (lf 1515699) (lf 1008905283852206120) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 999876089398771724) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 999889283538616356) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043492070650799079562) (lf 1080956277062393896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472891) (lf 9298023806540972556346) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162520101) (lf 792711605111881742) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926889590897) (lf 8781532981377116962864) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1026913085091496068) (lf 138551888470140) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1613893) (lf 135800021008404) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314358828) (lf 344084) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3277083) (lf 8781641079862801956934) (lf 3277083) (lf 3277083))) (node (node (lf 61026049810471) (lf 1144037460855996440) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544308438262509879316) (lf 13154803780) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056437) (lf 7231970438291049119770) (lf 2056437) (lf 2056437)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p29845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11842525027a04e06b2429c8530af11d4e3f187528d8b18dc362511b86ee102c029838a9feb1a6c247418580ba42ea0bec27d0bf63fd43e2401f830a007c0be511982620a6a88bc4750c2d445601980b721d943f6003904b801a01ba3e6c27d0fce1f323bdc87f0ef51e2687e87889053412c414511381321702888c74b0eaf21fc3ab510f86f60ef2886c37700a60e32794c3531e793c8e79186931e513f3e12f8fce905b20b442d87eea2171a0c37551098d3615ea85fc03b217d441e6eb83f51ecd441636f821d0b810b6612f82d88ef31de4061887d0edd440e1a5823c87bf0f7c30b486790ce17ea880c02702fd43fe1658ed2a1fb216c3a750fb891a214686988048ee3214443f880480ef1d2c03ac87f0ee1000603b800100e943e61bb84a508221024876477390e21dca87bc77910fa1fa240fc877103d0b5e12f82d6a1eb051c879c77910fa1e12868c6dd21a143c626f84a8a1df0534406878b8fc61e2a876c3bd21d715842af8616a1d3136425450e78696052a872c1a500e5438e06f803d015e0302870c6010c161b2a86fc6dd0b81437633f82d68fb70df430b47d990fe1f6a3cfc2f70f3e21f43ec47df90aa0bdc42d87de8ebf1f8c3af50db8816129a86cc3530295435e42d8788a1ab1e7c43e87aea1a721fc41450d189ba134a867c47309a5433623986dd09b6134a865c2270155432601d808aa18f0f4c11f87b510154316329864f09ad430e329864f0999430614586130a7d42fe04487550eae21f443f87790e9603bc0058072a17b09940c050bb807601ca849d0af015e424a3bfc85b0efd42e610f85c4a16f15ec26a882ea16b098c13080368f6b20e43da50b3901a0f32847c047211d42c6015801d011d42be03c80430111215e0c58fc689ab20e442b44d189aa0ebc26850ad87620edc267503d8c9e0cec81e46eb8c9e1baa855c2c3037126ae33486470dea167436a476180e21d8443e8748934b26ac4d2480190020eaa854c7eb1009429e04590a5879a417e3af87e310191d36438874c9117417c44550a390fe2142850c1631c7d427e3198664a13b0cd438d8368a13710e426b42d184ae0b4284cc285050204ea446c88d1115425e236812b01dd425614883688fd721fc3f5509381de42467ee8754a11f02241c1908d8ebe1f8c3f9508b8fee21c43b24889906621f440147e58fca1f9c44447bb90ee1eea844c0bf04d91f3e44687ce8cbb191432e5087819a206a842c2b50371420e12780a6a103064c2a0507f8522039283ec0cd07ae106a81dc64d207541ee0da828f06d141e621084cea0ef0b040725075880a185a820c2bb208141ce30686c6a0e31934161903aa0df0cfc2df499f934a267c4ae506d866a0d924cfc705133d41ae1478281037141a615d8335049a0d8a3e0c7c11349199632682c30cc9416632686649037191430f8fd50cb6417c40d4feb835a26ce13e8feb0f2d1f0682c89b28e8b1d143e0426d84aa09b2833c64f0cf21b9a408c88510214196183906384a20d9a830c25d06120acc31d8276a07f194481f505f911a21ca3cec8630f3941761288368a0b718dc363427b84ba09ea82cc6fb12b9415e33c86c4a0ab1e744318878a0a709741598276a0a31ee443a49ab93561c044ae4141868204ea09ec13d05220502827c149209b1d5c825c87f0f0d412631b85870a42411e30586c2a08b18ec36350438e8a1f92820c33506d12086410884990c62122432c64d0c6a0ae433247478e8e21942fd503f89de15023dcc8850f7140f634286ea8f871d1c3e1827c8f3721dc3cd4845911a211281dc62f0cc921864318860a073183c14d50378106020405150358c7e09e27e8c25f1fa140ce12f864f0d0a185a13ac25d04e909e612e8278a0630c8c0de902f8cde0b3e12b82ce9fa31a147e8502d810640ae04080a6a05305940d65027908a22343cb502583b6153c2bd5023911a206a810c6790dd1067e0ac819e96a71fbc3bac85b0ee91b3623c80fe8d931b342ff86c88a57182c29142d584be0b52292c651032e13d429f436b8a4a1804295436786d60a041b34b5196322d243828b4c96372c6c5a886f716a5407e31e8520a03b0b040dc435986be0d6414d501b88420e6a429c8530fdb21c43f65019851e0d8a80bc05107194056107901384fa1eac43b87c6873b0de41ce47ad90c61eb20ddc1930a8506de0db8283037540460cd84ef0a7d070603f81c0a01f21f43cf473d81161d6439e87ed070940361598364a0171d6c804c85b10591e961b78507009a0e123a0c7410f49401e2ac83bca00b1fc43cac8390f29400e23d86168f4321fc3d05001812a3f667ec87a09fff11fc1de408b80f2022a7fec1a700ba01ca7fdc55503f2070204ac07b01293fe615e83689fef10642fd881d1feb221443347f590fa1fd27f9c78f10fe1d2a7f8c5cd0af13fbe2a785789fdb09f43db8feb911a1f0a7f4c0df02913f9e3cf887d0ea93f9603180949fa70d0433c8fd29fc701fc04a4fe18eaa3f7e43e87609fbb21f43bc4fdb8ef63f6643f87628f2321c43c84fd78636095c0de82e3059d3f561eb84189fa7193c26187110dd53f4619d82dc9f9f0cec34282d882ef0f2404f417182e205dc01b4fcd833615127e5c4e50a193f2614f825502d20bb41354b418c92192c5a04ad386360c745694fc789ca14c232bc6450cad) (ReplayFast.packedGroup 6 0x3fc2906d16f23a21dac418520b807a015c8df87491fbe4752904c11b2035481e20583a30715454603e837100c6046c00b9150a40b065c27a815ca407136425252018d7610342554ff18a923fc289cc46923ea3f7489c51ff8c6e148a3bbc777106147f609b8139053547ee1de81030d0e0b5a8fcc75720d147de08b809e82e705cc01b4877823e11b443b47d78fae17ea8fac11f08da03ba8f9c4df0949465e8cb91bea3e315540e051ef80ca019c14d511982664462237c46f08e247b61ff91eb902e1fea8f4d1b3077920561eb84e507fe14344218814a04f062c8138856a3cf0f5c20c83ff23cb204440e51e38f9a209420c883d08ca12328f0c469023603bc8efd0f302914776234811b22aa03ba8dcc3792371476e8e8814923b3435c3b351d780da0a6a8eac11b0125474e05780c2a3a3049c04951cf883a0faa8e6c06302363f860498fe10111472e1028096a39315647ffc0851ffd471e2558103238b0ce440951c38a3a45e28e0c05700e146d68da8088a37f037c0384fe383ee3f8a8dec7410e7d02ee0a881c902d602ec39d51bb809e023a8dcc5592251423684690cca36f04ac04b51b5a11a0e128d9c55d2363156c30b51af8c7e09ea8d6c1170d9946ae1ca81f10a5a16fa89ac55502a244d28d4c75f1001469e88b86170aba0ef28d2c5550f91468e3e48834a3430ddc1de519f883e0faa888c1a100e5443628e910ca177077c0d390c9222242ea8ccc51b0a2a46628cec5850779466e2408616a21f1aec3559117221e185a8ccd1170952129c3559074a32f444404451958256024a893c0530a3a449a8c9c38d07160ef4289851907c2464623e8616a31f0fd4061518d8d6a16228c5c3f50705462639b91878eaa022a8c2c0530a3a0e3a8c1cfe101151bbe19d86850ddd4606277853e8f97143442187caa2ff07dc7f2517d8e1a1b1a8bdc2051fa945e62ac91778bc6162a8bac4fb0b1545ce2ae855b22e3101c2078616a2df118c246516d8fe645ae3af8088a2d31d5404451678fea1fa28b2c1650709458e28c858f0c720e3a8b0c5e70b1e457e31c86c6a2bb163c251838ea2b70e8c42d51598dba13328abcfdf012545563bf87670125454e05780eea2a31d8c049514f80a2449a8a6c63d0825452e34985d70afd45260a881c09fff0f147ff51478c7a148a8a2c4fb07da0e3a8a1c6930bae15ea8a0c421073144fe3d0807b0a9e07dc3e48015038144f62a781510e86200289dd12b070944e6413848ca26f21044235135840a0702899c3c300d244c60f8809ea25f11a407848978fae225a896c043011544862bd91058752123a86ec5170a3e185a866c3f5070d430631884ef0a4542067ee8469210203ba84bc76d1121424e1f6848ca11f3f7423480f32103004c3e2507d815e03ca834c03b0111406e02b80929ff70f041cd4fd580ae02527e3c3c300d2027a44dc4d3110b1a1419d82d683f707ec7f24883825621ac43fc00b012521f603c908e90ef01f4849473d808e1cf2438c36f224121be1e4910490db192c83e486b80fa425a42bc64910ad21a61df901a837f01fc0df41c580fe0712433c6491f8d14ce32485328a5f192429745318c9214c21c1c36f0705071e03f81c6838701fc0e1486380fe3fea1c3c36f070d0e061b78380870b0dbc1c244198c96106241ec64b1fa9196632286588cb7191432d441b8c96106a36bc6470dad1b6632386d88dab191c36a40f580fa03d2076c07d01d903ce03e80f281e301f4078439586e20e52077c07d01dd025e03d809684d70954135426f84aa09ba049c07b01250e4e1b88392811301e4044481384be43723f3c3c521991f5e3f387d68ff321dc3fc476d90ee1db23f1c87710251d0e3f187428f4f1f8c3d347838fc61e0a3bbc7e30eed1dae3f1876a8f9321fc3e4401790fe005a3c7c87f0f1d208e41e8822902f20f440b484390c6210a420c88510cd055e4428156816722140594839910a220a419c88510811f4644287d08fff20e444d47e190721f8239dc8710e751fde43887f68f8b21f43e2473790fa1cda3fec87d106517ee43785fa8ff721b42fd47f990d217ea3e5c86b0bf50eae3fe83aa8f931fec1d547c78ffe0eaa3e2c7f9075509f63e5827c8f1b1f2413e476d8f8e09f239cc7c504f9055e3c6815681671db405940178e72005a3a1c743002d1cfe39f80168e771cec00b47378e6e005a7f2c07b1fc926ae19589aaa043194484050178c9e408238dc71b20d11b3604286cca023194480841bb8ca206ea080c085020103f604280fc820702140814105810a04121d0c37907410e661bc839882ef020c0bb409f8106027a373c64f0dcd0b7612f82dc85b7097c16d46ef8c9e1bba374c64f0dd103fe04280fe87d70dec1f5408f8102023a1c5c37707151bb632786ec8173098c05c427784ba09da2a0c6510a813f363288fcc8a8b19442a2453d8ca214f27e4c62b1f9114fe328853e8a8719442a1439f86f20e7a1cdc379073513e61be84f887130ddc1c4438f86ee0e3a1c6c37707190576130815c8857194c21546098c12430238fc71f20e12d063228b4090b70ddc80b483790b620da895c7eb0e9544a61e083bca22f11dc88b5079877e41e20cfc211033d217641c885ca24f0ddc205838ea24b1b442d55123879208642df5121808e07b4283873ca23f0ab47f5511d8d1a)) (q (ReplayFast.packedGroup 6 0x16aa013c0270a4a0e723d3c7a710bd4e9e277853ca74b20ec3b58092a747015c9d0c3cf273f49d40395015863a40529cec74103894e6e08d814b0f0a3f7c04b53998a36145430b53978786202c401885d0ffa12ec25a8117082a027c1d081f10a5a16b29cac6cf0b591d861028760a727062c299c4e50a654e46092901aa71f0f24034853507394e362e583d0a717146c28a9116a713073404553878a92154c3e553858ab24acc88583bca357018c7ef87f5235602523e3c17f003e056c13986168eff01f42a781d905960eac3e3877f0e8203cc00892eaa7070d2c11f4a7d88c63fd22c0c58114f94e060e785d90a9e4dfe1e887710af14df60208382a6131fd47ef806325e2024c20a9308a6f74a8c4335379876e160c255537780ba0e529bac75300014dce7f692c2a6e3123c8b5d16b10614dbe0d3800090d30de41d18868a10b05fc0c18193210942468488088a6db0de4434536b86b6094a921c6b70b2117ce23992ac8807490c0e243fd880617cc1fe5369819a20f28ebc06b23ad4d9e0219365a5d202229b1c10925314d8614a81b8a6bf0d3c06f814d21ae4d3a9aec473077e13329adc051071d4d6602b9357a4ee01c29aac05b0f854d4e0d690550cb54d460a691f90f0d0ffe1eb83fea69f20241e6534d866604fc1428364a697176c1e9512986f244a29a4c0df02994d1e85886cc82fb13940be5345a4ea00029a1c06907860e6a9a0c2bd06c94cfe1d18388a67b174c1e7507f857a41fc1b2533b828e045c0bb533980ba1cda99bc12b20354cd60f4808aa6671b0435f8520a663130c997c3410dd94cb66798d150a0e34fa779c10d011d2aa62ec85d51de52a9686e8a1d80a60e3a50dca1d14360b8450f4aa180ae4a3c0394a9d953a3b9c0f78eae953b076c0eb8f3895372a6c55a8aa105c22aa254dca9b154a0ba454e4a9b85ca0bbc54d532b808244ec99353298d66148a993c04100e11d8602b876101294c96020803f17854c8e40183d091073f747ef8882a6431dfc404531f8bc24ae298ec79502d546d602391b4a63714d41d053198efe1d6c04553178ca2193c2e25315a1520f3a989ca3114760ba4527522f8c4248ba440c7cf11014c46328864f0b754c3e02b8072a61b01ac1ce473d86de1cf27edc0af236e21ae7ed886aa61715243e2515780ae455c3aa44bd822e105425e5309822e133a983c87f01dd4c1623480eea60742bc805848ca6030f3440287eb23154bfe349848ea5fb11a424752fb88c61f2291cc07f24714be6218839aa5ef018c1ca52dfa5be022a0f3c1e721914bd68048492a5e71b4425d52f180c60e4a8a9c46922a54bbe4168490a5db20b424652eb8a9e0712974c757100a0f4a973c05d07254b9602380888edf037c05780c30ede3f7c90452e380324b86084808ea5bf076c72652dd811231d296dc86502f54b662d9819b0a7d4b5e0c881b4a5ab11fc0804195806e42d40ca829aa5a719ec33e83bca5a302640a152cf86561b52966c019004e060a965c6790e221b0a964c67505a14b1e1838364a58b19a436a52c38c4a0aa417790888e1f1c3c19f85b5202d4b062d886eca57f201c1e752bd8bb20f3a95dc3cf2506025295cc5590b194ade33c86eaa56b118c24752b388e60f141de52b1a4ca0f3a957d26307994ab626f926ea26f44dc29852ab8a8e1a342c652a98fea1d34232484f8f8a213c2bd52a787624a9685684cd06821ba2951c153031e07020aac01702a205540a98798a5134a240bf5027855a409a950d13710ad119602e846308c94a7e3ce87bc8f3306b43cc850ca38f471c07f529d88e6497a94dc3b70b154a6623c84a6a52f06b47e5879990661e628dfc03d237d4a56202840d23654a4e8529068a52311e40815159878a4562947d1570e914a36234848ca5171d5c0ed90c8a513053c00b51b18b22162c33d91b0a31301e40e9815123114a1e2ae855b0822102430b5285823649fe93f83cca5071dac40652818f8a200a93fc8031fbe406a93ecf311e5a366c93dc05d24f300f48df92778e9a201c1e65151815e454293ac753101949ce2e383d28167005c0598738a4e301748cbc03b232d49be35a84a4a4db147400f526b8a3a0e3c934d1730b15499e0a8816ca4cb1fdc4035263a0be0222930c8510925497e1e384cea4bb00ec853525b900a0f3292cd05f0115495e23487c8a4ab136c2545253801a48da876c37921d9494623f8142a49f15642e0524d80a2023a925c3850fe21fcc3ca875302da49260068072a48f045c0a351f783e247da922c68d0b1d4016802816ca4870c8c80a5167a2ce0e12920c4ef0c2d48fe23e847b241d48f60268507070d48ee2a787c49fef018c0494467884a0e6a232c46708ca01041c9807101960e0c1c28393072a0fcc2728ff6a473153c3e450ed878243b291bc54f039e070291ac54f0381471608191c501fd48c69188382a4670fd48c59231905a45ba917c2a50cb148b61028fe4a45711cc2109227077a48a627983a0a44f108429f83a0a44b1ff441352238fde1fcc3ba8753243f487c06152218952129c31c867b0c2d487e0058070a43b11cc21084d9074216dc266521b815e47d290cc68506761ba2895c057009646fc895918b8096462a90bc8390d3d485608b8148a3b7049c8ed52138906120490752118ac2157c8b8520f8a26146430b4ff1a146) (ReplayFast.packedGroup 6 0x19bc18d864907b24c9c42080dd0e71531e02083cf274220144018807034a1fac3fa874d07060e149bb92e7237e18a443383ff1097205c42554c58c52530e7e588672983211441f54bf8d9e1712a5ec25d04c20602a5dc5071cb151ee6fd8f171de251ec75241f583964e0a0f9c1f303ea1ce2a5cc6cf0e61440e0f29102a96f047c87354b58a9e07548a454b3a62a1e92a58c5cb1e3952be2ea8f1ea95b174c7e0549183965242a3ec55528f952ae2658732a95308f4899c1172265529e018817aa94b04e49bcc21d1f8d499e1e19378845f078426a854f045e1e528c7c04101be02bc8c7523d83ca44227f7c0af059603b244dc6950af51e560e78fee845f1d043ca9267045e4522414c14d1052124a3eec04109b211cc6d780df1136385405787df1cea48f40f083ed29321294798868d0696099c17c80c10ee61f723efcdaf1c2a11cc26c83c7277e3cc476181e50696153c16587df223a3dec3c38859028e045c26987e70d9e3de42e694a383f216aa44dc4d9078e04d49b1878107da48f473a484f8a92173442747df83ca175c34a87df0af51e0623f84d9277e226ca44416d81be486c3c0877d0f2a1d340b65487a90e137c35386b320ea4d8aa50d3f7104e29f2a4fc07d08d252761e8949ba616200aa4cc4d908e60434253508187a242044015497816a0412a4ac10908f212aa990cdb91f0a387499083d08ef3037c90d80af0ef1524e08f846d096d42de53e869b216d52461a582cb047a03cc3d7548f85a252363e88738a9170fd48b75489821211e40805487821251de26f9476a90b01f4a2f548389be4d8aa40c80b07a151fe0858100a8fb07e42d4547b88da1dfaa3cd4770d66445aa3bc4a9095a103488b4179869e052a0b9c17902e5444612e82610305217e02a911110bd51cea289473020551d676b82cb1c5151ce05b91b2a8e3075c0f48e46a8df402c045546d876e16329bcc6510ca601a41d052ed8b224de42c74eb187ea4bb48c54e659d6239940eb8e4ea1ef462c87b91529d6307a40e98eb0a8d73a24a34c3f51ad1519e3608590a4b349641e754658986132c22c51f182a247c2a31c589076e129286fc5e7078e08642ac90dea8c3074c769545f88da1f12a2ec24f003d516e23185550f89516606f91bf00160302a2bc46908c6388aa2ac46d023e03c2a29c25d04be0c5aa28c26304be040a8cdc4832335513e98a8382a89b0edc2c7544b810e02aa9c4d05f2711512680492b4a88f008401a817aa88b011c04487590eae1dcc40283cd28262e52a21c3b10b1d51062ff860b0a4d50fe06a83eaa87b1014255543b862203dc18c54398d6e4adaa1bc2b3279d50d62e783d0a8671cdc3a454318c6e149aa17c385215342a41e6542d8d1a1642802c04d200946260229188a27f073c89f508f80fa423a840c07d21014f9e31193e6a34b01fc8d25227877e489a90ec3bf2439504e01e9412a0a30a9482853e38c464f8a9f0c6ff27c11dbe01e876ea58f0acc96352d1867a4b420abc25902ad433602590cca2af0c848ab531b87824c6a964c3272591473e23d91ce90a7214c1c2542b878e04e419f809e84eb0c2413a542980a20e2aa13c6310cc950961d8858ca847095c12c94218aaa0712a0fd41b079d507623c9128a83742a41c2541985660da2a0bc6c12811505623184b6a0df41bc2dd508d808e4234857487d86de21f23a1c36f00f6096c12c805700820f3c3a1880ca827096c12a941181be0302a07c477241d503602e9326a8171b04a04813f240711cc901540988f2042c255540789f645e2a02c3cd26434c8490d5403877e0ef2929c8031fbe20143d081f724a63f8aa00c49507794ffe02b91d0a7fb0ef43edc37b0fb519c625d84e707ae19c48f644cd86f20f0c23984d908420ef485684cd094a487409c9016a7f7123c2a3924482db01bc006816ca7f301a443453f786e2225a9fac4c30dd54fce246934fa0124d3a9f8c0df13b14fbe3f487f30fda3f7c3a98807012a01cc11783cea00b40141c253ed834e015c01f93dd00e54e96093846327494d1e0849346a7bb1d247ef8fe2912f118c3e245c3864e19d416788970da916f62e183b10b7941469ee9051245d4fae311866f0ade1a7a9f4c18f0b36219a9f3c2f10aea1a7a9f2c61d055e19629f1c2f302d209aa9f0c61b0cb14f7e0c481ac8fcb1f9434f53dd8c4209aa13ac2b30c7609d29edc08527914f6619f86eca2af1bdc36bc6690dad0cde19b82dca01f455c83440f3a01e3f740e181bf0752004407953d789f60fb41c353d58d7212a29e9c5e325714f4615a863f02ea09e29e7c33306c94f3615c8276a797179c35b858c8ee31dc42bd4ff382d63fcc03753c9866e0b529e3c6c10b194f160ed808aa74b4e9425b53c384760a9c11e53c183ba440a9dfc10d23754ef60a888628d7f1afc30b535580b24d529ddc069006d4ee60ee9382a76b046c1a580df27694ede30b90eb06fa4aca9dac14723b2406a9d9c0df21dd4ec61da85c4a23b02bc03a877b0fb2030c07982f707da44729d7d27507a54e8602e93a0a75b0a540d940bb80fe02ea9b7c0df26dd4e5e034880b272e21741d485a6a2830efc8a053ab88424d729d4c0af00ea1dec3ec80c101da051417a485190a2123a947c3b5006d4a0694083ca80bf017c0908092a2034a3c038485f803244023b4c76910ba))) (q (q (ReplayFast.packedGroup 6 0x4efc1b78805100e1fac3a6937d07da1fec2ea889b1e0e01748df8d928ff720143f5937d07da4efc1b78aa90ff6226e26f936328f51fee40187f5100a428c9df87fb25ce3a7c7778f070a9e076444d47fb808220143f5838509fa140c9be88030fea121c1b7864b07ae53541ff880f102e21143fd8e9f26ee215c9d047fba47211ac5c487fa955330f478144d1970e06ac55484d1182937f60f885bc89a301041e4842129760e143f688071bfa1b7426e84d122b20edc1e985c7222537f6a5d83850fda201ca5783d2982b37f41e68593100a30543f587a51c7d37f62c984af1cb6020c6fe84af0b2642142e383cf187a3c12842c4d908e6456420e86530dba10c45f48fef8d4e1acc9db4e5b8baa0f4c4028c3d0fd61e9472a4dfd9cb63c1c6c9850700ba037c9954aa9835637f45544ea7a6023c4a6fec08300d248746e6cf132602363a554cb8703562aa2623c36f100a200c40387eb255248e2554caa90b260f347528c15900e1d3460a84af1b0e153c02088050fd60e149be88070e9a200c3fa87a1187a4b9c9bb940d0ae2032c61ac83d10424dea60ad30101be50347804aa9955212bc02085930baa0f4c4028807187a01d43f5874d1b0e0e1427d94d09553363c782847309b24efc06f8c15079e50343a587490ef61fac3fa937d25ce0fb420a936322b24a746fe8ea71552045c7f74c1581be201c3a6940d1e092f6e8c583f525ea1fba5c9c68705b52e1e0d58f1a88631294218872e90a714ec1d0466d859651520d5c1ab188e4f0c5e781ab188e176442983d324ce0104402880b100e1fac3da885d0e9a4df41c2862909fa2e4c980866d25462e1a336d26717264c045c392670cd92e4e60b8dcd17b5214e0d58c470bb20f3c42985931869214e2ec9267277e0f3c24394c71846440c5c941ab8356305442985d907a64f0c40287eb28d64df261ec041100a1fac1c2937d100e1d3440187f52742503497393771873037441e882110ad305660a85d907a606ac60a88050f42201c3a6880d0f1630f461c93c31ad130e69e18c391c991c3690d8de6899b11cc1e1806906f2020c21084d9099a48ac9ae929d094a0a54141870d01ca519261ecc15035630f484293c31ab5421661e88070e9a4f0c06f940d1c8930f69e18487187a35846e6c041100a1fac1c284fd26fa18a4403874d101621743da85d92546531a61ec1cf100a20343c588070e9a1e849e180df237e5034000800d00aa539c4318e7a982b06ac429c3cd1bae201c3a680df0002069c74941aba9ae30548f681ab210907ce2ec81e5270506ae2ec83d30bb201042a781cf10a6201428184fd10161ed442e88070e9a06ac3f5937d0bb2428c99d854f00fe0dbc95187c9091237320d5c8050fd64df42ec90a32676201c3a687a10082153c0e7885309fa140c98080df237e0fc4000800d00b206ac91b92eb10c6095c3378c3d108207ca8f6d4d70bb247b41e9524782b613e28f6cc1529ae30d69df8c35008220143f5838509f6201c3a6807529a235fa61ac80500821fac1c284fd26fa18a4406878b100e1d34405885d0f6a1e8461a8c390bb2428c99d868d0a9e01fc3f5937d07da0dbc3e48461094a4a8c26f8d9d0d2a377a61cc0df237e0004006923703e208b49238fc6986b176440290a326761a342a7807f00821fac1c284fd26fa18a41f688070e9a202c42e87b5090e0dbc3e492a308c2531c25284ab09b204249904c15a9ae17641e994e90bb2201486990a31872305475791211db9305640290a329d2176499d8c351b961a6c6cd466d8bb22014851933b0a9e01fc02087eb070a13f49be862906de53bc3e484890cda0f64a638c13182a47b261cc04f1872421676e93011afd30e6402836f00fe153c8428c351b964bec6e84c358bb22014851933b039e01043f5838509fa4df431488070e9a1e8498080df237e0fc461c8c350002003402c94eca10b176440290a326761a340e780410fd60e1427d9111100e1d3442f87a1079253c421094a5074214ec842814f246e4bac0f882c91f8e04dc14d8271003e0aec18854f18bb22014851933b0a9e01fc3f5937d0b260dbca7794f109121f22a78d4c71b6153be2ec880521464cec0e780410fd60e1427e937d0c52201c3a687a12602037c8df83f1298e304c000800d00b23054a76c1ab246e4bac0f9866f108153a62ec94e907a553aea0e855f290d53a69df88050fd64df41f6910329d235fc9df88051b361764851933b0d2a20343c58dd11bb652dc26f93631aa5531e02e94c6a9d320143f5937d07da428c2ec847309b212943468d7f2677153c0e7857aa2072014406878b100e1d3440587b50f42176406f91bf0002003402a94e71d5e0d2c88181f12675539e91b81f1045a4ceaa2dc07f28b5539603484210742149484254e386965322a48c1f92921538606f9459000209940d08180a9bf00d40ad83bd25a6158aa6ec41d22b1536ea5490e6a9af535c1e6521d86f24872a6cc1a52985535e6eb94d5808220143f5838509f6201c3a694d380ea534606f800103425164a67c265003d49562399254a99b0b2417b54cb80d210841d051eb87ae47ac1ff512183ca1a6c89054c983f2072c11e521da43a4acaa59c0bd0e6d4f0e2ec94b2a54715243f5937d0f42428c2ec836f00fe073c0fc9423246e070ca3e87c90af64f0c11e92a3001a) (ReplayFast.packedGroup 6 0x46fa518c267146153ae9388da6a9cf0744a734cb198b21e0465854e9a4e23702a73c2cb28410bde34a82f6a9cb0abc0d654e18d36124aa2fd45b104e4ad284bc349212d30e60e98ed68b2b11b408f80791872022400987550eae1ff4a2f8805097616541e85335808a4cd2278c4f10ac617fc29154df994207b473754d79216059c48c54d58092030255eca9f14f6059c55e40c184ce0302a10c15128415346133816e98ab534462a804918dd534602280431abd533e3c78786974b07648fc4ba3974a2e8c14d4d919b221e92a18c37d076a1634a18858aa98f31ec0e88c92a9771dec41a84baa96716342c8855b0a4d4ede9db8e4d03ae398a839c60320e552be3298458a937126c2c7547b8d82502422086bea8eb1ff4a0a46bf8d82364a357c6af0d7d40e63039038a8e3516c77341c581da03c400883a9038951ae02b91be85ef0d3c17b5459880a0faaa24c47320f150fe0d881af053521fe08d887f26094f0e17e8104a76f074c0f48eaea70f3cec2e78f3ca6ab3cc40eb8ed2a6a70e141c184fb07da4bb20ccd4711e6106560ca819905350896141828104494c862c886bd23614c5634b92b4a5ef047c67252f5876e12aa954c1e903ae3932951c8130b214a76360858ea4932a4c54a86fd150d48ee36092eca3cf049c7fb4dfd8a5a37f280ac3350b81084e1099014a0bf0974130817aa02b085c14d5005879a417c9724c479fca166c97b4c3580c64bdc978922d00be474461a4b538196479a438c25d16a507069498227008e30ac613900501161d643ad874d0ee6435c9248d291da621c42a78fa5038208646238dc11f8e037c8cb9459022e00040a3805900b60a8480a4871808e21c404587590e9a1dcc7698c271856089c2a481c1040607fc6e080df232e5164000805905423faa0e0c08b0eba1d040e0800d2475361e6c38000a493015c91dd1971b8140169499004833f01a40d7853b033d48c604380a2a44713748ac51f985964bac00880eca3db47e440251ad8baa0f4a8c5c47f09ba41e288ec0d101c9444e24283bca2070abc9a9510183da076c72750f58a0e3a5a879d0c928921d6a872c5c91f4910a68eb8429074142f602b9100a123526c9c650858752122a83ac1db03da3932802c1db1da51b7e10b86df0b7903ce16580f3230d3c5606c943e9e0f1294777c40d20e93a9e034839a9cb7047c86c4e3f8c8e19242d34d9388f2042c2544d918b964c526c5c2cb01e5361e0d094ce9ae30cbc17f8812988f311c6e04071a96601c2623d2711ee930f688c8fc6987342448fa4c1586a605325c5c55308d61f125c4c6370a512e1e13882c696a70acc14d4aa98a9216a2510c415022e50524efc3f5091915fe0f2869b0afd213e03f923a8fbf017402087df00e5212e1ff884b10ad1f7e9738395187250322a8c551270d1dd6198836283570cc411040c3835602ac0618f0c864b053c85e42f98cda09be87994b68187030c7d189df1e623e8c3ba884f04de1d2c8698a7d1f2509be427834b1f4607943ef804114422e545cb8dbd14fa1a6c417883124621f843c583f305f20bdc873814d064a048c071826f0f6e4d5487287c29443213c9198f928eeb3cc43ba874f21ae37044f0c34b26911dd67d18f9b1b823cc41a581e50082037c2668e2502121dd49b183ed07062d4c90f49df8fbe3a049df884f277e3e4c9198dc0909f3e443c08dbe8f131e240a647dd815a46b23bac4df06ce288422789de899b047c87a921a81873e8c3ef83c7018613346f2813508fe358c06f87811cfa13640849363099e10bc21989e0899b3e8c06184cd0ea511961b787f508ca1f123a9cf9309a31e046e044cd80821f743f787f30eea1d4c2688d4f01be46fc266921e89a30f1c26847dd89b201041c183ed26c63892061cfa301861f746e047fb8a921f223eec5031f25030e3ef80c30fba358a3efc0410f4a141c0f081a70fe640143a992488fbb037c3ee87f30ea600040d38e808fbb1e9474040c39b82039c02080df015e1f743f787f30eea1d4c06191bf099b0fb402e87fb099a1f7a3eec0df277e3cc41a581e501ce1364239807d00820dbc1c183ed094a1a3455484cd0fba01748df874b0e9e447486b9475028e03a44274aa981be4efc798834b03ca039c26c87fb237e1d2c87f911c8ff7020c02a805d243a1f7a3c0c04101be462c1fa92228a07462c5a9918e89a304d43c0446f866a1bb20d5c0ab03562e1c3fd81ab170e1344237836f079a200c281889b1d4e362c6c6945b1ae1226e78a93011b21140e5c381ab09a20104237804f06de2014401880700ea1fac3a6838509f63c7497094d10a923634a428d4688df11bc1e68041078e013c40287eb070a13ec75394e51b162e245c58d87188e35c2237c3cd09b211cc24383c7009e01041b78083100a201c03a87eb0e9a4df41c283ed09f6140c27e9363094a537ca708d911ae22e245c58d4708de4692268c1ab170e13443fdc041297650ba268c1ab170e13443fd836f1e2e3c4c75283cd08c648e440247fb83562e1c26887fb24ce01a41b78083277e0de402790b528f63bc4a758109295e3c7c1b385f1069e29123fdc5930ff60f3440287eb0f4a226c72a47fb8b26057c3fd83cd06de201444d8f031d3e3c0423192389137010440287eb070a201c3a688030fea01749bb940d204e01ca3fdc593079a)) (q (ReplayFast.packedGroup 6 0x21a4737836f26fa01041c283ef07e6123c2b487c896e70284061456989ce15a433587ca89d712bc7408bc9179a39e45b983cd00fa11a41b887c910061fd49bb84eb25ce201c3a6805d0fd6434c8df848f091a19ac1eb86250e8e203c20080410fbe0e125b9ce7908d20dc48d28e4c89eb041c8dd4197832e13d42a04b7182363fda5b6d1050af928de32484e52541286e50d8a37145a0b8c5174a3785da0b9c51b4b6b96d62c5437e8b4c96d71c1437c8b1896d3156c27c4a09888e4be24fcc6b5263d0f9e1e290d081af0f9c06b80b893d3137c9ea4863817a2fe230ad2b126ed140e03483c307390a2e7ec91f0800f4cf42e9880524b21e84003886284c74a0c916426181060984131837927750a262ac92b28367435411d40bd817a432c5b489e9179628245b480bd01020984131808f036600dc02a9325034e27e20d9c27f051602f41138b690366282414485030c2a2eec0e58bc08c2b07740e48bd08a070a2430286151de6041c2098503034e07244788bd3170a0fd45ec45038a062f0a144c8e5034e2f0c1448ef3020e140e5e38bad0a062e02144c227051209fc1b08bc1069624424f4c0bd044e02a45b58039011a02f45048b6916da089c144827f04be09744f481a717762e049808bc722660d845e081cb143527a605e8a0916d22db4146827f01ca0a2c11381b313d24fc45c049e984ba27a406f8b85039228324f4c9e713d200040b4913a96db0a3413f80e50516089c0d98bc31722069c9f84b6b84fe0a2c05e822716d206cc504828d018630145e181e1034e03945c880df13cd2d86145827f04c209740278b6096d3013c05e822716cb0a2c13f826104ba2d82504c0bd044e0a2c13f826104ba01445048b61837205ea5aec2270151295e2ec93a09413183c02a8bcb017a281e0d3803f13f34e7c1e648b380a22772309c2e925d503f68de92ea817b2fa4a8980bd01fa2dda307c08106ee014485a40fda46205547ef89f90c2603f402b8c33203503f63098b5d13f203f40aa860f0c0a09fc1468a07020e039436580571fbe01ec12f82630126474408b810508c211fc5ee8bf518862e6c2a7869b01be22cc3e24a078c262eda07ec0fd176a49345d8930116f9280e0a8804929a127e65ae861323ea2eda309c61313f231122b3d0d300f611a41e887c90ace123a4fccc3713ef046c80d8fdf10061d8c869805700f611a48ee83d1091e004c2b387c88c270a2414680e702760a2c13f8b5d0c26482c5d1461397be046c309860504be09744fb810d277e4934187852904a2280c5038571141127de4fb82cb24162e324fbc11b04be27dc80d87630ef603b40578b8c93ef076452b40fd85120a3412f826301fa4944a2849ef81ca116205ed513017a028a4eec26104ba14740c140bdaa262dc405e8b6b250a2ebc8fa8bd926022fea05ed51317d22dc413f828d04be09745b080df2602039405e920b16e644cc5b682cb13ba27dc4f7808d04ce0bb45b489f90496417a05ec0df0082159405e91f516ca015c3b0932b280e2ee205ed30101be01045b98057017a42f4619d1d1022e30ca5b0cbfb16fa4a145b04bfb84be098c5b0927f022e049c082847f17352dc693b8b7124fe097c13181170236049c5d8941517f554569938092a4ef01440408377216a015493b83cd100e1d348df8b60a4ef01440408377216a0154993901b2412474408b92772a2930ce12f8263176a5054619551580a202041bb90b500aa097c13191bf173650545be53279fbe055640183cc81c3014490340bd80820dbc02b807b0ec61d943f5874d26fa0e14993930f07f202f40708154aa272fa4050929316b9542610c83c90ab2178c2df54d3808602243ad90d71fd1514e02192aea3eb04248fa541588fe0412994c10b23e94ba605791dca3eb11e4a285133821a1b04a29511b8eaa4b92632c0690786499c0d781b118c93a9e7ee9485002647d2632d1fd29dd12de25b94e92a12544c6564c5ba5d241a225bc06929a621a425b4aa984923f1a25bd1332a12534c03483c30b96159404183a31d4e0e7420a852d2a2631741e893970da2202c4018c6510ba1ff455481f11f8e045c25b941508c2316c8d0840b2236137c279838926521292a89d1ed271944cea69950901be01a41e183a3073a14b42e5938d101620343c5885d029244cc5545509aa123702a87c053240d5426a748f75196a543c03494d310d23e6ca848f92aa1f32d406f94d30b2642bc3ad90d72a1d5446279853eaa1f01a41e1840b07460e241ce9011242b48547e3550d8c7e185aa85c149282a1ff43c25509a15e1d5403c8549112e003c8cb54f986823f1aa69d4d31b4e534ca8485cb26ce3282a69d5090b96159402081c129f20f3c62f8c75100a1fac1c284fb0b960f3c403874d29a62012a84ccb503823d3a9d3c41f28b1459e3e4925a8a4b459c97341bb83764e9c292817ea6ff15242e5937eaa0f4a4c65055058aba0b72a81c05d079e53d693a91bea9d30284a7a94e91969516605b9458aa0304d404f54e9a9ea53a2952c3b109b21074952525f88fe04d492f54f18bce53c2a7fc5e729ed53f605b91cea9f7163c3468492a9f3364466254f789be1ad4a3192950b1153d602e929329e749e462f540f8816137c2f386b5255a518c23a940ea9e31ad42c854ef8486027aa5dc11f243611b4a5d54ed8e9a) (ReplayFast.packedGroup 6 0x1cba82ac18920a93c8e9688f231e714b4634b86951eb521c6327833510e14156a72861b20aa195a958c4dd0e5d4a861bb92778b1a1482930c32f05ad088e0c880990445496e16093ad20ed1ea63e887a8a4ab16d411052538ac20ef2928c693256906761cc839b09de067430b9181090615848945243874649f291ac057274948be09390bca307460c8e8522ba4a64af2910c559021211e42f190b1238a16322b3c11b23ba024c00987631fbe200c2b3521f8d021b9a90bc5f307da21f25cdc3bf10d20e8c5cd806d2a2245028fdc36f28b547e61fa9302a027404c105500781060f248034141a4c20f32035c06b028147a6250830b0d914786310922f23bf485c43a51a5807e01ba8c9c4d322db069c78951658a0e3d6289ec77b0f4247e2889cebb059638325b6ce5d1bc60b2c721452b8bfe14aa308c6110c16121227bd0d321462db20aec03502ba184430584f7222544ee06884c3027d44e6093811b1c69177e2cc86d50bbe21844494eeb9e7a38f41658eeaa263059c269512186ee48fc8f4510590fe0f3287ad3271fed43c635585830d764ff2874c559078a4682872c8832235413e82792e4a1ab11fc83c502980ba4d5a5e8c40d2405087610e8176910319bc34f888105a12bb60c4822920512b8e7e190f51ed5290612e82b5053528d637e8b4e945b28b417382f3148128b651682eb146929865768ae30966298256fc2f305d62b7a55ccab914ba12cc5624ae185c60bc41768ae096372c8458d8bd1163d434603190bf879a4a0c8e850b586ee144c8d345698ad247427fec03f1ff942960d384d2a1273c9428384d29887047c6214b218d9e2c825e6c6fb1799277602989dca0bf0ddca18504d8baa4392823c5d929593fbe2ec94b09fb30214a0e4779807a1de274bc37123493a560e493bc96d314545b44e9388ea5162747c481274d3a262f392429d030abc9f04e7981a24b42737c08523f5398e1df922a9cb301fc89e4e4d80fa42fa6f3c03d243d1f1ea5e87c69ad30edc9104cf38d020ef263ad04d25c92e8ea2d8f3683f72e8c0fd4c459fbe2dc21f3c47f026a0f9a007c07b1fbe1f1400791d09887486c06f91de986f0dc4985487f900a21fc4014c33807e069c0394c05870a20b42474b6982b614d45b44bfb879e49d48e04bf980821d343f69165261d295e0d38a5697eb16ec837910a97d310b49a14bdf8b6a2f7619f86e897b318dc823852897a72f4458d8b5797a22d5a590cb2116362f445e94b218df21bf437a8b2084470cf41114b578e062d5a5e8c7050df62f425e9c6f90de62c725e8c70116a92f363798b169797090415d8774870f011c8b6838697931d547ef91d089a7134c7404bb7821249325c0c6b521e11c360938463091a209c41890091fbe1e2c4048097029608c41e84671815e44e2269c4d31d1e0f34402877b0e1a19c474983cd100e1d3440290d30eae2e0463a8bb7249a39bc6b491bf00ae2dcc6794bb789a63a3c08481071d1229f47314bb589f64d6a338c3cd100a1d5c5da83cd100a1fac5db8e6f00820e0ca3483cd100a1dec7448bcb176e39bc02087eb07060fb41c2836f101a1e2c2698e8f17922f343388de708f24ab42558d691d2e1b0406f8e63179f0d3c0a646718c52200c3fe88050ef611b4a49921b290a047c3384bcb89a63a3c084870d8e1a35a25dbc3cd101a1e2c4018fdf09a63a3c0288bcb1cb22edc7448ef31cc6493408494b71bcd2ede1e6880521a6134c747846321260f34403874d28520e8c73c805d176d01c601e80709797134c74780a127fe33ca5e3c0df23b52f06907885a977751b42544b8180764b7a269ce81214a134c72c8b8119e602845dad06918e92e066b4803d01be4d6474044d3976231d411384d31d2639340e78b8119e6030c7408e6f176a17644028807214601d43d0874d0f2a13ec9ad8d6907da037c01e91d3237e379c0068055026a48d41e39130970339342698e9324a62e025dcc4ef22e12ede8df8d68976b134c7498b819d0217645c04bb1844e512a5d7c4fb0b212eb62e9949097370ddc00c80232325134e74090a509a51fc608a92d489d711fc04283792805134e269803d1ad1134e2758e89011231d474084d3021a2e6a269ce810102398c5d681091bce35a42698baf1d2e17cc1f687f106963964050876f19e51fc61f68e63175e3a5c4fc8e95179e2f2c206840b080a52cc73791b30b8e179c2c78e5909f60e1c3f887b5299239325d7c34f2692435c40483d1286a171c95c8e9489a711cc5e78bcb0d1a128435586b50d761f6c74b8289069e3a542e79435101620343ff878b0e12052c36781170236134c1e38cf2975b398c0408e81179e2f2c5d686ab0d6a1aec3ed8e9705120d3c74a8d69276650d25d6c47321d12e6e04084730d823bcc92684ab24aa008473783ed1d2e0a24a2785cf1d2913ae96e8b9b175a35a40838de7015e3a0406f91e109d52eb67408e631ad2037c1e69359101a33cc3c580a1029a0d2c72c4ba38ba615a67ef932289d733cc92d856909d521fe3bd8fdf10fd2e6e9268e6f0f0235a2218d2872341107626d847322b21b7420e8fef08612e464348019240d2e3609a84d2970b11ec23e83b7078a1b742f0931f0b1616ec358924097030f447404b7d8bb20f4440290d3214644825bbc6b7263d15a6234807d0fd6434c5e48bcd00d2)))) (q (q (q (ReplayFast.packedGroup 6 0x24440e58c4d17c243c2626c5c7076a31342c753df8042023a5d5c0bd00423bcc5d5951d189b13ec61fc041283d302e05e8377004231349f393df1de654846058bab987e4c045d553e7844e4c9462683771eda0ddc48f81cf1d814f7e1138f3d06ce0d2c4b34c4d8bb23f0c2e98c4d044e02f41bb83792a423cf41b3834b074a255a626c3b5075a31323cbd4030f2e06b2626d31118994cfe2e98fc4a53f18dc2905253878e020c23e9252a12b0a1484a41ed89a607b40f58c96a3db102c99f51cf8bb242949d051a3810a11e48dc5143a3e63322625c063024e024c8ec90e69793509c96d4b8d808250ba5afd2ab10091b8e371924e966754e481f85ba88ab1154027851d09f62ccc65a8f931b8242347a74b3388aa013c28e84fb16664a4c59ccc5f26023282599cf59236a32f2594d2ef21992b0600c801d083e0fac1d7839a93df11ec9cc467d9dde473a2c2cabf158a1be4560445588aa2ce2292c4950942471222ac9ef0042006c2c28525077a5004a0a84990a2a18dc33e91170c9a1152292c6ab0d6a013c28a83c9282a14945948eee8a4b0f241e186ab0d6a14741d7804f0072007427d8b2927320fac20a8b33195a14946504b33a36a53ac7a14b29985a312c5af8c4923da50d24f7c0210036007428a851d0b0a18dca0a8b2916722ccc1de940113dd2ce602780a293df19f488b849905320a1c4f74b3387860e92594c6ab0a2a18dc32684472732445c21d83ea8cfb194c33e94bc964f48fc1c645438a82150c27986e5078a1702587cbc9215d2c0685190d30d2642148a14aef8946457a56bc2bb049a4272545c1650aea188c9f2887910ea210c41c850d0bea4f9a365c67f0d9524ce4998701126127ee23f83c71719260630f865a848309044c094309307189c0b1826b253e4f7a4c0c72b16610c1e18390528e471c8ca18466b8e0608e41aa42418c6a2bbc3198b270c5e2ce432f8661130219ac587824105be0ba4580832f06c919ae31a8aef130227ec3198b27017e09543188b330c5e2ce40a292c30f6e1efc3a29023102e19aa4c0c451166109061208ad70c6a2bbc12a863116662ce431289fb017e0a8c13687b70f7e1d148118817151619ae3358437166119ae4fd86251302260c594864b07ae032c41e83ff0cd6118c59ad1a309752a2e811863515de0a8c12a86012a7a2cd459884371652192c43694030722061c2a0424190ca0cc415f94310c62552c545824106d1552e5998aef0342059c00f84d2a497153c9255549863a0d52828c16320a1551ea138590a7bf08a49ef554588e612a2aa1d1d7074155063199430a3df47bc04f553d8c9254f2a9fc251057e4272a9ec18f280554ee026944e833719440cd829aaa7316ec0cd85c0aa6f14742c54197832e15041be803690ff21fc1e844058d6a179ca7f858d28da146c8d98405255954d677d81f71d75548e293944295672acca914e1f8b9e387aa99c55907924c443ed9117200d54c60eb8decaa5f2d145a38701162554b63298651073154ae5a68b4f0e022c62a94d117081243ac8d05527850a0a040a1552585020a1407b813e9567549455a86f31565549637d86f71599548e5688ab70e022b3a97ac6c125e948fe91f90e8aa430ed4a03858caa3f0e94489551da80e4e9aa8dc6a50d621f6aa8cc44d12ad501e35686bd0fb515de1d48576a497501c11d523b8082492a3efc63b04ed1686086923a88cb1fd49bb80571fbe025403d804108ca4df41c285a10fbd545e083924caa2713eca0f4c058b1a162c34684fb180917de40888390bee0feaa72c189045a06b2335c6230cd6139c2fd517587ea0dbc246882710561f143f6854722ea4332955d0d30f924aac247528188c64a02a68c47f01fd4fce23193f28517081404a8bf905154fbe02b804127dd532688b91f2a97b0f949cc54b3949a1bec5284bf980ae2fe43b28094a96301b429d839ca95b401c23b8475241e453a87dd0fb079551a699e94c326ed06ce0d98e94a213153c0ec9108a8b315642f193c6a8a31a6c9b8543784aa0c7c7f692dea8630afc82c53cd86ca4f3c1978100a5bf189c177826aa4b70c348224895860e50da36bd25b02be4142196c4b3065a4b7c36b882311294a1e31a93cc857318d415c82788bef17dc3504e59a43e419c2c64bbba37614748c292870946163a3d1c3ed176903ae08686c1177503a603d81d502a23964075873b0ec61e8c04980e925d52f4e5908bd3164950762728833908e20cc2875415817a30a2a03c7b10f424522265c4cb06820364375860d0855500e19480c90f8503ae3d081512472005c07592eaa243146489053fd80ae4caa9f8c4c522154f8630d9102a64729349918a4aa7ab1a2c3ed53bda9660daa97ad2f5278d4eee198824506d1091e198824706d14ece199905c859f06f419182cea7630cd43754c399d0a30e465c53ad866a1c5c1b451659eb64594735528f82ca134a1ddc3bb251d0f8e06b80b907c6115284dd09b09c14e9e1da858e918b2314463803694ab0eb49d8459d8b3a4b3a51fc1bd1d5d289e51f8a5505d6289a9d2c09101514c9606180a8949f28ec9928a4ea73f11e4252536982b6185a079c1d701e54d5e199813ea64b0bac511485380da0f0442953238dfe293a985c37906ee0e92981d4e91f054be60ac817ea5bf12cc9b452dd856e0392968c64d0c9e) (ReplayFast.packedGroup 6 0x23b649a83671ed917167b6893506ce0ddc5ff8c03280e24bc52a88ed069a06841da837d006a008401483ad06f241ec04f833306d20a0c15985410b8a05ec72893a72882130c9d8507b86ee008468a80a72a6a023c083939b1c1924be83d8a5506920ddc7b485d1126a3aec0fc85ef125d41ee7b6893520330cc4110828306d139464958229122d35be4d389b70de626ba5e5c9210de62492599c37d06f216cc7e64a55926a0ddc77d49d5a9ae058c0b2893e929f26bc37b89b6920324044d7477585c202fc6ca471b93aa1bdc4e943638692240438086f7266227521a6c93506ee3bec5ff8c0306921c6c1b194071e4a1dd41a6891086c71c6c9d383631237509c6b74363869224d41bb8efb06c6246c9d3828317fe0dec77682b506a625a449b89110de60bcc4b68f2506221a14599491b86a625aa480c701134d23b649a83771df60d4c1a4471b86c60aec159893506ee3bec01a802111ca05ec26981c91d750d8e480893506ee3bec5ff8c03069223b4a038f25069a0d8c3ba88e51222246c7288bcb0e363da448485a512491dd61bb8bff1806501c79289351df6072c75d4363869224d41bb8efb17fe300ca038f25069a0d8c4b385db1e9d0d8e1bb8f25126a3bec1a483b507660eb4019877506c616fc199832f1ed204142e89113129d23b61da858d120223b452a8dbb1edb24d41bb8efb06920d4c985895694ab24d42f749658d164e64a8e48ed920224d41bb8efb069200a41d6835311da0da484e824706662954473809f1f75240649a834906fa0de4296853d20421504141828f2032241448085b120f60da44b24901869224047b686ff12054066296893506ee3bec5ff8c030692501c80c8f25069a2592854c5b10a7940661be83790ca21504a038bab850640624b2c37d06f22eac4b2507b920a1bdc483505f8c9e19e43ed4fa1853e4b7a728cbcb0e3629526ddc3b5075a2b5c15d82470b89302e4be897f0de62612599c1b703720a1c9cc49279266249a49ac935049e24d459985871ca20d241bb8d6f04a23c946058dbb1f42244438089229f430df41bd905f12a625ac17686fb128a3e844eb505f86fa0dec17982f10de624dc4a4896d1f4318fc8194dbb9b762482776cfa1120936ee4e982f112d135be1be8377006a008496d86310a4d2cce49a8b331ca20ddc01a802106f23c947a1824f049253a47dd817f1d7624240e884d2926b27241da89350b1527261bb8bfe926b0ed42c6905f139239441bd93991dda24d24e4c377180524d682f8935138700d40108bc892ab509c0bd4935876a0d24599858d0cfe0de41be853d1ca20ecc1bb80331b76270c6b789c920f625547928f6905ce444c2cd88d5128e041449a833d258d27264e286f9139141ee1bb906d8b323da24e1c349166636ec1da858d0cfe0de41be853d06ee27344e189d1129e1bec4b3906d048a24ba836c1bd0b4a3afa7ddcf691d76081468a4b339ca20d241da8377075a0de42f193111f762ffc83d90a916663bb48368d34a1530ed48bb507b86ee2ffc72883ad076a178c988837d06f20a0c2a085bb20f63bb42c5507b876a16327ddc3ad076a178c988886504fe3db4161866106fa0ddc1bd94470a4e46c27b6c3b520764164318858884ff09fc30290589ddb0ed41be802f075a443c33c905a9ca30ddc6018e511dda093c7dd49c79eda271a7ddc3b5282a501c2c7837706fa149c31f8379074a244c47789391ebf058c2694eed876a3944a0a94070b1e178c01a80211dda4b6c0af837906fa14f41138f5e9f4323b438089029edb271438089649ebf0ddc1bc83a511de25f44bb897f03164f82776c34906ee0de4a13824d1d330e94746c95712fa1c044bf4e5186ee2ffca904e3d8cf235ba69acd35139e273438089669c27269c4d786ff1345377633c8d6f13a21bec4e64dbb924a247c37c89209adf35bc37e870513a935be4b686f912d134d669a896b0dfe25a269ac7050e06274a66dd46f091d0d261a48cc925263e9a623c1271fc12e963bd87a11749311616581c497c33f7c3fa8c46975740844764ba99f3248cc7d0434986923e9a5d3c2bb20f52a86320827a86930ddc5f08f1f01420d24550446581be00f49ac4349808242a45f08f1f08ca0de42b283b506fa0ddc1c2838309f618a48bc858b0b8e093c1288bab0a7a0e9479e891312ae23bc4bb834902ca062c94b446597c23c7c1bb80a108ca2a8668d83cd100e36b43a6946a88cb34d479e8be11e3e02841bc8aa11f724c0466d83cd100a200c40390d30fd61d346ee8dbb174e2ea453e846495432f8478f8d6f237602840848d4306f200d40108041188a13ec0bf81a11542046c71e4c4580824ff41c280df0fd235646228dba9a6b2f8478f8d6f01420ddc9df84f51c26394469a8dcf241638ca728d3011ab2441466d4d6f97c23c7c050837700423944779808f020e384c9f38d6f26023eec74681d51dbd35be6ee8d6f03aa360a709cf6d1a363d7c4fb8e129ca33cf49f38e5103d607447764e519d32076472853e786f20ddca8f50b9886a135a605cc0b05c60b944914c0b92220bac4b54be19816171c5f0837906ee3d24a818dac97c3302c1138be10be131363288293052e193c85c4be197c2302c2e3822717560d9c79e834b1222072c76f93011b052f8660585c7044e2eac1b38f3d069602f41d9802f075a)) (q (ReplayFast.packedGroup 6 0xc4c187834d069215d428784a109d318ec82b84e88aeb0ddc086892f1241143e1a4834d06ee3d9c4e986951cba24840ea8ea882cf0d341bb862102ce143c7b3862b13a615d4490462b82ce188427d850f061e0c4c1a482731202127c32181db06fa0dec38086fb128a275c819895305c20c441bb8e5d02d2248a287c34904e6059c1878313094213a4327862106fa0deca0a86af069a0ddc7b38349069e424a274c9b70df6269a0b3c313061e13a4250862f02ce199447b416789d20c3c18984a10c4213ec139837702ce27545e141678c5e19341be837706f61abc3ed867f127a059c72e82e1129913a631084fb09d2251445e862b04e60c4c243830f0a1e127c4c78437132e0f5c1fd88190e8a3f24491450f8766427c25244e98d1e0d241a683771ece1a54310857504e60c4c187890b0c460ddc1b6837902ce399c72e8fa1021604343de8d5f1bc63154637884300fa02bc045850f0eaa13a499c468f8c42188c13983490e060c4c243830f0d1e25044d18437093e264c4c683d707f620643a292c308a222ba347c6210c4609cc1a48313090e0c3c1a683771ece1a3c36188eb11ee095424f843711e223cc32583d707f6203c40c87470e8a13fc7d046c3869a22d2310c27306260c3c1a683490c421b0c24e89990e1f11344ba46c386ee0dac4df8701137918861be837709422e244cc4273869a0ddc139836b06260c3c0ed89630d8618844b546c3869a0ddc7b381db0e1d09ce0ed827312c60d341bb86c312d63d9c387c57512211b0e189830f03b61886250896084e70d341be837704e64a7c0ed834d069225ac1bb8f670d2a3c92139c30f0626042c0ed834d06fa0ddc31086c304e61482361c96b069200d4010831102f6509c4b486f31fa225b2310c37d06ee4cca189c30f03b60d341a48377006a0084189862112d61b24186870f02f6060c31b9049284e1b0c71e89668e1f076c310896b069a1b24488830d126e0ddc5ec892f12c6041c0b4877486270c4c310c34d06920ddc7b3869306ee3d62189c30f03b60d341a48377006a0084189889f0d920c34310870f030618dc8248ddd0d851c3e1a6834906ee00a41d688a3125e248437d8705122e249448f8fd30e1e027c84148a3869a1b241a4810711462484382891f116b093c2f848a386ee0de43ba88a31e8a3af47078da9039205440248efd22a2028468b48a383c207543838eb71bd2028475a89f719ed1dd61bb8e711c86378c0e788a31ca5188644f830f069a1b2401a830d05be0c4c1a48377004205ec5ec8621125e041c45a8035004205ec1bb88eb11f205a43ba8e70916b0ddc11989d51ca6378c451c0a11cd24a1467746219242242c47282ab0df61c1431089d5124a247c135870f0f7a24243ce94e4913f0c4c44cc34903b6218e1bb83791d3121561be837702c605944a289bf0c7e14a2383ce9d03aa394a2b5c34d0b6a09242f6449d86fa0ddc24e4313806a008418989c310ca060a189c34d06fa0ddc15c8313093b18c42944313862626fc491830f069a0d241bb894505da05a473887751cb90c4e187834d06920ddc01a802106f61b2431786c30cfe0c3424e818306261bf42b589bb127e266448c871f08a223e445681630826357c05f89888ad71bf41868035004218bc24e818306ee1c1c49e8941121611447b3871f125e15ac45188eb020e27546f18e6b1cd2051484047078dfa0c3401a80210c5e12740c182df06ee0a7c31587070eea247c487871f11ca27547358e4304d6153c3db857b0f9e2154964900925f91dd61bb8379125e05a40838e671bc639ac7218469039e4bfc729882701423f7c5b88cee8e0f0ddc7b34313861e0d34364830d006a0084317849d03061b0c33c8377124a251c18989c1095315c4728449d86fa0ddc29043138c5e0d343618679061e1b241868947124a00d432a834906ee008438389d111323d9c38f90d325b6241ca6f8163020e378c97e8e6a861f12a4468830f10ca22fa187c8cd0952234424e81db069a09943ba889f0626234c364862f0d8619fc187431384ca12a4468849d03b6230c1a6834906fa0ddc1bd868d0dee3c8c46a83131ece40cc34986331b4602fc46447758952114446844a9893a076c461834d06920aac38086fb11a6233446a92cb1fa618e445a88c909c212bc2609087119512760ed88c306920ecc1be837706f600a41d680330952127446886fb0e0a233446a88cf0c9e1c3c7e98679282a027c07f88b50d5e1f6c7e7863b118222fc1708dff0236341224ec8cd03b6230c254862f0c9a0df41bb837b093a1144464889f10c61abc3ed92870cfe22fc3ba88c089530d241d984a911a612ac380844311a127364e689d10de6273a806c30920193db619890149ca305a47384bcb8ade246252ac91711ee24ac49e8983135d24d6261903c925f537c7b348ed86fa0de485441db83b6418c1a6834906ee23b47b385d51e9d23b61bb8379074a25ea45ec905137e44c44a245c5937615d44e741db86ee0d347b385c506ee00840478ca1117a076c75d45c5868a0bf41bb834d1ece0d247a783771d76153c03f83b306da008401985d507a2201440687c90f16052c08b81051c1a4a2c2348ca11de63d621a6c349076a0ddc49a834d034229547b68c0317fe24bc2e2833111da501c1b482bf05661634a2385b509a63aec0e48bcb1245) (ReplayFast.packedGroup 6 0xafc0ed8443076600a41d693bb0146027c26184e109562254107c913125223bc107893883b725cc229844703b6219449e41db84ca06d415f8349030e08844db864d066a0d94a0a9521076612944c388ab017e372c349891703b612746b58169133108860da81872a7e26da107c2a1130506d60be8961036a05f4a8c41b582fa25a41a4818712da06d449b8627054a2584107903d12920ba4746843509c2256c243844f088222944ac80bf21120ffc40b87be841f05f41a4896912c206d449b82a50c4e09540c3896d095e1304261895b11b20334110894905d2083c4528e8d048e20f4115424782fa25a4152881d0f724224115c44112b10886066817d12d219141a48d35030e25b41be837b0d0a40cc90c8bdf0b2616c449389c70652063c3c6827d1092208c433883d12c618f44ac420f82fa061c4b6896912c213044ad84c311b2033425781b5126e0a94222881b12b106d643288630691061e0be83490d9e061c10789cd036a1bcc4b4822b06921bcc128822106ce0bf4468422186921bcc4a88251212a250c17483270c4e0954334864706f60de4490826b12620cc45998247138a0a0c14e82bb057a0934110890311621edc2c9818b111a1b643e184af019610ac4ca426b86921bcc490895104a2250c17483270c4e19a41d9837d00660de481881bd0fa61f443dd888f049a0da419988e3020a09ac8108dbb138a169436c811f1be509ae4908943006a0084481817b04524282126c29d057609ac0b189028457061c0be8349036a1bcc4b486cf041e273483283490de623420dac349030e1b3c10789cd02fa25ac0da90650692061c367820f139a05f44b581b5056635bc126822b07660eb425584e1086a4ecc26b424d8692061c3678c0a8457061c0be896b06921b3c10789cd04a21b3ca0a817d12d606d43209419076a0ecc149832f27a906d60be896b0692061c367820f139a093411581b4849b2514482824d02c6248a126d44709a506d60be896b0692061c367820f139a50541da83b306f60aec12681b50be20da41b38293065e2592115c28f05064172107c6f90dea274a0c3c187041e11344d7420f92fe061e48d81871332246c38741878692246c1da83b306ee061c229844d088e22ac4328987094a24f405f8dcb0d26163c8834187830e083c1159541130d08aea0a81870d9e08ac221893b04e605a448a42738042246c01a818309a5083e3348647041e25ca115c64d076a0ecc31a87db0d160bec943420f82ce188c48d94150c9a0d241bb845110ca10dc453893912e2095405f83d7041e20642fd83ff09fa1a5c883951d1b35083e151874527c6244a0c3c6cf02fa0d24a8c830e82fb0d241a2817d0d9e1bdc187818704e505f60be8349068a218a0bec17d135e061e226897e83030604898417d8692061c107817d129e0ae45ef85ff0cca0b3a0bec20f030e110c48d822b089a2ccc4c2843717be17fc333868508a21994477896f12ea229c4b8894b12ee0a9c0c586250196192c1eb8257063605f2115c3490e0608aa107c187041e0aa4221831d06760d36226898486770d243818437126a4cc41898667089a246c2c9897b11de25bc4ba8971129616c431283d704ae28dc4bb431d889a261418985ff0cc90aa61a4837d06f2253c49584cb063a264432582cf10ca1994810893d0c66266c12a829f130e063c4b984531156032c9b9420f830e083c49588df05520b3e167891b13310b3e27d88f7006a00844328181226224f2154c31d06fa0de44328665204224f4319899b04aa0a7c4c38649031e25cc22982cf1155083e0c3837d06f21134107891b08860aa4432902108a20cec49488db12ee24e44538649031e0a7c0b480c9286d0cee4c4892d11c226e449f88ad063a19240c78255053e0b3e96180c91fd90aa61078187089a219417888ef125224e41538982845711344bd420f830e1134489420b86fa0de44bb902111dd061e1a48701068a00a41d688d11a6a2404139820f11c60aa40c389510d0a40f419d8bdf09821ba4493809f132a16c406689c7031e24841a2827306761a1469a8701110a0b74180810712860a7ca1b816321063bb20c3c20f06921c0433782e506a20d241a68901068a09cc154818706920d1469a82490bdd061e1a6825711c60c7c1a2837d06f2249c49081bd04560b3c3e987d50f5a082c0c3818f0a8a271a105c76d0242082a1a6c8e3063e09cc1a28d350b2616c42da89c7124e063c49081bd04560b3c3d4820c85530d2469a837d06f2192432589c7132a16c42a284c1051e1bb2107c34904e624041a28d350e020de41a08363126a130c26592c10b2616d44a88995138e2d044938ad304ae19bc172818f041e22c415480cb0eda1f4c8188920841f0d241a28d35120209cc26183412582271c0c7834d01a2039c0a182d101221f5483b87ad1dda08b4107434d868244ea189c34127e90c3e4a7896084ff18bc13f905e857326bc38189a284e71c6c38086fb13ad059e1a683770572059c1be85210c6e22620b3c27302ce00d4010818284e70d3415c830f062609cc27488988573059c43281db806a00844aa818282cf059c15c816704e60c4c18781db069a0d241bb80210a1e1c0437d84e91a6a275c7b389230ad624cc115892f0e0e3bcc0848885049e254c482885516d913a61a484a1061a13a2287c16704e6))) (q (q (ReplayFast.packedGroup 6 0x164c2cc8fcd12ed00a60be897b0302061c4be8029130a1be41a4803305560ac41528957114e24e4393844525ba25fc4b780d301a225c419688da806725f44bd89850df20d24019895704961c9c15d897f0c3619a432c887310ea223441c89ab12520cc41b082df0d3e03662b98912806725f44bd89850df20d241be837b068a1cc432e887b208600cc16f80d91296097c33f8223127218ec30b829310250366171891280670c8437c8355046e244a014c17d12f606040c3897d006a00840148033032e1bc4388871d12fe255c30d82ab0cb221cc43d87cf2086064406c828505020ad41608939114e0bbc0a288db118a130c260813f1296039c337831b05a106461138243122624a4178954881b305f44bd8181030e25f40cb871d12ae0ed41be83ad06f20364810901d12ee06442df89290462166c78e40d9830e25f40be897b0302065c38e895705561c4437880d912de25fc30d897b076a0df41bb865910e621e44228843035a25d42c6901e835b0de41be902112ee15bc9f48fcb1252057c96b40d9914e255c1f6814508b6036446d419786921c144ab824b2081061e0cb89850e2a061c13f897e832f0604161819712fe1c8481d419782fa0ed4367897b0d1a0ecc4ba85890ade093a0c0c17d12f623bc0c0897d032e25fc0c386f10e561c544ab8985054e08e433483210ad625dc2cc818b0bbe4b141e68891112620143cd88610fd606b43d285dc832f06044be817d12f61c841a4827f130a1bf41548956830323bc0be897b006a00841198975055e25fc0cb83490e0a1be44ab8985066a40340c08938832f25ec378871127ca26142b58873032e25da157c97502fa25ec1da868d030e1bfc2b78589049e1c744ab8a8b1225093e4bd89850ad600bc4bb85991f8108ce119817d12f60d240c386f912fe261431b941520bd08ce0be897b11de08cc4ab87270e3a25fc4c28e8110e622344d58929048a05f41da80a90b1a030a119c6f111de0abc0be897b06fa0dec11c9415041625fc31b8711130a0c8432e887b20860d54119951b0c2e1a9c16f86370d96244c171894a846725ec1da83ad0ca24c44624859912ed088e176891284170d14378865512f61a34740849d0e6221ec821835112961a14274893905de4144489417d82fa23bc105897d055e08cc378872d0e4a1c644ab897f130a0c8430d865910e621e443a887b108a2234421879d1072410c8ab92c5044625d4319862a8447164c334897d0c361bc447782af0b8e22741b68223049e25dc27285a52726167c2f585650d3a1a7c28693f725021ebc9e08f0c849f164c1be83790a7908ce0be820b12fa061c4bf82b911de25d401a802102fe4a3c4894223849224a45768912841723bca0a837d06f619343948451086e061c453897112fe0ab4065864b0c5e417c30b89850cce19fc4a58257064e082c4ab8223049224a44898189291a3f5a111c18712fe1934a0a837d06f618bc30b867f129617c4a03891304660b8c778420b804209441b380ab0616023a0bec17d12fa1ca438f818712fd05f61be83792042093ca0a817d030e25fc15c89750416255c15d83671b760da42f68293280d082e30e818712fe0d24a0a82ab0df6196c4c2887520be1ee431d89391f92244a0bec1a104161bc439687250e32255c4bf89850556186c33483210cb221cc44691570daa05f42c989290446236c2598971087205144534633857225fc0c3872d12ae08cc489462b86aa14a617889128573505439286370b0e14a41a4905f130a1bec4ab82510572189e8dd80aa84bb097431d86168c431934a5745c58cf218bc8be452986fa0ddc2c385288aeb0a1c14983608ae3408c41e456b86fa0de4017853c8a8b399463b81d119051486823850f9fde3c6a0cbc8450b32215a017c3b5004200bc01483ad00660de4a9c81970b7513a61be837b04ba5432265c31b110113062619524893b193432787308853030c7a843ff850a4d820bec5a5259d03660be837b06f2036421584dd295505f60be818712d50ece1da837d06ee18c493b436386c6248c5e5891e86c717142b98571137d0d46153831b05ca19aa1a6c31b05ca0d52126c47504990a361db92a6848f0a34123424193ba090219dc2a729c90a8e1519088866722cc5dd431d85e22b7a115c6fd04550c4e0238384861f0ac44c042cf89b25122111c24304450ae639391e8855318bc39142a1878252c20c3c68d030d05b601e816c81771e4405d427d8b96527a139c475287909ae90e8e6284ab0244918424d8c1a4a92123c28508510906029926a8457171c5ab4221807a5042107d1f5290d076e1b887fa836b0edca394187836a0d240ed81871c2609440da834903b6061c7098d6f15ae4274159836705be0a74141833524aa29520c3d30b03b625f41a481870dfe25ea0c3c1b5030e083c56b8984841f076c0da820f11da08ac48188fb04a2186c322833506ee0dec84e909506ce088414e82bd05660b7c47388a111d6063c12a865b10e621d4a0187b911ae4224261831311e204fc2ff88b70216104a115c97d055e094484e83670442244c15982df1252260c49c4221a13a0a0c19a9254841f076c605834883b7076c0da82bf030e083c1b283350699083e0ed844d036a061c12082df036a0afc19a93ad049608849ef92c72776083a110c1b505be0afc9d6824b036a) (ReplayFast.packedGroup 6 0x48ba2eec34b029916e60fc92368aaf155c3e4459f80ba0104814937700e6409c1c242b980c64e342e5880325763f7c15c8ff68b37200c7ef85b889ff166c27f859f00ba0f3440187f526ee14b42ee8cc70ab2178ca848c53217e46ac1e28cbe8bbb0f344018fdf29d2314c2dcd22d1901142e1f6850a8b4b0f34026941a8b3f134c050837100ba0f3401f9029100a200c40380df01c603748698fdf0fea1d349bb92e700e619240d18cd500f64e4485f823323c516761e283dd0a21166e1e6859980ba15f6403874d0af746fc6e545799b96482c7174573a17e0f34020805d100a200c40387eb0fea1d349be838525ce50348df850916a515c65f087488adf0d2c794456b99aa19c4673453da4ea4d2a294d1d902f114461e2931120060eb2285c68d028113fe26984ff007e40a406f8d8e89ff134c274c3cd24ea3ff2271c05d20524ddc03980e309ca062ca6185d30f31136e03e92568983178c35692b889530f7424240218042494a253c021233912760109400832b00840ca445d8042401a228c02123910a26010828882e700840b944038042469a1efc02127090f7601092d2877b008495943b5804239ba135c02104d50ece0108ffe82e300840b843ad80420ef201bc021006d0e060f0924a865351f442e832886fb44f43b1437b88fe4f0ca68437983e203ca1bbd29b23890db6977838086c721ac8ca40f583ee03d21b0c109016e471a1aad47728f21a9c77784a686a348b40dfd283271903d6165846d025646dc3b1877b0f4206fc07a425d8a3a09720dfc011037d0d268aa912e867f0fb49f94331a63a20ba196c02129590b6e34482da8653202c99e43278a5a448a190c5d50d2a0c6e3b883ce8127017423987e709b6456408b84150126422c9734301878a11cc26c930885e72ebc1c242f1807e201440188070fd61d341c2838300e6058403842ef83a20962161d26926b50b0642d844126b50aee02e8fdf0fea02546fe9376857318540c793a117f60ab43cb42b5a3fa47ba158d41f289e0f3c30a93a109ca18a4403818b0e9a1e64156940c855f1394419937a855701741b883cf2742507c40281a109f64a22152d41f298a513a13fc15103aa153c20194b484071e8485181d523e2508474b9109040619dca47425f834a51a212ed35b07da53ea065c3cf283e513c30a8803100e18a427287f50e9a1434973940d107e032c2b8425b804245e49e9808304320f24a849007247e4b4c81f920f052a0a0c147848101a105be2a7815121461e3c3d0857d0c2605ba106c05700f600fc9d18bfb079e4aec0d181a9100a200c85187a11fbe024c06483290e721db43d5820d02a207542a792eb0af615e4337862309fe21041b9801707ba48e212cc205200244d2127c6030909080622f80c708b907f602b8803100e3f7c3a6809501264c3c8e0820103fa032488f4243804246ec8c2851d06660204029855921d2494c2c78b8522e2496c0ad8182836707e40d381c9036508ce12c825b0e6d08c65738af70df62be2111c33f0b72405a105c12b1fc1079e521814513c50646042848321d9031e31e83de818b031c00280c482cf498ca1a40d98042442c67986ea81a304fc8f740338c96095c33a86d5111e2244420881f09c6106c1c885408053429477d4021a61608cc01980210b8e00a40b386f1113a25cc39287290e321cb44bf897d130a255c30d866906420aac32c8873111a1b54294861b0052059c37882ab0cb221d441c836d01a21a84231949c806725cc01080290066059a069c10d13d100d60f38ca080671c9439487190e5a00a40b386f1130a25fc4be89570c360642017c311022100864b9824312de00bc4be861f12f60084118802902ce1bc432b822310e61f6c4468667006a417c33f898512961674193892900661b5201ac24312de00bc4be861f12f600a40b386f10cae21e442184df09ba22741da837706da25fc01a858912ea15bc2858f511ec63d6c273846322cd00d601083b506fa4a82017c02f12e60ecc01a402f92f6088c014802106ee417c4c2802f0ad641b44bb40358052059c390897f12f60ed41bb820a804300a40b3865f12fa186401481670de2195c4bd8231004221d44088619048625bc014837706f203646cf8da108020f5c1e688030fea4b9a010c5ff0c0a00a40b38377006a008431b951b01a625d449c8913030612a206cc97f01b2093c49c82f31225093e4bf897b00520ed41bb863f041716244ba856f1ecd03660148167048625fc43a88390c3225ec4b786f1076a17dc4b988c709ba036431f858912ea0d8c79c93eb0602252a06cc97f048625bc4b9887910c225f44bd802902ce1bc43218939017e229c06c866f0cd21a444a589850e3a1bbc4ab85930416177447782270dad036601481670de203648f042438052059c37883b506ee25ec12186190c72197c31e864112fe25f42c4897512720a9432c856f10f221d46d488431072144428582670bea1a7a121c37706f6090c2438412848700a40b3837712e6137c7ac423380520ddc7a7423192f600a41da8377075a1944327931112ee26142cc8c08844700a44e441ad879a49941ca419780822fea0c8c2ab0cb2222c8ab4187866a0afc38b836480534c2c0144181820e023a0bec28705260da2069c37d06f60972068c61b0556477c32c4029805225ca019c37d06f2)) (q (ReplayFast.packedGroup 6 0x14860508f1716fa3cdc27a8d50831f15941b8805d079a200c403874d237e063c2908da528b635d20c7c3cd100e1d3440187f5100a1fac2b2815f06e2063c7b28463054b48e475f418f831e030a12ec2a50c8a0dc405e805d079a2014401880721a61d348df865704ba51c47de465780ba0f34403874d237e201486980bd04ba3f02152c645054a057c1b8805d079a200c403874d237e138ca2d8d7e89c7032c7b042a582be195c1e688030fea4ddc403874d100a434c0af916f256a18947b480410316138c5c6418b80824e840c582a48caf032c7b246559f6e172c2be46459f6e53a478985d30afb01742be83d28c87202c3da94e28ae714ac2b9863b80ba53ca31accbd2602317a2b9c57301423fbc1b883cf2a06201440190d321461fd497384150c6a372c31d84fb0aee37646cd827d09ea354a2bbc69b0aee3fd231dca1d05820fb492f8639a51a354a31ac0a10aca2dcc7ac856516e60dc46d58d8504fa2df46a584f51b2915ce2b980bd00ba0f1c04186350c720f34402880721a61d348df8dd704bb461412e8ba122e518e60278fb51876461428e81bb080e45cc207924723220eb231ac05d079a18ce403874d0c3b46fc6d3461ba1a6136c23493fa8ae712bc0af80cb879a201c3a688030fea20143f5804106fa032c9be838507e6138a2b8c299052604ec862452b8242134c01f902901be317a284c11f08da521425d8547297d0f6e6218c5e831f089c2cf412586a23202090c1250242063a13fc77b0f4207120b7c5592319048605e81210aca0ac40b7806309a609fc1ed810908f20ae4028840b071e436ca8b84ab03d714ac0f543dba27243d215cd0bf1ec109fe031856501020dc423983bd078a1364861855f0ac23bbca4c920326c647fc9ad8da7009209fa0b7c1210562134c2b882b900a2102c1c78ef309f605bc93e41eb89be1b120b7c1eb007e0f34814880501be05bc6bf42b99a2a028477d427f9b4e383475d8f25222601f4057815103aa03f20aac1d904fd048605e82b9024205546eb84d300920f6c205920b01be38e4917936309b23ef21edc06307b63d8c8f384e9a9da1d921edcc07009202041de84d90abe158475e8eef02a24d8c8a88e0e82ab020414490d11ec237449058bb71c6904862c983db0242018c85f8e9108e60f1426c930902a90f6e040828900c642fc0258dd085730ae41ed80a11a7d0f6e0408559051202842f193c719aa488469b8c4319cd0ae602e84d305720f6c78d8dd718661d243fa92e7082a3d9c028840b071e14ac2748fbd188614f471c94831f8513a623984d92932480c8ac86c487b702f405484e90e921fd49bb852d01020a242ac83c908ba0f6c23c861b0b8e4c442dd832d0d9e3834a5d8da687b731041968f608573134c2c985088197010406541fb83f615242e5938d1016217471f8d9100821d0c15c418f831e15cc1ed84d28ae715cc26985cb0ae2540c6c794e919a915ce2698d4101423c742b8c03f14ad012e025850781be4d6222bc22726490ac62698263809a141ca17418f824a115c0c78fc100c6375c8df87490e9a2f8495f41ad809607ec03191bf0ae20ac20c7c2630249048603190bf009a43d41e681ad0242201440187eb1fbe1fd41c183851fca4bc4280818f107a2084298426388ae018c1b880bd09a615cc9d285f70c3a00fc031826300a22edc779927d05de18ae6bf920b1be1098e031862b1b5a35d413194348c5746fc06f874d0ec2201ca1a8ec08c3b18745db8dd9241638ea30ec03f00f636ac75f920b237e037c0a88e110e9642f400b81090fb915ce03184870ae51486a7480c288af115c2698d3f01423f042908ee703663c6a30dd3af09d1185677d8f611d763c9417c8e0c8c27174c0d393b88c0b15bc78f834f1de117e60408473078e0eb2274c05d1ffa17d222bc4d309d2115c05e805d0c0a02f42fb86b50bf23bec5f6914f0816144c28c94c88c0b17dc5038f1c8bef137c35a85e728da163496885eda52a129222bc04d06fe137c1e69029100a200c06d87eb0fea4df497383ed082a0e9422b4509890e1422274c5ed00ba13a4a748cd5237e1d3440394351a8517b602e85ed0bee3c7c2fccc330ba64eba2fbc05d0bda50d429e88070e9a17d68df8d8e8bdb3c747e2853d8a7a30ca284c03f00ba40a40d683cd01be201440188070fd61fd43a6942f26fa4b9c0398509109513fe35d8bd089d302846a043938d823bcc086803926a50df602e8041079a06b481488051006037c3f587f526fa0e141c986291029080e360810d2a890496101837d024a134a18dc5d50d260c6a101c4ff0406134c62984e929d232321bec4ff040632f213fcb7102360df2101c4d30bda0494269837100ba0f34274803f100a200c40390290fea1d3407180dd26ee01cc32481a30bea09fc13e85cb0bee0dc403f8233040509fe32487a10bee01fc119827e8bef3a940508cfa8beb34fc0508f1a8bdb134c7da85ed1a620f6e1ed83cc8bdb3ed4269803f239e02847894419900a0fb45da84f686770a9c4d9833a824b0f344018fdf1fca1fd49bb818f0c924b9c403874d100a434c93f8121024a018c85f807b06e200fc98782330352478a1edc063217e00fc03d83711006201c7ef87f504661d347f2805f27224ddc973930f0c92063c0d487cd109a209420c85f907b630dc29845df81be) (ReplayFast.packedGroup 6 0x38e471d9127035a1d846f441578006005c04884a31c7105566aa8b7f0666063a065c0cb1bf6005e0018081031602f40ab812102be4efc0508155031a5014a8180170b8e172c2ea8f371a1a2dbc0fd418d814233520aac003031604849df805d017a02045b8920b217e3f7c40191ad079e4e342e3823302aa0632119cf371b3a2e3c0fdc41d1e7906366c08d7d0126360a0abc18b0196000c090815f277e3bc46c7801780ba01f41b880af2a0646fc157803d0b961d2c3a48233002e01d43fa822125ce4ddc134864b07ae06342768531108e055c42084710efd03f60a880fc8317000c04383910a56062c0fd80a1224e375c9058d3e83f7062c1c880870a56032c001849f1e35062e001818b03f60e44043852b0142057c243837d1a2907ee905818f8722021c295815f090e0df46d3418b8722021c295815f0196000c243837d1df5032e0c785d92a06354c065818f0bb20f3c40587b5100a000c3ec87a121460e44043852b277e366c1c880870a5601442ec834b03e6068412f8d7e8197063c2ec83cf10063f7c40587b5100a1f643d090a300060484a8180cb031e1764a81822703f5032e9df804f0bb215941138b7101960d2c0f981a104be062c6ba425f83ca097a0fdc5991a95032e2b280cb018607ea12fc795059613ec975832505e9063e1138003031e04849df849f1e720d2c02e8dd701be1e248df418f800604849df815f090e0aac79c818f04be0df4707418f82420aac113818e84bf01f40af805d06e2097c057803d01be0abc8df93b50e961d243a68d1719fa005c3fa880726560fe40a9946884bf057c6d48cd704be35fa155c003277e013c1c88227092e0aac71d8e031be2174c321933c855701f42ba8d9b1e4a3cec057803d0ba60aaa2bac05d0aea037c8df874f21ae17722bacdd9175a35fa24bc0a923764efc22e89f9074a125c30283671615128e040828919ce434471a449fa77e01448dd91850a3a0ccc24f84a322ba193432785750b22156439985ee8c3f1564a4d845c8c3b018c2be873f07524e722fac27b14e5167e2ac8125078a163c1d6830d0d7a11ec9b481828b37028467345998aca030c6a38ccb245635122bec0af00fa0544165873b0efa41f22bdd0a51bf50d8e031836284ff09fc3b1456781222d7212fc04127de45fc9be83850eca3f7c314874d0fee200c12f930e8a1746ec090c08707220482001c0870722000a271d0a32296451458044898d36421491e4125878a049220bc47d07590aee1e39500855f017401e80df00ef01dc8df41fbaa06333a065d5031b2901ce1a0924e800714ac001863b03f6089c06580730576164c0af82af082e0f342a780630ace2014401880721a61e847ef87f50e9a122434d81d929c230d427b44898912545c8df8d9a891346fc6a9441780c60f344028803100e1fac3fa874d0b3e1872157c2bb00c60f34403874d055d0aee0fd80a100ba0f34403874d237e33520fdc0cb00e60f34403874d0b260aec0fd805d0be907ee0af81fa85770174157d1bf1afd07ee2ec8371100a48e42a790a30f2a4cec0e786990912200c3fa88050fd61e849bb937d055d062e0618ccc819701cc0658063217e3ebc2be85c70baa3ee436e82bb0e9215ea065c073019602041b880bd1a6230ec1e480a11dba3c4c2ec83cf100a428c91c879508c213ec1d6921126b5032e03985651a622dcc7ac407380e6062c06581fb0c3d032e039818b01963d9c1f9d3011bad032e039855900c60244040815f017a02a485f80cb22f2178c9e98f610a3614542ce435188fe488a0c5cfb500c642fc7d784511c5e046c87a412588fa15841d64073817a04940c580731a7e07ee2ac851d230a142c2c74073831602f4092859302be34541e688070e9a200c3fa88050fd601742cf804126fa4ddc1c2807307e653620c5c0bd024a062c0fd805d0b3107ee2ac845d230a54dc23083ed0b8e43ea0c5c0bd024a02841e6880521a6164c0af818f0ab21174230848f0d1a16342e388070e9a200c3fa805d26ee46fc0c58da6831f030c7b341259a6204941e480811f6a30ec2ac845d237614748c282430b1e54dc1f083dd0bc2121427a8aee80ef01dc8e9412582be0df47ac40038a56000c0c781fb18a6049466341fb83f6105c03186550ace138c2e5938d100a200c86990a31fbe48b46f884f506a23aba2b9d5031aa5138e93c8dd8882f0dc46a08d310b9609f41e88ce7100a13d486990a31a160d462bb830f8f4653820fdc41706a20c3c9c688070e9a018c0fd861c86a33edc1a88edc882f15cc698418f8a56000c0c78cc718a6166c1e6418f817a063c20b84e31a7e187e0318599879a53d46eb44e38a3a46141f693f3028242cc1e6868d0ed6200c2c7944d28861fd4271859900c6545491692f1022e3b8420a82c1215916665bc917289c73efc6a082c12611105e0c78fb51f6e147461d80bd0152166416194350bce3ee20c7c18f082e057c27190d10ae73454290d30119a9105e0c78d3121a23eba187cf6904bb4c046ec418f895e057c02e83cd019618ca001c18f0a5615cc0018cc729d232fc2318c8d267a201474b8c80831f14ac2b98cbd0007191412e818f01420dfc2b2837100ba0f3440188070fea1d3497391bf1bb2172c2a4827d0a42105c9408003205217ac4bc899d089a11044e5898b061e187c43a88110801))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1404080a122f24f4c31b8063009e14540388ef30b3a27e49108f310092349c6688d2d19ca037c1a784cc80c709dc00280a10102178c00183710ab201c49e383bd24423cc40248cf11a4e33e46688ce5007e017406c40498006018c32287630eca1dec3a691bf00910366236857c81a33e442ef8dbc809336fc6a7866d1af1001613b85e300060e442ac80050092314404182190792493c03889f907be11ac8bc4049800609dc00285e30ab201c49e389f91e6232ec81b83bd19660d3c2b381270f0a052a002c2770bc6156402480d1000609dc00294150bc601c48bc93d30a2a146c35595331a51034613b85e30ab203441e29311000a505403884d922f21144087919881a3018c0018f3104ee00148e180d11e9a3ad46d081d7091503460318003008e062a002c2770bc615640028049a78e01c2002c071000632d400280850ab211e422e83bd0006066469480490eaa4322024c06300063f7c8e88f9a800b000c71280710ab200141de808300063cc40248199021e22e2024c07d06e231cc62c8c7d18a2012405782cb02a2074430e400589460e4413b941500063cc42f18559033200141b182190792542422e80d92622493c7e782d9093603442c4436399e2349c67c8045263219b2002c003000a155c73f40d98bc608641e4924f08ba020c2ac864302de162406c849906820e3c00c817685b33cc41d290ff147100161b18883000a461a13bc0030ab2166432f80812376013c03892e11de60ef47988b6104ee2ecc6fb8e230cd2312c67242778b32197c5b08071009e3bcc4fc8367000618142ac8081077a4b8420e8f310ca60a6414382930bfa181c3278c25027e09dc16c811f14c229641738a62883b166432f91bb00e2013c77989f906ce000c3028f310ab202041de92e10cb21074334c45d2716187a20ecd27027a107408f8a588cb3000c32c8f0b02aa362232cc091027a000c5b8811b0ece296486b81cb0cb1197ea2584a28b3301c42cc847908ba02a232ec27b0c821aec255465b874a2a0a32cd0d91db1195e0eb8ea08177069c7f193dd01761d921fcc3f107f2210232ac1250a2102ee05d806e82430f2408b8099024212ea038c00300e23e4a2abc0452399122e02191828317311c7cd40718aae01c4031848b00060dc432a818b2386195c6e084d31c4a02bc8c48ed28caf155c24580710caa062c8e1845100c6000c32b8b0f1f35195e6b18dbf008a311a32ac48b0aae5054038806300063c346168dc1196a02048bc80df247e476c7cd464580c6000c8e88b711c45159e03180031fbe46ac8e883c51965155e0018556892336845e38f4c8317000c7864071891615642b2800306e20e440c580790ace50547868d290bc6470c22e864309a611842c480451da601746e0868d011205443aa87590eb61d3480480710921190e2f183c9043215649889509010648fc2ba80d188d640fc14a828301a118ce2ac91630b16163c2f086328acf15940c5848b00063c346948f4f2a1214b497287550fea4dda245c567091518ee1a9823d23ee052a245c5651762062a1ffc3ff20d6122a301d441092d166e7688ecf1d6a48cc6bc415d890a05741f48036892f184424286030a4d093e1ee824f0d8d062e0c584968aeb021490983ac8317062c0018fa28a570d9c3028a76831714ac0c584a30aea166c12180031e62134c7868ed31b82069c01f805d02a2099c06f8ff28c670f74363459b8aea01440c082430b33000c1b884d31e1a3b4c6e08e25034e012402e807f02a2037c0579433234915d600185739f26155e2688f4e8a6f057401b853187d202e2295c003014232d2285c1cb03ba391a284d0a51e1913e675a81cb1ded13b68528c8c8947000c65a442988ba00844f7418b80060e4421484a3092e5054050818b196d128e21484a300063494688878119a1128e00180a119623272214c42900063c3400184d303923b4a24bc0031a5110a621480a90006125c7d18243a49a0f240418053116614748c2855922c654dc8d0858f07c217841ee86c724b613d400f8183090a056412182870371125e1e4808300a6322c5ad8cb716b231f428e91850ab2458c8d081cb0b1e0f8479883dd0f8e185c1ff906b02b613e429b848b9482060a214c003085234a2235c28f207e41ba214c003196a10a41e4808300062d842ac83ad09163e4c001846b08e1122e2ac91bb0bc24c7c3528b772622162c9cc8481022111c66c487811ded11ae02e800309a236847aa91bf01be1d3c86b8c14883b33fc67c81cb1e61105e7e085cf1f85000e9498002832b06548f744099e26176c7dc437d9df6030c6814333880e0e2a003c1cd000d0c9633e86168007000c31d4321a1ae20241e942f58ab217842dd42af80fe11ac2ab42aba21a11048c2426981060a2465f416f8bc205ba12fc4092309096e2ae84168467156c923420d8aaa528a0fdc7fd0a1106b60ee816a831f483c1c4418d8baa08320c5c3c90bc61564988825a82af350c2e78d4082ab02bc1b141218d9e493a07ec68d21a6122a00bcfaf243638ba001c003002e042428540cb88c621441e8409380fe03f200bc0170126032c050927b1995024e0aa8017012638ec2e585728127018c0aa8121000642fc9df801708ca35446a48d450126153c0ec83211ab1055600b80cb0b3604840af80170006055401e80df02ae) (ReplayFast.packedGroup 6 0x7242c78a9102d229fc13a8a8706a63b021efc0df26890cfe05e815d010246e4230803f0ab20cfc0d38a7b03920f7c24bc4fb17190f7e2c585c7072f513c1fa8d7e867f0cfc2e38c04867f513c1fa8d8e82bb02048dc83c116ee15642f184c122f24f4c9888bf50d7a14d4293919b0c2e01441f0815d072e50a203dc0d9017a0f7c038833f00f6001424b40718ab202041e283ad024a178c988807087bf0cfc1ef80a8892f3c1476493ed1a3d0f7e002807b1efa45e49e9800500f60f7c796443d9b664c047a043df8d1a13ec1ef8ec903a2280c6da43df8f26402495a8f82867f10f41ef80d908ba0cfc22882db000a01ec05081b71e0a069c06c8451017a02040028c211c323b2491f82cb05822a1221ec07b000a3cb219fc0d900f6001419f8f2d01423c1470c8ec905f23e0a19fc3df000a01ec06c80a105b20f242ac843d034e125c7be834b079202f42ac90c70b8e4c4419f8f82892f03641e480bd000a15647958f3717e20cfa21ec0bd17ca3c04781833f8aea0cfc9ad43df80f6036400280a105b206dc1d28f05034e29e213fc5e104fd0b1e0348503086a0e82038c071058d0db68dc83a304170f041ef407b80f6082a127d4a524ce0f0429d85b3056901ee06c824f00f60bd6088924c84d30e8c9a1415d87820572127c26901b202048dc807b036e499c1e080bd0b260bd42f0824f294a008423d94cb02220d9c16a853b0a6a16cc2d882b50c2e3f1c08b84bf0cc20db41e5d0a5232615ec01490f71b1d0db65078a131422285c50681bd05c652cc2e1436386ce1814509424f85ea178406c8081237201ec1e085590c06093c2c742f581b202048dc807b017a156417a80812372180c94d42f5804209fc163c58b20b651b213fc0d901020f042ac86dd05ea14d432a86b10b1218c4958407b84d202a406c807b078202f42ac92670aea456a10dc0570a7901ee134807b036e178406c8081237211fc10d84e106ce00a43028a86843701ec2e3803f2a26036404091b908fe01ec2f08269036e171c2418461289a1a34822821b04fe3ccc0ee8f1284ff138455e421b81963ac46e8420b84d202a203dc3c10ab24c4406c80812372120c23f80e704d2118405e858b28da13ec31b868d20b606dc8cd84ef20de16fc2dd81f10b8a1c4c10d827f041601ec5fc8d0903ba340210dc069271e086c98d843d084a0a6c13d82c680f748ec852919317d62f9c681807b1e2d09a606c8081237202f41e085590bc64c44a3683dd0b1618dc363807101421a34134827f064b12141f08603074650a213fc559262202f42ba919b09de16fc0f88d1500ae02543b190d31ec24ad47ac4269817a02041e085590bc64c448dc946d07ba162c31b86c700e20dfc24b85590bc6162c27d803f070a1fa47ef80bd01020f0498891b928da0f7431b86c700e20284230919b09de16fc0f8820b1faa34c2105c03f070a1fbc804868d06da4ad41fa8dd08333178c1e0821902c23f1c9278341256d036626980d9000a06647ba41dfa33646e20ccc0ab01b232d406c81991e9e5184022808b0eb6435c0ef8d2900ae0f042ac85e3262250541348e250416008c7cd426981161d547ef845127fe3e6a0efc2191f8e045c7f48dc08333036465a81990156505425a419981b21d4a097d42d2569036606c84d28257049c0bc40d98256066406c412b84d2029413481df025e0664a2c91a318d6314c64b8c8102564cdc16581d104fd09a6097819904d2499c22e847708ea02f429b8ca084d3077c0cc82690936314a134c199025e02f425184ed007e1564646826903ba27e464b8cc9253a176ca894269807e48ec27d816f1992176c1e5944f0a7a2014403800d0f1e1d340b58001017e317a0efc1df033204bc05294590bc6468c05e8cbf18d6325c6408289064a074416593db1219077e0cc8269025d0666264812f000a159c0cc81df08ba155a0efc03f08ea11dc05e8f4318423c1490781df06c649620ccc03f0331159e01f81991e0a077c39e925909f60d8e2ed8362833351640cc90a68aaf3c1468f80572175132609784c9015514de90791ec899302f425ac4a324610c96144802b07821564988924f0b7e1b8429a84ff0649128e1e085590bc64c4404195090a6a443c2c6412f825e134a0b0c5e30782058224dc057217d04861e68889024112660118f5882c3086422e8fc70992493a097c12f02c10bc62348e4c82c332f424c846302c20bc41e688030ffa02ac090c5e3043204847e3449982c20bc40558083078215642f182190b823f1c65f8117099204d48d08c6b194243dc62f448b882a12d2178c0a5167205842f182f10782156498880bd004632fa178cc5300ae2f1c62f402390d20e8c00c8023164d058606c812f808a4aba096c005016748c4656407b86de00fc02b807b079a49fc402880705e204b409787eb0e9a4df41c2930f07de06a40d18161016511ae0028f74883b1e1c3c2877b1fbe4c1a1efcffb0542109429b4391aa4e4f3a11bca6b14ba08dc533436382de3e3216cc2d91caa397c0e58e4485b30b6475581c91de10b660e881dd1d3d06660cc8c711cbe075c72241998332531a0aec15d090a0f944294277a19a20b44ef41e987ea2ca20ccc1d303d23aaa0c5c46321f503660028cac80e315641e28b850759018e1ee9044809311e422e40058ab2000c13b85e3282a)) (q (ReplayFast.packedGroup 6 0x1bd458c421d8cae322a10dc3c10b624fc41d0421782660872109d52b179a2d2c37b8b1484170f049338c4c833f01a4217850282eb0d0419e85c0806300c405540f599763e646e3908d1ea900c608a8030811b41a4805916e806301cc046803080e7178c1e08217014601cc7e3408d8052178c04685910a3605d48298048811b1f7c83081b10093094c10c80a28063023479894150052178c1e0815f014608640248fc7249e221450d803101ea0d92018c28506be04fc88580310205061e5b58b51168a1bec5894183949a1be452841819476288c1718a4282df108426b416981b22a6c18e8aeb05ce2bfa0aec15d236a514c6d6415d971a3292090cb2117a62c6c11586ff1645044e0d891d702e100c62ac85e32622007401880b5016e05ec0c19399036250fc10986e281e30ddc2c840d58bc6085c06a40d9868a2b8454d408d811a028a06ad24f066a094a046c08d02260354024c0290bc60f0410c924f110a3f1c1a0819f044e50540af8c650dc2437c09b84c304a64d040c3887128ca457c02480f11e79035604680290226178c1e08219249e22147e3834100d2020c0af813f050a035406c8121143603d49a6412182e61f7c2c840f58de2089c50d824b0e26061c078ca2d144e28a450690551431036679b80d92526325206cc4630241023601485e30782086492788851f8e0d040cf85592622505409a91190362094c1af818709c24adc0468115149d023610c8fc70bc60f049278341026a4adc79e8049822a4c8a014c049005211aa024c0d9009202048dc84770ab23f64046810d0d824a74070c0b905ba02ee05c8281065e40d418c40b9862e0c541599034811b00a479880d90092023428481b70ab23f6404091b905b602e472b8e471bca142c1658a748173036402480291e62023428481b713f214ac28580ba811b50540b44071a2c617d2024c4d3009202a406c807100d2023430780f1041502360148049185201c407a8b770a1206dc070926700d2036404091b90782156409294a508f6532c16e8535240a185c35e858f28da18fc1278317050a023405c803681eb01c406c8029009206040288081237211fc5bb8509036e0386270859b01a2072453d40d188e23c22038c07109a502ee0e88ea080e301c402480a880e302ec024807100d2036430780290a1206dc068827f02220d8a068c06901b20144040836c80e300a40248c2901763cc428481b7022201c413f83628177012405480d9010246e4240848300523cc4024806924ce02ec30783a3178102ee23f850900e300fc7cd80711dee3ad427c8da10696054413380df029a533c0b54071807e3e4c7698dc1291605440e882670661012626980d9282a0284014807102ba114407880490ea638249058da080e30364a0a808107824f4c1ee9179237201c419280d9282a01c401480a122f20f042ac85e3262202048dc92130092015c01f80d109a21242024cd290053134c07080d90052001405d8559253a13ec9e385c71de6014401c945916ee0124a0f8ef51a1e086c7a440498ab24a7427d93c70b8e3bcc0288081051201240b740bb800a036401480e1097e0204144832d01763cb47c18e191a3e3c140ee80f51d9102ee00280e101b200a419684bf021211e401f81b71e5a347c7828057034e3b246da865d04ce23a405d432d81b21174014804905b6001407084bf036e02f46108f2d1d923864782832d0596069c32d44bf81020a2491084b481c3134c06c8029097e0382217c42f074112fe2ac929d09f64f1c2e38ef300a23f64040828902df05bc24ccda71ec2310c706416f807e507a070c0d9005203840b780d9010246e42ac80291fb20b6c05e8169036e0a2424c81a7097e07740e48eae897f0d9c3028a81218e176c77544999de237ec78b8ea507970f34402877b0cd905be06c8029010215647ec80bd02d20a2430a816f09f616920b4c08123720f0414485590bc64f4c98889f9221e14d45fa40db8d7a163a03dc68905ad01561a590c68053134c02a807b16ee00140148f8d1e0a3b242ed81a706a607248634029807e015406c80bd0052156404083c5075a118422880050bc6028406d843d1b62385c9058d1c80ab02f4014805501e3036406d93f90151036e2ac8081078a0eb423d85e322f24c44890405580f62ddc06d816901b603642ac808100520f141d6812500f602f42f1917927a64c4427d86bd0a2214d42dd84c52636015405e849907be4caa06dc0d9005214dc05480d900f600a429b803f0ab202041e283ad08f61184092845116ee02f493394a5299614d430b86bd0b1a51342d984fb229a18fc3188fc7022e131c25f83cb08b2036c7fc800106221d2c164877b0fd603c41c28e0c8a6f00fc2ac8081078a0eb423084510bc6028421ecc051a2a4a147064029800a00a421e8f7c89db037c264c05723b510f601480d900f6001421e8051030212d67c18e19188636d221ec02901b201ec5bb8005074a10f40db8f05034e1384544443d814245e427d843d171a126c687402981b201ec05e815d005202a4105c3a30415128e06f8dc887bf037c6e5420b80d201440c08081041646e219fcf171b1e50146fd402981b201ec5bb80bd02ba00a40b4d16d08120f3c1ef8dca8053036403d8b7709c22ddc05e815d010246e42ac81b7067e00a477d81690c06041c50a416994f6) (ReplayFast.packedGroup 6 0x1bb437382810bfe416206dc0db221906e626e94dc833b499c61e419988ea0d820bac2e50995058616f8544825b1c0c11540c78ca6031a089c3bf048d03561e182c6819f179436f40cd8c5a0a8a031c51504650126042819c805b192c8f5402380462e6a015d41521e100a614f9436800b156400285e1019e162a002c00500560354014804900c646ec1858367238645e427d802c80c700ac002812d01aa044c014804902c20f2404185590bc608647b6900d0b82092c95b801f0ab2145428d85870ca901260148049009e033c0318081051203541e2825b2376496c00f845122f205d406681108327180430586c680930124002802b02c105d61438297037105867ba8f8d1e0a3b2465685db07a600ec9c4404980c60f142ac85e3262200a4002802b025a044c10c95090092064c2a181b10569018e06780290ab205d48dd804f22f2018c8ae82430151018e0148175019e45e48dd80630c3e02a2031c559019e162c2e39179000a00ac06a806320e21a342708199074a41ac95b816083333dec7c380cb1f0105865968b0b0df62cc2031c029019e035400f8175010246ec18681610792187c031416182c202a20bac0ab02c3033c8bc415d89421382096c0bd1819044e015812c81f3219410940f58c9e1a0c30b83e507c2116a06dc447230903562ac80cf0b1d03465988b2f0de62cb2067c005005613ec014851d005b3dd45c68f4280575054015802d00522da41e08559019e0344816910e81a300b401585590b1e00a40678b690a36445c06d402b805a0f042ac85e322f24c4401540cf85260f042ac829724ce4c4498b85e3043d00ae014851b16d20f042ac93d3282a1aac887911727323bbc015919e819b44442cf91ba814b049c97b40998132344c08d8e0a8133049c08f8ce280e704d41bd4031968a0cd45a3402d805200c45b48559005a01cc04c858f282a1af435680cd014a109c23d8853225206e418e40cd8ab200a42c786ad0d7a50545b482870c2e11ec06d409980e600b401480cd282a0262052c20b0c2d026604c80a4819b00a45b080a90133499c2144073805a00a4a0a8073078215642f19311010246e409289ef22f101ce0168161014500ce1e082a12a5a07a2016c03301a200b401480310ab201cc8dd830b0b1e4ae427d851d0b8e15cc61f849880e702ac019c02d00622ddc1e085590bc613049d882450b8100b60188b7709c201cc068802900622ddc2ac802d0b1e1af435682ed01aa036a016c073005200c45bb80d1005a3c7c1e085590b26147407c80cf0d5a161c2428bf507aa0f941f0853b015646ec054830d060a05d4a1c85c1013208dc1b680f516762bcc59f8b1316922c1431680cd063e00ca07ac4091ed64c046ed40cf80e6034407c83b9005200c40548069019e18341f4817302260c42067c03100522ddc03980d10a3603e405480f500d20ee428e848508261a24188817302ba035c0678458822708c416e40f980e6036e2ac912908ba40aa068c02900622da42ac80852372082c2408483282a466c9cc80da805b01cc014803116ee1564068858f0d7a1ab4176802d2372035624283e510a60a1480e801f061a189a016c01b005a1f040bf906b256d0346039802900620f042ac84fb0a3a035434686ad08aa161c5b29311206e4e648dc83e907ca1184054806902ea4d0c0b894390b8202640c3924908a6044c06885db046a03e2068c33f01a103e655c80f881ab00a40188b77257203548dc851b00e602a4171821301eb219482c831105021a2416e40d5803600b45e489a480e700c45bb84e100522da41e085590bc64c44a0a91790a36077c9e9868d00622ddc8e18073010246e423080d506da03d47198dcf18863eca07ad34f091d03560149415078215642f1931122f200c4260939900e602048dc846127a62da428d81df16ee06648e180f50782178c0c392b70522035483b828481eb1a3427d903b284e4dac0f880f501f20c947108d25241636f2192c32500823012192cda11c123f6c6884113962629ac0a289fc81eb1264020843d1c5e372c6218fae80e700a48bc84fb00622ddc8e180f5064a00a4a0a83c10ab2178c9889179006213049cc899f23720fa41e085590bc64c44a0a802900e6044c02443258bc645e40188b77284e0122176c8650cca007a118c33926f1086e5a48b470dee2c4a0f4d1d708ce0a6a07ccdbf1f2207a47a64031805203e428d803123762da41188b610152499c10d42e38b6a53e48854231805203e428d803123762da41e085590bc65054988821b83be044207cc031010246e4014804f23760f042ac858f22f2162c319868d07ba178403186c7208a41ac1988619259a204c10d85590b16178483185c7005245e40af80050aca164c054811101f20ecc7e384e10b660b8c192836506c608c41768b1086db371c5d48f5486cb0c941b284e50a1a5304297436596060b9c57843639e3e072c7728ec11b0648cc76f42e39e623cf479b82e3019620346cc878b0c0a4d220aec1730a6246e207ac15d01e90cf600e94a6866b1bcc5a441df810a077a198d0ab10a610ec150406380c6007a196cafd15d20ba458e4325954e2a7c1708aae863b006c016817e85c73cc49a58ef085b70fb422c428587ca0f8422c427f81ae00da0bac3c102ea4de2127d52f049e2d2c3828b16849f1c0c37f8b148457))) (q (q (ReplayFast.packedGroup 6 0x21dc7144179814e3d3a095c0a70de2001427081b51e620d3c0d5836306ce25741428697262a2c5c413883120ce1fd43c58b1916d61b4431786c707ba04ac69583c31ef24b9c2598178850b3e5c2e88f08835706ac05381b51e620d3c37884e1000a0bb472c82851f2e1b4458c80a11a4a049c1c88a6c850b1bc40028e5906de3cc41a78463262a209c19886d1050a26c458c87c50b2e091456d4331800a0c0e10980a11a550bb618181aa848f517c76941ab814e06d4798834f0de213840028f5306621b4414281ab042602846884213824e14a49ff41b58de21384053800504260cc40da86d11cb22d244d885d11e12091c6c441b5800a3e5c787846306a606d41768cb8836b118c0028c311b8a522c13b882709f63f742c8858b24361af47148107036a35c452143318de23bdc7a985d106a61b4414242138de2138405380050426093c36883351ea5093e378828516920d1483393d9049e551c12942138de2029c00282130662396419a80a10da20d941bb836d1d9d0dde0938cf886db118c25d883521a6522c6bc43658de2138436889b106ca34946de8127040a037c5368adb1cf227fa1b2c55506de118c8fd83ab104e20dca4584bb024e334219ac0051f2e48cc6e2433184260c0e0538303196a3b4c7c98325a3f6446a181c0051f2e32e423182eda3f23712109c6f109c2029c0028f530da206ac72c8da1297629440838e08835700147a586f109c23ad464e807908c63d4c36886f10aaa00ec83493710eaa1c0c3e289b508de257a0b2ce591589029e3788005017a029c11385db02ca0d4c00182130da20c942708b5d05da0d9c0d58b1f0dde4f649988fc714d2522408f8dea85db4f1c1bd921f050e0a4c1b48b1e8427029c001835302ca176c11380bd0de200141818213063a0dec1b383d1101620343da878b05da3cbca5b82d51c390bb6001831d01020f0c176847902123a3c1d6920123650bb61e180690bb60bb4a5b8df3039618ea176c2ed1b390c769338c2281d703ac1b14213814e0d4c0b285db044e1bc400284e1133a26841b18b13212a2afc18e83d1100a434c19884f5174e40641094331a6ae29ac08f8e312916355a18ecf5d08c62d7c9a5430396ba029a16ac10914890b4690f86e70d060eb20b2d0cb014f02f4378800525260b44198831d02ca029c18186d105aa4efc086837b25ea2ef41f6953a8607001478e42d586ce181472c8b1e814f001464780a700060f441518c8882cb0b54050816485db310c7024165a5260b44198831d05aa0bb41b294e906061bc400286d11cb22b2c368834f163e0f44402880b049609143f587ff15322b749be87090e162e340c4862502ca440a181c30319250b5618e833105a21bc400280a31cb20b54368833506da0d3c1bb8b1f023e049c83f8a0114a6042406f8cca86db1b445a4849b199e037c59b844f14010cd677994670072544a16ac3d1100a200c40687eb1fbe1e2c16a8335069e04ac9a48cd8866b4ffc68642d59de6043401c82d4865b0d3c19643258de20cd218ec33105a24a4c05e86f1000a0c74368836d190e2f8c054832506f60d9c3028b1f0dde4cc45349489023e37d21bdd3c7021a4a5497a436d800a4a4c18e833106da53a4050830319350db6002929305a20c743688331017a1bc41b68e5916920dec1d2834f06ee045c9a38098874b34146ca812701be29bc500952722390dee9e38ef328ce043497a83b10aba156c00c80c70882000c777839b17ed0db636886f1189e049c1b68c91069e0a141bb846f266229a21bbca6f07222c7a1b6d3c718f2151c102876923950cc61689293000a173c18e81e90b9e0cc40508365800a0f34176880d19321e2c1a7934918c50cc600285cf06620d94176836f079a2e3440184fb1fbe162c2c893ff0a8e1284a4290b101e233aa1b2c0eb0b9e126c66c935f1a190d1e1a790ee866300142e78cc6863b328c77f8dab01be02842648d1885a34a4c378800509c20cc418e8325068e0d8c16f889b0da22d2414286ed0dde11bc373906705a10d8e1b3860516250d1e378834706c10c9637883251dfe1b4472c8b48864b1bc419283478da20cd65a482850dda1bbc23786e720ce0d3c168c34706822c14333824f05a229aa192c0a119450c76378831d066a0c92168c11f028a0b4400189fd0fa610fc225881f167e21b459d431d8de20c7419ac6d105690cc694980050b9e0cc419a889b0b9e0d860508cc6866b0cc42e78ca301423bfa198c5cf063a173c192c3cd171a200c27d8fdf0b224ffc3468d3317b6336218ecd19024e406c3b390d71fd236aa181c3d105470f0c03486d110060a8c9cb87fd03e214b47e384bd07410bb624b946685c7011c0b342d5a8ce4f5c97a42c798ea04aa15acb4908de419c144c1df049d06ae11381f905124f6458f8bab035507362e886d10de200140e682968357089c0fc81ab15b90a8e1e180690b9e1b444058803272e21743fe852d224a0e841d4848a853f14b406a42979cb22b2a144cadd08de2b52142cb4908de2c4a123c46322e9090e0028fa484171a5c9b841e983d2082c7864237958e2b2c11ac6f3159108ce8c295370cf6457a118cb0505ce2bca115ca25147a0b9c519421f958e1bec558421395b208a4549420b8ba23e92080c0ff02020c0c19e41e98bb6173c78e407b80f60b5404283ac83bf) (ReplayFast.packedGroup 6 0x393a087d431207614642c840eb96921bc4589821b030e1bdc06d907110ca2a4c063caf302c6032c74540bb8de2087c14b40a5817a00142e780a51892043c1bd8dd91c7621dc66340a58b9e010c00280a52a2e02e671d8c431bb1029637884e10086001472c85cf198e1bc46248241014a1a3437a86ff025a16445a680a78a3250c2052cfb709a6118c022937080871bc400280a50086029c05c8f4d1f3e3c2c2e88353018e05941b382d5000a3e7c7118f371da207e416580ba818f13847c88363162636fc52581070616515c2c884fb04ed02e605380430de202e40b283670c0a031c2e782d5014e010c05c80c70b9e05940528f3701d64cf4405880d0f6a1e2ca7185dd01be35f2075c0a701721bc402180c70b9e03ac0b2860506ce029479b80051bf23a8c1658a4515fa128490c8121089a2c32063c0430de2029c05c81650c0a0d9c0528f37000a3c642ed8ee303962ac205cc0a700860294378800509c2031c2e78363039a031c2e786f11cb22d244ce80b906a62c4ca1a88051342406456c81f90b463b6c26d8dee817337e477c8f1101723632063c1891ec902ee57e93c915a902e623491748087029437894150246010c05c8c251b7e0dec79b834f017611e408491bb21621b3432e8e7f0142549c13393cd145d02ee06f8e23018e051c08d80ba818f1e147ef92090177028469340b98086048ca0a80a50de2001405c8479021242c436680a12522045ca93833902860a641bd8f37279a0d3c05d85cf148902ee93f8d3a817302e479b834f017650d4406878b029a037c6a892850142334a05dc0a1025502e636093c728ce4efc08680b901765412023c1d71889010e0528f9b014a00140918047018e3cdc021834f1f7e0b8ca1a880d0f16078c0a640c7a82a1b049e39467282e043ca12855d0ab6031c328947b0732000c60c410fa82a04a2023c0a5000a06ac79b834f0086011c08785cf1e6e0d3c52286f1008241fc0b389e503c7037c62e4047998638dc02392e500061d6c7c290d70296045c08d8d3b1f8e0de477141ab800a0294091804328ce13ec7df85cf187d060e36080310c9a060a021cc9f1eca3694021816683071b049e3946d0bd9048e05286f1000a13840538e5902463d347c881ab1b7e0fd406f8183020e3cdc1a786971051060e52581831492112c4f141aba8ae388c6df89df0eee463a091c6f1024606ac0c485cf03c63cdc1a78b1320fe27f410e8b470d2e128a10ecabf20c208c4197867f20b64a8a0f1c5cf039b041c52541ab9eca36942e780df07a2292c40681070f162f3c79b412b9c6e4a1469d4123825606242e7899d024638b494280a11a5d048e1b7812308d24c046a841899f6205e69808dd482573d947ab8e0b0b9e01f423489a102474aac4029434814f02947cd80a5197e02940028fbf0b9e0b8c64f93671b49029637880a702560294091816506ce05e40bec10908f242c405486cd0266026c1da41798de2181479886f1000a39640bc86d1163e17446fb94bb1b1105e67878e291b8a09bc90d41658d8244cc1bd864d0311048e0bc80a50256029c37881230da205940be8f3106ce181437880051cb22adc58f85d10439062637882870526193c1b4812082fb1afca0b86f108864ca436080051cb204a40be812082cb029c09580a502f2048c36886f1000a39640b283670c0a07a458f41658da24f1c2a383310da20dbc03c82851bee07346f641238de200147878c2f186232e41a981231c5205940028e5902523cc41b381e3156d05960028f0f024638a46188c2f06a61bc40948f3106ce078c5578a1f1562128437a8ab482531b04a0b810b278e1644139863d2365048e63a8e5a814b04ac05386f1000a05e40d58f31069e048c18186d10142001472c80a5021242c43669527279e291a052cf31000a029409e836d06c9048e09580a702f20b1c1bb800503563cc41768cb50de2001472c86d103563cc41a7836f288a011c091812902ca04cc9aa80f7956e28ac96384a101ee2a8c56882e9155505969aa8a5e825339640b28b1914a229b407b8895160e0b9c57a41239e621bc40028e5929d21b441a78129024606241c38a53052e2c7c250858d16aa1574175926116110e1e03c86d126aa28ac04584a10eaa163456885470dfe1f1456784b1086e2aea0c4c117000a39640488f31044e059458c81d720fe27fc1258245152a2b6c7e38189055a303c80943778356001479882ed0da20d3c3788e5906ee0e1c634846d023e12ec1b68835269a1dec5238ab728aa12841758b24870f1bc436881ab1e620d3c1b7800500f2389472c811f050a0db42a3934d0b1a12845234377800a3964798816516324d34536811f2a6231a2163c0a7025605e40d58cb5058e3cc21b6ce5914be282c250858d14e22e4c1758a6486cb029409e833508de299a163c2c71a510cd6052813d14d90bb61a78cb925ca1d6c86b814d036b037c6e241aba82a1b049e394670aba06ac1bd93bf1de6043414c82930172028400e81430d9a0b720d5c1ab0da20bb40da433198d252ec62c42eda82a519c9e3855d0ab653a4176854706de32d4712807905090bb6a0b947b018e3bbc9a18c10850b11b408f8b34836b06aca3384fb196a34a4093804721ca02241c3875507da3f7ca0b8097040a37b20d5d3c70ab61574a0a8005186232e46e28eef282e)) (q (ReplayFast.packedGroup 6 0xcac84b40eb80063c1205dcf0d006b02ec9928f67264a03ac05d80c7006a06ac0e693bf036a3b045719380836b17640da83d1100a1ae408680d309be11844d084ad24720fb46f487791ae9073605d9325039a18520f1c4df06a907360d585d9006a4c9407580bb021207341b3856f148907360548003037a17641e8880d0f16073479089e11b3d073623c808107860eb426f820f26c613cc0cf41bda4ce2fda01ac1ab264a02ec2ec83d1100a1d5c01a41b588f2034a0d5c0bb264a3d3a0c9c041274506260018d1e81d702ec07593251ecd04a6132822081d702ec9928f59264a03ac05d80c70bb20f4440284631d76073c48e923881d702ec7a78f930186031c6948463024e3b4c89f81f70ec6025a05dc0eb017604a40b6c0031f1103ae0558051240e02ac02880810176031c09483a310b650a431e83ed1f6a3f0c052870d1a7d02ee0558129017603ac8a784fb2702000c76440eb818e04a405580bb000603ac16084fb02cb4e0476440eb8bb20f4440290d3000626844ce8abf039e3b14075928082c74d6c1f690fa82c3347c9158ec8817702a405580cd017602a20aec57f0f46122205dc129017602aa075c0eb157d02ee2ec812d074650a49a180bb01be376a0abc0031959050e9a18a211f8d04b604183a300a60e341c5851f014904ae06f84cc825304a47d140a5a4ce098405241298156020406381290746216ca14840f1f4e30a46168dc1014a037c2648d28814b0f0c03493430a062824216843309de029410041298156031c7ba812d1f4e453c20584df09f604a49df85171e620d2c0954129a6c61424094412d80ba0dc47c98463025a3b4c03f854f100252843c18f3109ea38946e0811f22a504b62698c330e9648e4769412b9f4e30b46e0820f01be133471241299b82134c71281e102d903ae2b692b481b700ec9b840c79e2e3ef47cd80c71ec2030c69b922b1dc103361d180cb90b650a428184ef228d031e0558f9b0bb2000c7c183a32852374406f80bb268602a205dc42d086627f2053d1ed2022140a052c3dd085a1cbc34080f507590276002809d03d202943688182813b1bc4002809d20ce029c050801b008602ec36883352a2e3cc41098d28817700146958057036a476a053c09d0036029c3608f310d76001437890670086505465a8c2d069e036c05d92a90b0902ee28e825f2361029e05286d1000a1bc404e90670d1a006c7c989b5048d029600d8242813b010c00285910a321bc472c809d025650c4018409d8b2214643788e59013a048ca1881bc813b1bc472c859102462d3c28c86ff28622d3201cce7b1e5e099c6dc401b814a010c378801b013a0574926401b800a1bc405290670072006c02181830da202741b180510d82023c55f830b01d502960028039014e1b440c1801b00861bc405280ab06ce02ec72c8120814f00e400d80430de2001400180a5014e0d9c27082ab081602ac02880bb26b6481c09085191e5e1bbc13d832c8177110c2269428814f1bc41b3812a814b00e402186f1000a02740288ef31cb21644270821b014e00c204ec01b015500e600d800503d1006e05286f1000a006c01c86d10306138404e90670942294a04ec6f1000a3964378800502ca04845aa824515ba16340a1855d24c22c241758a3e8073006c05280430de2001401c9067018e138424a84a1055640dc926809d017609d46b88129045604b464c40bb800a04a405d409da0e20aa40b080a3094e027412940c7818e032c0c3824b157e2a4c205918504ea3d7c57940cb890e0dfc378886520760aa4579829d058a2c4c20589fd167618b405f83fd10321d141a7826c818f1a3405e86f10196061c1258abf04662a4c13a80c68197064c839868d0c9a219431782a90c2e2bcc589867f160a0b840658f3480730014021801b014a1bc406684e10de2033401c82ab0286058c09441438de2050a087cac90de62b1a01cc40b02c210dc226851928520e2c82c801900720a0c001918126ca0e7c65740cd8de2060c09586cf00620afc087401b814a010c37880050b9e4e1c1a7801b0312419c0ab80db0b0a058c0668cc682c72edc05c41578b9e1bc49c3834f01b608cc2c284d303a23ba206dc6f101b6219483882a909a649245728163155d006e2e78005189202f437884e10816000c7c591ed0746481c56085130a32006c20183c30426055a0c4c6f1031211bc14441898b9e1bc409181891f6e06ac0de8b4f0dfe2d320dec6f50df22d2a0d5d54128621464a31418982461bc42318697091e26a45a789ad104e1be43e28b4b0a8e50c428c858883071bc415a416583be113459b4161888611341c4412b8de204aa0a1cac7046a0a5a096c3d1100a1d5c045912d008a35b2095c289043504a60b08e651931048e0968a35162d03360eb8ee8814b159405e804306fe1bc400282df1cb2029409186d1049e138424386c1278e519c205946d16aa146497a8129167a1894090830705fa2bec584866f0d46221c3dd87e3019a0fec50083d708722d0a091c0a500861bc40028e59017a000c09186c1278e519c0c1946d284a146420592f5282e0434094812106ae0d6c12280a3063a46cc8f78f1526ad04a63268437089a46cc1f5801d0715048e05280430de2001472c84e1157e1bc4075835b048a092c56c8a93021e00c418482ff15e649b45828163037a) (ReplayFast.packedGroup 6 0x20c93380690786044400283a327f2140c9a1938f084a107c055885b2852032c86e851f141210b421983dd032243b41f180f50d1205cc926802f26ae3f1c2d980d1012d047686e87c6822304441e1806901060e8c0558051004d04469fc84870222143c2f580970de213841d18b2a822302ac02883c324ce50541d18247018a216a081c55d22e6063a07ec00f015103c686e851f0321023e9e58e890a3246ca02fc015038d008ea9680c4801f017c00780230142017c0078023046a505404784b727f2164c24380f100f64a4c08e407b87464d0c212850327f20f0c04181030746140c5548fc7042201ea078d41525260e8c9a1841f0786499c0418cc5018a03c41c485c707da45cc1e891a10b1e201423080fc81e30314990408f896e164c2438115011e045c0788110823b31b46308c431981044666294d31bad03c61d19343084a140c9fc83c30106121c0788103827e0a3c29f95110c224682078c3a307864d0c20f9267090e04cc02480c5071a0e2400e91730206120c8b080f0818b1464120408f87464d0c212850315523f1c1088215048a066c03d8f39022a14fc30590e1198a375c16b8169153a037c15b89da80f74604a88858a80930b5c343807a804708d405180230092545c1d1885b28520fb42c9806d0ad634da024c0a3009201442438111011d01be08e806e8093505411a80a3004601242e583a310b613ec1e8937f100a434c851857719ea05040ea84d2809301241d1910d1a7d01261d1942907da216c2c9806d1a6e45bc41584d31a1633543b9826701be0312011d415046a028c01185cb0b260124a8b83a310b650a41f6818b00da27dc71a406d874601b44344049a82a08d405180230b960e8c42d84fb07a2201440190d321463f7c2bb917b1d5d008e024951700ae0e8ca1483ed004638e49748dd68047015c011920d1c6a4ba46e8404980ae121c1d1942907da092c79c824f241a46ec08880491f79092e1d1942907da015c011910d241a3cdc1258ee0849f3b9c125c05705de134a123c3a30665008e1d18022846b08d40018d1f00060f3440188071fbe1d348bd946b1aed090e9058e18848346cc2ba400f801e090494983608483017c00782412526090c05093f9197d090e10c8fc7022e02841d1814310761e2c7f48c5e8483003c11ad29300060284656423381be542a007c00f00bd008e1df952d0045089679e801b1e6d003e00780a2831b38ec7df918b1f89003ea0a800f031a08cc882822519b108ce9058233188649ec0028d391a422dec115418d801e27dc0c6406da28201b48c0418d831a3502119c0031a4600f406f83a328520fb4946877723a5063666a818d24f6347a115c3a32852216c0409141024a2ee20c6d415188602045bc8d3707464504092885b177250a2007c00f031a37640028dd6844b001466b418d88ca35040028d3e801f003c6bf800f01be00f49ac8cfa828301241d18f372852118c1f6848d104e3f7c9ff8d0a801f003c6a980df007a4d64673400f801e1a6c0ec814108320f32007d5170a9e06346cd80032a2e089479b800f09da341a007d5171e6e0e8ca1483ed001d08960018f2d0aca0e8c275914110b650a42799146831b545c2a7818d1e6e003c1f692432851003e231848d104e003c685418da82a49f4024c3a3077e108442d94292a5a147c203804881c7344c7368eb900ae090202fd5070142017a037c54908d24e34848880510060dd41b990d3211e123c81786990455017ea83818d044a017c68a80571c1a4824234811b10fe47743b1841d02960d240a485cf0026434c07184db251a123c1a685530c4a0b943f2405f80be01bc67b89f71bd108ae34887d680df4e3440287a10b263eeca5a405f8b9615249c6880b10ba38fc406878b100e1d344018fdf100a01d468a823513ee4e4402f820700de352a112c0a1045634541128ebb00ae0bbc7924231a162534475c422b8456173c75d80031a2a015c8bd876721ae3d0c6d38f6b01be3fa48ed811723163d82115c3d110063f7c1188cf700ae4e4404a8207048d08962c982330486057c11585c70b9e089475d932722f508960838d171a361adc744835d063240d49e8822526d508ae2c983d110063f7c118822b19ed08c61e888031fbe08c2119c0a10465091e5ea8d7507a220144018807101a01d47ef874d0f16017c037c057007a037ca09806f0676053211ac057046909060ea8258846708cc68a42358b964aea119c5cb0b263eec02b92ba801f118c007418d846a3da4a8380a11a2a063402b82b8831b27dc706823300063d0c5fe8c0108420d440c68f6a846708d4a8380a10006091c7b482411e86134c27a8ebb0a9e3c940ec831b04663daa123c247046b08d47b44247814209041218f611a2a015c91a85690c9617545fe80611e49090e27a84d2848338344fb8d14846b00147b3423388420d42118d17b1a2908ae7dd8fd4843f163c35b81cc843b213c3aa93c48403118c0b141f780063cfa0f4c0031ef907362f880050bdd06d60018f8a8357174c7c540278736009c13f412d8ba63da2063c0031e8502ee0018051240e3c1204bc0a90156025c01a8f1f0176000c78283a3025a032a04bc0c7006a3c3424d837c80c3118c53e8061104e15240074061824e118c53e882710623f7c3fe800f0f16474402f8097097615340a58061259e)))) (q (q (q (ReplayFast.packedGroup 6 0x333c66583cb199902661bf932d1719012e03580b30146003c02b8099217e012c064804f25c24a146a840c9800a359c6ea80f71af9026603580b30146003c02b90bf0132013c97080c901d3482c71a40c980ae42fc6e840998082141c02b90bf1ba6098c6b3407b868e50d2035c099282a028c05984730102032426c800301d2430c03d80f100d6062203dc07b1a4503a61e283bf1a4503262c9807b03110266a0a800f014602cc0018099000a032426c807b1b72482c0888e1c819300141bf84d900f6044406485e70d6a03a496884048223080c239810921624714aa240e989fe179c35a93bd29e1032600180c901be482c70f81968193000c9428d4c8133003c05180b30192000ca0a84730102136404c83c5024a0ef4861855f01e23bbca4c806b01d204f46db40e98006015c0748d771a9a038c6cb406b89b211cc83c921d00d6064204cc00300f63e3c6dc8263241639ec04c8e1c8193000ca0a80410b26032403d8db702223b2a09ed20b1c3502ce9188167246202ca087c005198d02ce6298003014602cc09e82ce819315242e5938d1016217471f88031fbe364402b8193032e1d0c95d901b01920ab410482071fd5028e05180a1021d046e00193011b71043e007811b0a42046c0878005001e0fcc007811b0562057c0209301079a2e745cf81fd1afd046e0078d3100820f7c9ac410f8236003c087852082db0dbc1e6861b1009043e08d800f021e05b402b9301217e37520b6c057001e4c041e690bf10063f7c8bd8d7c821f003c08d825d001e028c08d8041000605b40279301079a201440188070fd63f7c3a6838522f64c3c27d81a110be4be40bf810f1aed05b6007811b09a603dc8958d7e827b045c93f411b801e046c6984127835e4be208dcfb700823b741ef8760821f056c91340f780ae0a2a051d2930c6a003a01fc3c300d202042fc8421032209ac1d086810a72158a007c00f007e3bea007c0a3007e003a069c023004d02ee2b280cc814700fc055400f8176003c01f8f12813304248dd407b837a03da036c0a3266900fe007941500f601b401f809903ee000c06980a11a1d034e6cf805717ee037c0698e0701e2476c7a040f181020ef409284d90abe3bbc9b140d39886034c7a04099800a05b40788003013103c6028800503d23bcc205927d229e03c423c810926c612ac8dd81ea81e3015c00180e91aee038c6a640e98006090a04cc0a11a3d00fe036800500f6003c04c8f67001e01ec0368099014250547ac8d1500ae00fc02793bf25c203c201fc057007e369c60184d301d23f640de855f1ec2083c2b485d51ed503a675d81d51c1a03c405780e9021a22ea078cebb1e4a038c7064099a82a01440509207013103b602883c10746091c42d952d01e1038e08d91d5174a1d8a04ccd31187608ac0878dca80db01ec050807b001e01b404c80e30006343a071c1f700063d1c6cf80df007a000c9058761245e42f47038117021208c2069cd9f01be046c904876f015e1d8c3b383ed00ea1dec86b9499044203b40a382e11e4102660f480031a3e2edc00182431b6901b603d800f282a01b404c80d31ed2038c68a8109037a11e409e80df03361d9c86b8f61024e05220cdd01b27fe45ec08b8230827b015c6d48da5170236b42e7856881c703dc24c40d380da3d6204cc06d1eb2345404c8c090336406c3b18fdf100646b47b784df01c611e4084820f01a646ec3008f271ce636ac13d8a3081c7384407b813d1eca11b446e82a48133015c2e58099021246ec07181bd821211e474783bf0842136427592e3218648a46b4409981ee02640df901a81c715a407140f781020efc21084730ae20b3c0c883ad21320d04aa1813b052a5442036c051240e34c41d18051240e03dc42d806d021f13b47d740f780a2481c6e5403f807e00f46af407ba52601ea075c0f7021e1bd437c8acc80f7003c03d8ca1037a32f40ab80051722481c1d191ed00a64e3c9a18cc5000a148c31f91ff081603ac62f84d3273e502406f843903da325c13389ec837b055c65e800507822e4490383a323da102c00c8053073a14d48ff8cc518a6015c65f80eb0ad211e42ea914282cf314c24d8cbe80f7003ca0a807b046a32840018f591e863da400181bd049609041e18003037a00ec041824f08f20eb42ad855d1dde4ab40b38f6a849f00ec7b085951c1909061e18240849712dc7b34241810611cc12d83ad0ab613642108eef0be60a3211ac07b001e328468a80031eb23d0c8078117024e0b3c7b0419b822e049c1678f64832313649d540a39fce539a03dc00f014601ec0f48157000606447c58003007650540b38c21281e3e320c8c0031f16000c25b8f8880f7028c041800f282a0f0c933807b032208d40cd803b240e0e8c8f6840b014e014c28190c11f8e4604141911d08be137c20b9364846b505493383c3010633140cdd207074647b42058ac10a3242d20c8c07b031e543c25b910124b9063e25b8cc6814f0e8c053407ba82a062c9338cbd1f6a0f0c04183a32686107c08191a108c201ec0118389085a10cc7db80791dba0f7c2aa9069115246a20c5c4b71f6d050636d87348223037c3b0401b8b8e32fc00d8cc881d731ac1ed8cbe81a3216c224935a801f003c06880ea81fb0f0c09a847f1f8e135c0f8939481a303440078efa81a3003c243941501fa) (ReplayFast.packedGroup 6 0x156c016400982120034035804f25c2002403d406b8012001479d801b00d6002400283cf10161ed485281f51dd101ae0068009021201ac02792e100f7499c05e8005017209047df406b803604242e385db00d601ec79e406b8036042400485db000a01ac74d81a703ba48ec27d80b280d704242e3807a805b18f4293400da526043c004c12f0036174c61f84fb02120104a2783ed00121684865400980d20f0c041801b267a202c42e88050f42174c61f8041289e18a4401810906de0444006804f25c20024016807f039607e42aa820d28fa01ac3e4852d09ca0f6433983a101ae00dc0a781c704ae1fe43e992c92996521479b402d8012003402792e102be15942e98c3f267a201c3a6880b10ba201403a8041289e18a4401836f005a0fc406f91bf28260532016c0bd24ce121c002836f1706351401682411af90026006815f0aca174c61f933d101a1e2c403874d101621743da880500ea0104a27862906de02fc1f880df237e504c00480c9000208b404c40c9a952051a05fc36f0aca4cf4405885d0ba630fc020944f100a03dc6bf400d8aca089c2e98c3f267a202c42e8041289e18a4402836f001a05f405f807f039607e40e48bbf02ce357205fd267100e1d34402877b017a001405f8d5b1bc2486c1208e4a817f069c0ee800101be35ca006c5650ba630fc99e88070e9a202c42e87b5100a1e3c020944f06de03dc00680c91c8100360d38c33000200340b580bf277235ca088c0690786006c99e880b10ba20142e98041289e0fb461f84fb02124a4c113800506de044409e807f03961554a3e87c90a5a11841d092ad084217bc112413da4ce02f4002824118fe0a8c64286b5289a4ab2088c01b0ba630fc99e880b10ba2014020944f252615941b780f719010426097800502ae3edc0ab81110212006c02080050292028c0c481c9027a13d4a898041000a513c1fa816d1aad05260ab81490221055e08880690786020c084801b008215941b785d3267a30fca2788051016201c31487a110ba1d340bc818d0322057c02784f502ae01fc0fc855528fa1f24296846107b20e841d680d70776053c0e3825701310646314836f03220fc49b78bc51c9201fc0fc8098832335940d98d7a831b05e49498cbc82f3006c99e880b10ba174c61f84fb10062014020944f02220f0c084836f07ea028c0bc84f5031a1554a3e945b09b614b4a658d50831b0dbc30d8d4482f3006c2e98041289e0fd499e880b10ba200c1e1836f1afe0724a3e945b0a5a532c6b34111822204240bc801a83134c046c04179800a05e40e58f3a82f30014774413da60235b2088c109003601042b2836f0ba64cf461f944f100a202c403862910ba1d34088813d02be055c03f81cb03f22fcc6cc816787e202620abc62906de2f5c6bd91bf01be0fc40a6c009000208a404c413d8036042408885d3027a07740e58e48827b39840d98eac8223006c99e88030ba60104a27810906de0fd409e8111174635ca09ec5d30082513c1fa81cb1afd0426084812f96ba006a084c13d025e010409e810902920014a2783f51bb1052600d85db0b8e00145c684fb0b221adc9808dde821304f4084812f800a3eda084c01b025e04f400283d3101620343da878b02123cea097c13d0036171c2ed8005171a13ec0a483cd100a434c002812f02f1052677483cd100620343c58f3b095e439c08b8fc703e2362c0c6413d803601042b2836f0ba64cf461f944f100a202c42e80f71dba006c2e9933d100a202c1b78565187e0104a27885d01ee01042e9839681ef1e8474a80f682234cf4405885d0ba601a41e18421074214b4a3e8eae81ef18a403f855501ee0f643e441098696536a07bc7a100fe07e4a118098819342949c140b3817a499c00285c70bb653dc99f40a3a196006a04cc06b0aa21f242d585a90ce613943e5406b8c8e19242d6404b821246ec23c90b101fe4714948833905ae01242ff860b2a45006e00d800f00964c9202dc5eb012d012e025800f0036001402d837f1e3e17bc021404b809601ac00780410d6a01ec2e3944f07da525400d805b067d01ee35a80410b2213eca17405b803602a4035804b0bf215742ad801b08e60014001941500b62f9426c80591dde49ba02dc06b000a505402d406b80363734007402d8c521ff403e94851716139c016404b80364a4c646401b8096028400d405988e617e41e3807a8037012c051800f282a016400d83cd100a1d5c972815680374a4c03580050132006c663402da80a00b4a49401b879a006c65f82a319910266933849729fd01ae002808308e60f1c1d6806b242e01ee26c84ff049a430c8d9406b82ae001402dd26704810166007800300b2003c025805b200a331202dc1c1096e0f34663880d18be08643c580df242901667c48003038232b2025c0a3001e5054059806b0096016402d804f277e4b8406480df00f62e341e68c4309f6203467094f10f162f3c676407b800a2dd469d8f37080a01ec69e405b808234dc1e68805100e01d43f5874d07060e4c1f68cd501be310c8df800b00b6042494c90b10a4a4d4a02dccdd29aa338202cc00f014602cc035804b00820dbc04c804f277e4b8406480df1a6e2e341e68c43100a201c4068cdf19d22d9c5b187eb055e1d343c584fd070646fc000814d02920fe402d8059054e0c7c39c40c999a6)) (q (ReplayFast.packedGroup 6 0x1a41e081a51b4e037c0138e0d020e288c4ed8439089e0e6a013c0df0012300400780070bb211a405783d3100a202c40690d300ea1dec3da878b091e08848a980c9023200a200dc4d30012003c8528015000e176475d838103e23f1c08b8da706423fa200ac051240e0054034860f001a006c07682f480370054034800d010213d41d1801b10b64d0c06b8170803713d4034860f00a2499c1e08081000e002400785d9044e15949fc83a3048e216ca14938f2686140c08e851f14121094216843301ae0f7487680f502e61a2418893571f8e4b640188096802b02ec003400d801a00240018f43001a005400d93bf004e001c004800f229e13ec0018f2d03ca4dfa00dc015004e453c27d8009001e001c26981e126fd00560068027002a0024007800302be001c2ec8c1f18363df45be83d11e5a2014405880d09ea428c3d0885d0f1636d470c801b1fd201f40374015804e0024007800d0029009e0da800d8012003c11380a9006a001c2b28009001e089c2f58027007e025c01c800d1ec1009e004800f000e089c2b28026806b04bc00385650012003c1138027006a00e40048007001e17640af83d1100a202c85187a110ba001c004800f0bb2000c00d8eba807300247b44035800e1594004800f044e009c03485eb000617640db90a506d623fc47e8a9722ca2a4c06a852d1ed2152413e83d12502202c01a885d08424db407e80590a0a378a013c3c300d217ac040805127f20e8c1c5838d012e032c9a185031412103c21680a52022460401382d11f8e0a0c27a93cf030d00d6004800f000e17647b28e6d03663ae200dc7952676188c2dc947d02a6006a017c0070012003c2ec92bd100a434c851815c80375074299400d8bb20a8c95e40078006001c7c48009001e000c0038227000a006c017800d1e8e014424f8ef31cf63cbc01c81a703ba06ac8a781b70b0201c2006c02f003600240078007044e0034028849f1de64294001822705b2174c01a81b300aa397a01ac00300aa3aaa006c009001e174c001800d1cce013c9df92e11e42381ca488eb2801b174c001800c8037000c00380051f1600bc0028009001e000c00380bd044e006c02780350376018c0358009001e174c00183cf100a201c03a874d018e14748c2820107da36cc06f8de6806b00bc00d804f000a00240078003000e02f411381bb00c600d4035cc171e7e14748c29171058645cc2f786a50b1d00d6004800f044e02a4004800f000e174c02780050376018c0408003017a0f1c12d8f430a3a46140b182c108c2430c8b8402f800a000c0038f8b0012003c0018007195a174c62d401b8012003c003801589a6174c00181b31d9100360d98eb2800f04bc00380a300a2481c00380a300a2005403483c324ce020c05e8009001e089c006801b00d601ec1d180ed048e216c281934328524e3c28f90dd084a035c5048433085a43b41ee817301ea1a24926802f26ae05dc2d98031006901ee02880690786499c04180bd044e17ac01a86f105a20e8c123885b0a0650a401390dd2302282427a83dd17560482035c015000e03340514015800e02f400280a300a20e8c9a1841f00d20f0c04180d3071900369fc8007825e001c0048f66800f00240028f69017a01ec00380990012003c05980690786499c040800d07a2202c42e947d0a5a018c1d080d5033e107c00a8f590806146c35d806a802b01a41e1880b10ba51f429683a1082a08340fc88030ffa1ed440287a121a6155403f94e31ec24bec8b792b505461b4ca4980150c4a22040e3400d8132002400780b307860034a6540b3800a04b2003c0091ece00240028f69013200240078007194102660048eba80f700247b38009001e0014269812d1ed206cc75d406ba89a129202cc0090882113c21a8a8d13d62a3c06e80df07ae106c8f284008037089c2e385db0069002600484570035007e3da9480801b14b41944009800a006c001800900d6003402c801f277e0e4c6dc8e7b0fe6037c0d39374803f01640068009003601ac00180051e5e3b340e5807b000601040028c3f079e13ec402880b0f6a4e0c0d081a71cf6013c00f92e104ca38746dc82cb275101ee0028003035501660068009003601ac11380a90ba630fc27d8041289e0fb42d0933d101621743da8629100a000c2b2836f00f6057c02792e1013201f402c8bef1b2e03dc75540598006174c61f84fb0082513c1f685a1267a202c3da856500f6013c9708099017a0014a71834b1aee04ac76385f300b10036004801b252601ac0018041000a0dbc65785d3267a513c405880307da1ed40068c930d82505c6338c7b0aaa52149018caa80d7002400d806b00060014059811b1efd02ce0598003008215941b785d3267a30fca278805101613ec314885d017e057c27a80b91c2e3b146d88c1300fa03de0fc8166817f4cf4403874d0ba6000c05f93011ac206cc6bb40bf9cee4dbc6d840b980064c040b68d4c816702cc00281b48167000c2e9933d10161ed405993011aee538c6cb40b39e56538c76240999c02538c6f5407ba67a202c42e87b5100a01042e9944f187e000c113836f05b203dc75586131c8901ae00492930036000c0208005195e32a42e9944f07ea315a006c005000632bc2e994e318f50026097810906fe002400683930fda201c93993bf021a1b049e3859125ea) (ReplayFast.packedGroup 6 0x15540fc94911b1602542e387e90d1a0bca025c02d00960212031c0a1000d012e00e82df0095015e1e19267086100b60b28005000e014405080a5005a22cc28e918500c6101c207917322e246c4065858e805b001c050801d05be066c0db800309a6099c53981dd01710076003801d014205b4016935b012e15742ad80a5282a45c2016c11301721474001816501be000402b874a803b021400e855d02da4efca20929c803b001c040808502da3bcc9df810d0d82007401683af0762510c06080e0805b02140b68ef30032007400380a10d8204349df913301e606bca4a86bf2522156c169802d0ab605b43608591033e0c64320819704f1067e3968369032f0a1c77740f382da1b0407992ed032e0c5c18a8641056609e20cbc33705ba0ce404f40f382da1b0407040c1875a026c07f4097843e162a042c097027901160428044802b0b7c00a80f4809f45ac8b7404d86a602ba022c0c10abe06ba01cd2670071003606f800d266a465c3ac800b0ee60112006c0df04ce0134027940d0e9601d43c794e929aa003400881a7035903be24381970231025e0b287810239011e2b280968027004c1d380ee802f03cc8fb8046800f005c0034197821e04448fd810880d753a40354195896e03720c7c1cf00fd05fe1db855b0aba160c783415b85320a1c072862080c7018c0ad8515037614e41ff817e831b486496a416f88fa1a041d641258a9204920b3c55502b902563cf81c2802f005c03f40578f42064200bc01702ca081402b84e9012905561df816e825b489423192f28257152c2a69136824b1724892411b880e53f200bc01702e5044e002817281fb074c03f40f582da05740f7816681e353a40af40ed831e05aa074d4e9009d00560eb81d10029038e2e681b281971a940e6409180ba4692041c083032901861d18054802f095403080e3001202440029415002e063407680f5019608ac07440eda4160332074c05700d60dc40cb854f0c55038e03080910012545c0b6800502c602440b2807f03b2067c3a5946a80c350540308579000a005c1e2809109b211cc20592032186002404081b529324d6c092855f0d8a18dc00f861680c304f40488bb70011005e12a80e301e2024407683a328520fb403080e927fe1d8c869877b002e13b431c4017802e0422076c00500c2063407480fd09da06f41b8806a80c30014048951702da04f405984ed0426053408d80ed00c103f6084803f025a055405f40e3812203c45db809100a23bcc89c800520361d943a680fd031a05b402b80e30c5503f6a3580ca81e303f4276812a817700140b14091823a059412a81b9225602ec09e809100120f1426c8473218610840da80f1022502ee1e28057037e3f7c09e847309b20c04861804f23aa03c405d41bf8e9251aa0dec46327fe1d8c91c81188373059405980410bbd05063548140836b02041de40978b8e175c04b413b8d2a1a6c097411388e60f14861935d099e1b942db8113027506be0428479075906ae0f38a04834b12a41d6419fa1a61a6c18784f6833311e41d6855f0182066487540e981d204420cdd1af04f619049ad419789b61d8c8ea41918322134a025cbb7009503c68fa80f0813b12bc04e41138522044a060c4112a51011602280c0832707bc04541919d2a01fa0c6c14d2416031a0c4c2950a7e4c32001c0030a1105f60018c3882f3000c7d4417380063e920b8c003185505b60018f3082d7000c65b4167800631f20b2c0031b81058e0018fa282c3000c741415f80063dda0aec0031da9055e0018f9c82a7000c7d5414d8006370a0a4c0031f2904f60018f92825f000c7cc412d80063e42095c003196504760018f4e8237000c5cb4119800635e2088c0031b7d043e0018dc48213000c6de40fd8006316207bc0031b8d03d60018b9881db000c5ca40dd80063e7a06bc0031f2d034e0018fac819b000c71240cb8006353a064c0031bd9031e0018e26817f000c71040bd800638aa05dc0031c2902e60018f0c8167000c7cd40af80063e9a054c003184d02960018c2c8147000c761409980063b4203fc0031da501f60018ed880f7000c76b407180063de2037c0031ee501ae0018dae80b3000c73a405580063dd2027c003194d00fe0018f708073000c608403580063dea018c0031cfd00be0018e868053000c7234027800639f200dc0031ac500560018c72801f000c742400d8006322a004c0031969001e69480038146002400180151e860054004800f000600348a784fb02ca001a006c00d01220054004800f00060584003400d802a000c68f8f7d002a000c006802f1e59003600d80070012003c0018015001a3b240e78c1d184201442ec84f51b6a12d406f802107a6009c40281a109c604747c6801f88f606e200dc009001e429400a8009001e000c00385d9005236d200ac12f0012005400d8f5900d20034040800f00623c9400f90a5009e3aec90e8f6105f24b84706401f8012003c00385d9003e07ca018c009002a006c7ac8bff24ce01a400683c10102003c00385d9044e4efc08681b7214a134c0f0921d1ec20f4440588030f6a08ec11f81f106a63dac26f81e30d72364c47a853503f6383200dc015000e0024007801b16fa3c9200dc009002a003c00385d90036369c014c0df004f4d141e9401b800e00240078015001a006c75d81cf02be))) (q (q (ReplayFast.packedGroup 6 0x110c226833d282e4d0c01a907501e100c6003847928fe0b4c08586cd004a00b4a0a80b5013e084414d82450492009c017903d0d7e02a40c382c5035500be0038027078e04d426c818d219d00660039415005e00c41e3813508fe00b402f81b129de009400c8065020a0b4c041405f800e11fc09a802700e6486402f8105004a0cf415d942b04e2084481c8bdc80e7001c03e802d08fe04d41e38027282a27ec0aa84d70116426c0698437011a01cc5c38121049247ba046c007026a022c0498025067a0aec17d808c8127001c23f8135004e4b540828025067a0aec963808d8492048203ec007005a11fc09a83c7004e505403e84d70846022ca1f8101060a0c3419e81048117001c10a835705a60d0a03ec00708fe04d490c8095202d00e600383c7299605541118fc6806300bc018868d027a021c06d906908c61d6c042900909260fb48c2811107ea0472018c0b3000e022c0188027010e138401c812f019e0274554825101f250ea01cc08b0062009c04384e1005e41a4046875507da01f41fa8039023a4614054407d805a505407980ef00f900e600390690eb6435c01c8fe9068a045c55480c48117001c016802f282a4c0c069803f08c641a406d875b0d1a1a4c80480f100d6277c03ec0c1023900c6003802709c2077c9ec932f0dda1b9c7e3829105021834981803f01ca10ac16d808c805f04f4003802f006201f4049808b13f5024e0039037042a0f1c013816f0dd1022e003807d0422085409a802d08fe0f1c013941509ae426c211843505360d6c07a407d800e11fc09a83c7004e3f1c15d80d3004a041407f807324320c1455989fb086e135a018c0fd09a500be043802709c200bc2f480a9010a01c40c184630da205e434980da805f001c81b802709c2022c043807900ce05f408e94e9006201f42aa81d3005e016483486d107861d5416889b5112d01f6003802700fa028c04e82691552105408c8117046500c601881d30131022e0598087004e118c0cb84e10116001c93383c3282a019c08e83a304d2107c0118103248a0432045c0270bd202a403881830da205ca038d04d02c501be0b686c900760384045875d0eb613548048071027601bc568807b00fa1b4404c407182a6052498a815680df04ec8124035807601e401a837100ba039c038811300de02640498030822701f4049802e80e305740b0855502a246f40e1406f8da201e42e4812514de2d0c42c84b103b500d6038803500de028c0af8059024a1e9ca5a40e782f201ec007817d0125034e003802701cd02a600380270152034a07dc007026a05b43f8834f03ae1a5ca6640ed80765144105815281cf53a401a40cf825a0522062c123043502a625b8152811f08540244085800e06540ab402780c6009c26f80a9023a102c0ad8009000e02a408e8027011e1acc3539415010a0e8c74791ed2482140a042c007010a062400390370076009c23c80a9023a023c35986b9010a50541e491a101c243ac749841501161d543fa92e700a902a600480850151013e0278006811f0024042802708f2023c05dc11d015307040b1408f881647ca042c027282a17da027c13f02c5009e0038027023a013c09a84dd21aa00fc3c0806a809f018c0048027023a013c0b1806786de001409e90690eaa02cc0b9945b00fd017e0038131292d013e013804180c600240e0811c804f001c031805f07ce013c020800700ce018c02780270226017c1f38219005a505413482a11f8e1054212819d06b2045c3318009027a41d401d808b0eaa1ff4059846321e612e434694b880cf001c013811300be0864016941500ce01a413482a1042e10941ac943f04a5019e003805f009e0f9c0318041827a00240598055008201fa027c0bb00bd00de7f4814c804f001c089805f07ce001403183a3006e058c0049075000e164c03c806721921d543ad87f52012013c018802700b24fdc02e83950a8e0c9a027c7f5007601e40d1813d015205c40598055009e4ad49fb805d072a4b9c34c83d70255019e83a90c90eb21d340c28054806f001c089805f0746021410c83c9005a505401b806706be06c41294067800e44648f74037800e40dc0298219079250541418067024e05648f780370a3e03ec88a4085800e0a3c4378085019d017e0478063018a062c1d1800700c603cc076803b0de2039c857875d0eaa1d6c3a087fd201205140a4817902ae013c95a815d00720fdc0a1855528b605d40f8805e818b001c089802d282a065c1e183a304d2107c08180c50b15065e00394e900a900fe00394e9007d023e0038063282a0f1c23f811b09ba430c9fc818b011e02020c5c189000d044e00380630bca179c08993f9031304fc07841138bce17940318113028b001c09fc4b702e5044e0b58113029104b60c580068227001c0ab80f120d209a45548755082a045ca3a402d805a001a078c0f1000d043e34b812d2569043601d8cda81eb296c556814513e50386070816c81e7001c0a684b7021d03860eb80f481973a9c8b440c18a3a46148b9858e812f118c1054095820a0094a1540858abe1502040c13513f622143f8404ba4ce144c80881890a7e18247e3828f0aea04fa020c46306e200ec10e403981be4d42016d4e900710076016801d00fd00b600380a10171007602580cd003a0b2c016811d00820d2c0e5800502e6) (ReplayFast.packedGroup 6 0x1de406684f5005e05b485b813c801f474c066400d8696009c11f4007803204740038023007a505405280cd004a007c02a8aa500ba0fb403b4003806e01fc0018013001600cc006800f02e500360b981a1003204740b280510016003400d91bf0e9601d43d085b90022053c094817a80370174030400d801617340d08019023a1bc4028838d285213ec28b802b001a0294a0a801b0f620084a71834502da00c4222814122e1006e7f8800a801f07e42e6823b0f621ecc3d0874d21fa16e2001c0030002003c03d874b0f4200b2007c0330006003c00580e302e5003e0058029001e006c2e681f9007a08ec3d887b30f421d3482585b8804f1ecc3a68000802702bc0198035006e004c013403781be0592013c00b0bae2ac44fa8027057a039201ac04d001500ce0b1818f001500c64fa89f10472279a010c5cd03f2073c11e4015802a0082017c015008900b60c8800a800b0014005401d803a005a002c005008d00ae002805a804340dc0cc4003800a000a003c021000d009e0029094804b4fe4003402387ce001a00cc007000a030a00bc005015500561e48006802700140e6400d800a17aa005c005017100260db8005801603340048005001a05ca004c1630032002401d80890eaa3f7400a811f002611b4004803b043a01fa00ac015016500360038009010e002c2c984b7032e00340118017018d008e00390370746140c0058269083e4fe41e1802d282a040c8d0804b23da0694a264017800e00240cb800d27f2021c25b803b0046055a006c0070012021c25b803b0016003400b8157018e008e0b380ca802f003401180170165008e8348008802f0474016800d032e002c3ae875510ba005c0649037000e00241b783c3282a01e40058555064a1f1405f8461075a156c2ae8eef255a02f402186d10b8e05fc14f85a6802f002401d80cb0aaa01fa006c009001a04740cb81c102c6001c0348009078e00ec005802309f602243ae87550eb61d047ee9009019a01fc00b816d28ce164409e868d25f9008e004803b004e0e12006c023000e002408e80150076002ca22800d236a022443e875d0eaa0fb431487411fba03340b8817309a653a428080551552045c09b813900fe01b42aa81d302da45240e2940b064607fc166813d07de0bc498285fb035202c43e6400d801204740138313001a13eca2e8265004a1d643b990e302c9009e3f9875f004b4b940044023802a00660178008802b001c00a93f9032d0056002804102c5003600580cc8013001c05080088017018c004800b000a005405d400b800e00ec00a8063003205b408e802300d602248da9271001a037c8cb875909f60164005874d0ee6361c110402380c6013c01380af004a008c0128035006100960038015006600945548035008500960039037006611e41e1802d003200540b68027026a04cc997804300920944015816910ca00945594033804e02ba011c007003205b409a8117004600cc087813c8067001c09a8015023a018c03380848063001c00c8063002a009c0188fc715524f64021807100dd00c60038019007605b401f8097260500960eb807e8047035c03d80dd0d2e075c8794015832e40dc003802308f2018c00c8027282a005402b80af230a0594004800702da037c1a78005276e43243ad90d7028e045c0538fc6802b009c0578007206e0f0c00c802300d2009410b8049004e086415d81af0ac21baca0a926702ee11e4031816d0062171c2de920723da014c36291af2182005487c80d901d500c6003802700d2009410c82bb00460f0c0d78561042e1baca0a8063003240dc00383c3035e1584034821724ce11e40b6920723da3a3c1d180530d8a43b42818033002a19842d78236804b008c23c80248047001c81b805f0266009ca0a801900c600dc002802d007213840b6803107860e8c1348049022a443420f802302060e241d68aa1081e120c363931280bf001c01394150032018c01b8005005a00e4270816d0062017c7e38245022a060202fc007003200c41e1808f1f8d00c60039415004e00640318037000a00b401c816d007e02bc01893030d2e118c06d4039a06e001c1e3813508fe046c3f883ad2432020485c8102806f009c05780270032018c01b86c9001200640b6802700c60d3c09d803b03de064c3ae875b0fc2435c17b814b0592045c3f884e1158500de00c816d00c6009c0b58153029200ec076808902ba118c3ae81570fc203ea00cc007014200640044035800e2aa47e383c3004e11fca65803920221642018c0e9000d006600c805500ba465c0b24019800e006410c8005004e01a47e382bb022e00c401d80890eb6435c80480371fd203dc0889251021100c6003801902163a3c23c9267282a00c406a85350d5e12ac003844117d100c60038019021611e410c8fc7022e436c08e816501be413a00cc019005d009600390370786481c8f691a100a613c200cc007004a00b400c810b282a1b04a0b8273081a46cc04d81ae804b006401283b1005e505c94e840b09f646d408e402f810e013a012c0070032042c3668025013e09141248027005e11e4a3f903d010e00d40188121015d00c681b80070062042c366802d016e505424e86c10d5e13cc06a8188806b001c04380190062042c3668025013e09240f894ef015a009c017847928fe40f41648865086e)) (q (ReplayFast.packedGroup 2 0x340b68001020e001c00c811d13b211142279428800f002c85280091429000600590a5000a00f400580010e96428c03a879509f64d6c1f6800e800700cc00c811d0026000c0b2854f006e01440038005282a02940598011071e147c00a84f51886033200ac00b02da0d2c85b84cd027a0054066401187da) (q (ReplayFast.packedGroup 1 0x5c0b1807f006600dc0b280030002002400590a5007a006408e89e701a2009427d800b214a134c11780550ea20242000c019023a002c00290a50012) (ReplayFast.packedGroup 0 0x3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29845 : (runProg 6 (evenMask 217) (s29845,get4 s29845 0) p29845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h16 h36 h38 h39 h48 h52 h68 h72 h74 h80 h85 h86 h102 h104 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29845 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1162,Z5053,Z1162,Z1162⟩,⟨(R Z2141 u44 44),(R (R Z6555 u52 52) u116 116),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2932 121),Z7344,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3873,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1379 91),Z5352,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),(R (R (R Z6967 u52 52) u85 85) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3142 121),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z668,Z4300,Z668,Z668⟩,⟨Z1532,(R Z5671 u36 36),Z1532,Z1532⟩,⟨Z2551,Z7112,Z2551,Z2551⟩,⟨Z3277,Z7654,Z3277,Z3277⟩⟩,⟨⟨Z933,(R Z4585 u36 36),Z933,Z933⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6178 u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2780,(R (R Z7225 u74 74) u85 85),Z2780,Z2780⟩,⟨Z3447,Z7786,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1196 u85 85),(R (R (R Z5092 u14 14) u36 36) u86 86),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2201 108),(R (R Z6588 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2950 57),(R Z7371 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u72 Z382 72),Z4060,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u27 Z1396 27),(R Z5441 u86 86),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2371,(R (R Z6997 u52 52) u116 116),Z2371,Z2371⟩,⟨Z3181,(R (R Z7570 u85 85) u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z729 16),(R Z4360 u86 86),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1560 27),Z5750,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2588 u116 116),Z7142,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3302,Z7688,Z3302,Z3302⟩⟩,⟨⟨Z989,(R Z4659 u48 48),Z989,Z989⟩,⟨Z1817,(R (R (R Z6220 u52 52) u74 74) u116 116),Z1817,Z1817⟩,⟨Z2819,(R (R Z7249 u74 74) u104 104),Z2819,Z2819⟩,⟨Z3519,(R Z7811 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3776,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1232,(R Z5136 u14 14),Z1232,Z1232⟩,⟨(R u108 Z2260 108),(R (R Z6676 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2982 121),(R Z7490 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4144 u14 14),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1428 91),(R (R Z5491 u48 48) u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,Z7028,Z2414,Z2414⟩,⟨Z3204,(R Z7596 u85 85),Z3204,Z3204⟩⟩,⟨⟨(R Z774 u80 80),Z4456,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1598 91),Z5829,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2644 u116 116),(R (R Z7168 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3326,Z7736,Z3326,Z3326⟩⟩,⟨⟨Z1065,Z4692,Z1065,Z1065⟩,⟨(R u101 Z1996 101),Z6358,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2856,(R (R (R (R Z7268 u52 52) u74 74) u104 104) u116 116),Z2856,Z2856⟩,⟨Z3570,(R (R Z7849 u52 52) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5236,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2276,(R Z6914 u74 74),Z2276,Z2276⟩,⟨(R u108 Z3094 108),Z7516,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u4 Z579 4),Z4232,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1501,Z5596,Z1501,Z1501⟩,⟨(R (R Z2485 u80 80) u104 104),Z7057,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3251,(R (R (R Z7623 u52 52) u85 85) u116 116),Z3251,Z3251⟩⟩,⟨⟨Z887,(R Z4528 u48 48),Z887,Z887⟩,⟨(R Z1653 u80 80),(R Z6102 u74 74),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u101 Z2740 101),(R Z7206 u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3382,(R (R Z7759 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z1108,(R (R Z4911 u14 14) u36 36),Z1108,Z1108⟩,⟨(R u121 Z2096 121),(R Z6448 u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2887,(R Z7307 u85 85),Z2887,Z2887⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3692,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1168,(R Z5069 u14 14),Z1168,Z1168⟩,⟨Z2148,Z6564,Z2148,Z2148⟩,⟨(R u121 Z2938 121),(R Z7354 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3879,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u91 Z1383 91),(R (R Z5375 u36 36) u48 48),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2335,Z6973,Z2335,Z2335⟩,⟨(R u121 Z3150 121),(R (R Z7553 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z706,(R Z4316 u86 86),Z706,Z706⟩,⟨Z1539,Z5704,Z1539,Z1539⟩,⟨Z2561,Z7122,Z2561,Z2561⟩,⟨(R Z3288 u48 48),(R Z7661 u104 104),(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩,⟨⟨(R u27 Z941 27),Z4600,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1759 u102 102),(R Z6185 u74 74),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2800 u102 102),(R (R Z7230 u74 74) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3472,(R (R Z7791 u52 52) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3743,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1202,(R (R Z5100 u14 14) u86 86),Z1202,Z1202⟩,⟨Z2214,(R (R (R Z6614 u52 52) u104 104) u116 116),Z2214,Z2214⟩,⟨(R u57 Z2954 57),(R Z7375 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R Z4095 u48 48),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨(R u27 Z1400 27),(R Z5452 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2379 u102 102),Z7003,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3188,(R Z7578 u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u16 Z734 16),(R Z4384 u36 36),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u27 Z1570 27),(R Z5767 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2592,(R (R (R Z7148 u52 52) u104 104) u116 116),Z2592,Z2592⟩,⟨Z3307,Z7696,Z3307,Z3307⟩⟩,⟨⟨(R u4 Z1003 4),(R Z4665 u48 48),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u37 Z1885 37),(R Z6231 u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2829 u39 39),(R Z7254 u74 74),(R Z2829 u39 39),(R Z2829 u39 39)⟩,⟨Z3538,(R Z7815 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u72 Z1237 72),(R (R Z5158 u14 14) u48 48),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 Z2264 108),(R (R Z6696 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7495 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4156 u14 14),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1447,(R Z5504 u86 86),Z1447,Z1447⟩,⟨Z2424,(R (R Z7033 u52 52) u116 116),Z2424,Z2424⟩,⟨Z3208,(R (R (R Z7601 u52 52) u85 85) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),Z4472,(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48)⟩,⟨(R u16 Z1618 16),(R Z5849 u48 48),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u37 Z2703 37),(R Z7177 u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3351,Z7740,Z3351,Z3351⟩⟩,⟨⟨Z1096,Z4708,Z1096,Z1096⟩,⟨(R u101 Z2000 101),(R (R Z6385 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2861,(R Z7278 u74 74),Z2861,Z2861⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3837,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1326,Z5264,Z1326,Z1326⟩,⟨(R u37 Z2285 37),(R Z6924 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3106 57),(R Z7523 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z634,Z4263,Z634,Z634⟩,⟨Z1507,Z5604,Z1507,Z1507⟩,⟨(R u57 Z2497 57),Z7065,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3259,(R (R (R Z7628 u52 52) u85 85) u116 116),Z3259,Z3259⟩⟩,⟨⟨Z901,Z4544,Z901,Z901⟩,⟨(R Z1657 u80 80),Z6114,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2758,(R (R (R Z7211 u52 52) u74 74) u116 116),Z2758,Z2758⟩,⟨Z3388,(R (R Z7764 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z1112,Z4939,Z1112,Z1112⟩,⟨(R u121 Z2109 121),(R (R Z6478 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7322 u85 85),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1180,(R Z5076 u14 14),Z1180,Z1180⟩,⟨Z2160,(R Z6572 u104 104),Z2160,Z2160⟩,⟨(R u121 Z2942 121),Z7360,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R u91 Z1388 91),(R Z5397 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2354 u14 14) u38 38),Z6982,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3166,Z7558,Z3166,Z3166⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4328 u86 86),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R Z1548 u86 86),(R Z5732 u48 48),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2567 u52 52),(R Z7129 u104 104),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3293,Z7673,Z3293,Z3293⟩⟩,⟨⟨(R u91 Z967 91),(R Z4624 u48 48),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,(R Z6194 u74 74),Z1765,Z1765⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7236 u74 74),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3491,(R Z7803 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1210,(R (R Z5120 u14 14) u48 48),Z1210,Z1210⟩,⟨(R u108 Z2252 108),(R Z6624 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2974 121),Z7386,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4112,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1404 27),(R Z5460 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2395,(R Z7010 u104 104),Z2395,Z2395⟩,⟨Z3195,(R Z7586 u85 85),Z3195,Z3195⟩⟩,⟨⟨Z761,Z4412,Z761,Z761⟩,⟨(R u91 Z1584 91),(R (R Z5773 u36 36) u48 48),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2616 u52 52),(R (R Z7159 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3312,(R (R (R Z7708 u52 52) u104 104) u116 116),Z3312,Z3312⟩⟩,⟨⟨Z1026,(R Z4669 u48 48),Z1026,Z1026⟩,⟨(R u101 Z1896 101),Z6254,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2837,(R Z7259 u74 74),Z2837,Z2837⟩,⟨Z3546,Z7835,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u72 Z1247 72),(R (R Z5177 u14 14) u48 48),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2268 108),(R Z6893 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7500 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4180 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1470,(R Z5508 u86 86),Z1470,Z1470⟩,⟨Z2431,(R (R Z7045 u74 74) u104 104),Z2431,Z2431⟩,⟨Z3219,(R (R Z7607 u85 85) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u1 Z836 1),Z4504,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u16 Z1625 16),Z5869,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u37 Z2712 37),(R Z7183 u74 74),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3357,(R Z7745 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z1100,Z4720,Z1100,Z1100⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48),(R Z6406 u85 85),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48)⟩,⟨Z2868,(R (R (R Z7283 u52 52) u74 74) u116 116),Z2868,Z2868⟩,Z3591⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u36 36),Z3854,(R (R (R u4 Z163 4) u8 8) u36 36),(R (R (R u4 Z163 4) u8 8) u36 36)⟩,⟨Z1344,Z5312,Z1344,Z1344⟩,⟨(R u37 Z2296 37),Z6950,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3116 57),Z7528,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z642 u14 14),Z4280,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1515,(R Z5633 u48 48),Z1515,Z1515⟩,⟨(R u121 Z2519 121),(R Z7087 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3264,(R (R Z7639 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z913,(R Z4560 u36 36),Z913,Z913⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6130,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2766,(R (R Z7215 u74 74) u85 85),Z2766,Z2766⟩,⟨Z3413,(R Z7770 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z1148,(R Z4955 u86 86),Z1148,Z1148⟩,⟨Z2126,Z6500,Z2126,Z2126⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R (R Z7328 u52 52) u85 85) u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1184,(R (R Z5088 u14 14) u86 86),Z1184,Z1184⟩,⟨(R Z2193 u44 44),Z6584,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2946,(R (R Z7366 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z334 72),Z3888,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1392 91),Z5414,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2361,Z6990,Z2361,Z2361⟩,⟨Z3175,Z7565,Z3175,Z3175⟩⟩,⟨⟨(R u16 Z725 16),(R Z4348 u86 86),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R Z1552 u86 86),(R Z5737 u48 48),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2584,Z7135,Z2584,Z2584⟩,⟨Z3298,Z7680,Z3298,Z3298⟩⟩,⟨⟨(R u91 Z979 91),(R Z4652 u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1812,(R (R Z6204 u74 74) u104 104),Z1812,Z1812⟩,⟨Z2811,(R Z7242 u74 74),Z2811,Z2811⟩,⟨Z3509,(R Z7807 u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z1219,(R (R Z5128 u14 14) u36 36),Z1219,Z1219⟩,⟨(R u108 Z2256 108),(R (R Z6659 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2978 121),(R (R Z7392 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4130 u14 14) u86 86),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1424 91),(R (R Z5481 u48 48) u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2405 u48 48),(R Z7014 u104 104),(R Z2405 u48 48),(R Z2405 u48 48)⟩,⟨Z3200,(R Z7592 u85 85),Z3200,Z3200⟩⟩,⟨⟨Z770,(R Z4432 u36 36),Z770,Z770⟩,⟨(R u91 Z1591 91),(R Z5788 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2636,Z7164,Z2636,Z2636⟩,⟨Z3319,(R (R Z7727 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z4676,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u101 Z1902 101),Z6286,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2850,(R Z7263 u74 74),Z2850,Z2850⟩,⟨Z3564,(R (R Z7839 u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3820,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5211 u86 86),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2272 108),(R (R Z6909 u74 74) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3074 u52 52),(R (R Z7508 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u91 Z557 91),Z4212,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1496,(R Z5568 u48 48),Z1496,Z1496⟩,⟨(R u108 Z2462 108),(R Z7051 u74 74),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3237,(R (R Z7611 u85 85) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z859 65),Z4520,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1641,(R Z6070 u104 104),Z1641,Z1641⟩,⟨(R u101 Z2729 101),(R Z7187 u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3375,(R (R Z7755 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z1104,(R Z4905 u14 14),Z1104,Z1104⟩,⟨(R u57 Z2070 57),(R Z6426 u85 85),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2875,(R (R (R Z7288 u52 52) u74 74) u116 116),Z2875,Z2875⟩,Z3598⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3862,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1357 u74 74),(R (R Z5317 u36 36) u86 86),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2311 101),(R Z6961 u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3132 121),(R (R Z7535 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z648,Z4292,Z648,Z648⟩,⟨(R Z1526 u14 14),Z5642,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2537,(R (R Z7099 u85 85) u104 104),Z2537,Z2537⟩,⟨Z3269,Z7647,Z3269,Z3269⟩⟩,⟨⟨Z929,(R Z4573 u36 36),Z929,Z929⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6156 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2776 u38 38),(R (R (R Z7219 u74 74) u85 85) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3441,(R Z7774 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z1152,Z4991,Z1152,Z1152⟩,⟨Z2137,(R Z6538 u104 104),Z2137,Z2137⟩,⟨(R u57 Z2926 57),Z7338,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1163,(R (R Z5058 u14 14) u86 86),Z1163,Z1163⟩,⟨(R Z2143 u44 44),(R (R Z6556 u52 52) u116 116),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2933 121),(R (R Z7349 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3874,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1380 91),(R Z5353 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),(R Z6969 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3143 121),(R Z7543 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z669,Z4304,Z669,Z669⟩,⟨Z1533,(R Z5688 u48 48),Z1533,Z1533⟩,⟨Z2558,(R (R Z7114 u52 52) u116 116),Z2558,Z2558⟩,⟨Z3279,Z7655,Z3279,Z3279⟩⟩,⟨⟨(R Z934 u86 86),(R Z4587 u36 36),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6181 u74 74) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2781,(R (R Z7226 u74 74) u85 85),Z2781,Z2781⟩,⟨Z3449,(R (R Z7787 u52 52) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1199,(R (R (R Z5095 u14 14) u48 48) u86 86),Z1199,Z1199⟩,⟨(R u108 Z2203 108),Z6596,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2951 57),(R Z7372 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z4072,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R u27 Z1397 27),(R Z5442 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2374,Z6999,Z2374,Z2374⟩,⟨Z3183,(R Z7573 u85 85),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z731 16),(R Z4364 u86 86),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u27 Z1564 27),Z5751,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2589 u116 116),Z7143,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3303,Z7691,Z3303,Z3303⟩⟩,⟨⟨(R u4 Z992 4),(R Z4660 u48 48),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u108 Z1846 108),(R Z6222 u74 74),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2821,(R Z7251 u74 74),Z2821,Z2821⟩,⟨Z3521,(R (R (R Z7812 u52 52) u104 104) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u72 Z1233 72),(R (R Z5141 u14 14) u48 48),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2261 108),Z6678,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2998,(R Z7491 u85 85),Z2998,Z2998⟩⟩,⟨⟨(R Z481 u14 14),(R Z4148 u14 14),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1429 91),(R (R Z5492 u48 48) u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,Z7029,Z2418,Z2418⟩,⟨Z3205,(R (R Z7597 u85 85) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R Z775 u80 80),Z4460,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1603,Z5834,Z1603,Z1603⟩,⟨(R Z2645 u116 116),(R (R Z7169 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3327,(R (R Z7737 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z1066,Z4696,Z1066,Z1066⟩,⟨(R u101 Z1997 101),Z6362,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2857,(R (R Z7269 u74 74) u104 104),Z2857,Z2857⟩,⟨Z3572,(R (R Z7850 u52 52) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5247,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2278 37),(R Z6915 u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u108 Z3097 108),(R (R Z7518 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),Z4244,(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨Z1502,Z5600,Z1502,Z1502⟩,⟨Z2488,Z7058,Z2488,Z2488⟩,⟨Z3252,(R Z7625 u85 85),Z3252,Z3252⟩⟩,⟨⟨Z894,Z4532,Z894,Z894⟩,⟨Z1654,Z6105,Z1654,Z1654⟩,⟨(R Z2748 u85 85),(R (R Z7207 u74 74) u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3384,Z7760,Z3384,Z3384⟩⟩,⟨⟨Z1109,(R (R Z4914 u14 14) u48 48),Z1109,Z1109⟩,⟨(R u121 Z2100 121),Z6456,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2889,Z7310,Z2889,Z2889⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3694,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1169,(R Z5072 u14 14),Z1169,Z1169⟩,⟨(R u108 Z2154 108),Z6568,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2939 121),Z7357,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3880,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1384 91),(R Z5381 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z6974 u104 104),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3155,Z7555,Z3155,Z3155⟩⟩,⟨⟨Z707,(R Z4320 u86 86),Z707,Z707⟩,⟨Z1542,(R (R Z5710 u36 36) u48 48),Z1542,Z1542⟩,⟨(R Z2562 u52 52),(R (R Z7124 u52 52) u116 116),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨(R Z3289 u48 48),(R Z7662 u104 104),(R Z3289 u48 48),(R Z3289 u48 48)⟩⟩,⟨⟨(R u27 Z945 27),Z4605,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1760 u102 102),(R Z6187 u74 74),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7232 u74 74),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3475,(R (R Z7792 u52 52) u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3745,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1203,(R (R Z5101 u14 14) u86 86),Z1203,Z1203⟩,⟨Z2222,(R (R (R Z6615 u52 52) u104 104) u116 116),Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R Z7376 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R Z4096 u48 48),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨(R u27 Z1401 27),(R Z5453 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2380 u102 102),Z7004,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3192,(R Z7579 u85 85),Z3192,Z3192⟩⟩,⟨⟨Z739,(R Z4396 u48 48),Z739,Z739⟩,⟨(R u27 Z1571 27),(R (R Z5770 u36 36) u48 48),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2593 u116 116),(R Z7150 u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3309,Z7699,Z3309,Z3309⟩⟩,⟨⟨(R u4 Z1006 4),(R Z4666 u48 48),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z6232 u74 74),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R Z2830 u39 39),(R Z7255 u74 74),(R Z2830 u39 39),(R Z2830 u39 39)⟩,⟨Z3539,(R Z7816 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3791,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u72 Z1244 72),(R (R Z5174 u14 14) u48 48),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2265 108),(R (R Z6700 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7496 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4160 u14 14),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1455,(R Z5505 u86 86),Z1455,Z1455⟩,⟨Z2427,(R Z7037 u74 74),Z2427,Z2427⟩,⟨Z3209,(R Z7602 u85 85),Z3209,Z3209⟩⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R Z4476 u36 36),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48)⟩,⟨(R u16 Z1620 16),(R Z5850 u48 48),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u37 Z2706 37),(R Z7178 u74 74),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3352,(R Z7742 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z1097,Z4709,Z1097,Z1097⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u48 48),(R (R Z6386 u52 52) u116 116),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u48 48),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u48 48)⟩,⟨Z2862,(R (R (R Z7279 u52 52) u74 74) u116 116),Z2862,Z2862⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3839,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1329,(R Z5294 u48 48),Z1329,Z1329⟩,⟨(R u37 Z2290 37),(R (R Z6928 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3110 57),Z7525,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z637,Z4264,Z637,Z637⟩,⟨Z1509,Z5606,Z1509,Z1509⟩,⟨(R u57 Z2499 57),Z7066,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3260,(R (R (R Z7629 u52 52) u85 85) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z904,Z4548,Z904,Z904⟩,⟨(R Z1658 u80 80),(R Z6118 u85 85),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2760,(R Z7212 u74 74),Z2760,Z2760⟩,⟨Z3390,(R (R Z7765 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z1113,Z4948,Z1113,Z1113⟩,⟨Z2112,(R (R Z6479 u52 52) u116 116),Z2112,Z2112⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7323 u85 85),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1181,(R Z5077 u14 14),Z1181,Z1181⟩,⟨(R Z2168 u74 74),Z6577,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2943 121),Z7361,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3884,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u91 Z1389 91),(R Z5399 u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2355 u14 14) u38 38) u48 48),Z6983,(R (R (R Z2355 u14 14) u38 38) u48 48),(R (R (R Z2355 u14 14) u38 38) u48 48)⟩,⟨Z3172,(R (R Z7561 u52 52) u116 116),Z3172,Z3172⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4332 u36 36) u86 86),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1549,(R Z5734 u48 48),Z1549,Z1549⟩,⟨Z2573,Z7132,Z2573,Z2573⟩,⟨Z3294,(R (R Z7674 u52 52) u116 116),Z3294,Z3294⟩⟩,⟨⟨(R u91 Z971 91),Z4636,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z6200 u74 74),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2806,(R Z7237 u74 74),Z2806,Z2806⟩,⟨Z3493,(R (R (R Z7804 u52 52) u104 104) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1212,(R Z5123 u14 14),Z1212,Z1212⟩,⟨(R u108 Z2253 108),Z6654,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2975 121),Z7387,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z429,Z4115,Z429,Z429⟩,⟨(R u91 Z1421 91),(R Z5461 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,(R Z7011 u104 104),Z2401,Z2401⟩,⟨Z3196,(R Z7588 u85 85),Z3196,Z3196⟩⟩,⟨⟨Z764,Z4416,Z764,Z764⟩,⟨(R u91 Z1585 91),(R Z5778 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2618 u52 52),Z7161,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3313,(R (R Z7719 u52 52) u116 116),Z3313,Z3313⟩⟩,⟨⟨(R Z1036 u68 68),(R Z4670 u48 48),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1898 101),(R Z6264 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2839,(R Z7260 u74 74),Z2839,Z2839⟩,⟨Z3547,Z7836,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1249 u86 86),(R Z5189 u14 14),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 Z2269 108),(R (R Z6897 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7502,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4184 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1476,Z5529,Z1476,Z1476⟩,⟨Z2432,(R Z7048 u74 74),Z2432,Z2432⟩,⟨Z3231,(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z842 1),Z4508,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u16 Z1626 16),Z5870,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u37 Z2714 37),(R (R (R Z7184 u52 52) u74 74) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3359,(R Z7746 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z1101,Z4724,Z1101,Z1101⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48),(R Z6410 u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2869,(R Z7284 u74 74),Z2869,Z2869⟩,Z3593⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),Z3858,(R (R (R u4 Z164 4) u8 8) u36 36),(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨Z1351,(R Z5314 u86 86),Z1351,Z1351⟩,⟨(R u101 Z2304 101),(R Z6951 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3117 57),Z7529,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z643 u14 14),Z4284,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1518,(R Z5634 u48 48),Z1518,Z1518⟩,⟨(R u121 Z2525 121),(R (R Z7091 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3265,Z7642,Z3265,Z3265⟩⟩,⟨⟨Z918,(R (R Z4564 u36 36) u48 48),Z918,Z918⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6146,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2768,(R (R Z7216 u74 74) u85 85),Z2768,Z2768⟩,⟨Z3415,(R Z7771 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z1149,(R (R Z4956 u36 36) u86 86),Z1149,Z1149⟩,⟨Z2134,Z6509,Z2134,Z2134⟩,⟨(R u57 Z2917 57),(R Z7330 u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1193,(R (R Z5089 u14 14) u86 86),Z1193,Z1193⟩,⟨(R Z2194 u44 44),(R (R Z6585 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2947 57),Z7367,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u72 Z335 72),Z3891,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1393 91),(R Z5431 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2365,Z6992,Z2365,Z2365⟩,⟨Z3178,Z7566,Z3178,Z3178⟩⟩,⟨⟨(R u16 Z726 16),(R Z4352 u86 86),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1554 27),Z5747,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,Z7136,Z2585,Z2585⟩,⟨Z3299,(R (R Z7682 u52 52) u116 116),Z3299,Z3299⟩⟩,⟨⟨(R u91 Z980 91),(R Z4656 u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1813,(R Z6214 u74 74),Z1813,Z1813⟩,⟨Z2813,(R (R (R Z7244 u52 52) u74 74) u116 116),Z2813,Z2813⟩,⟨Z3510,(R (R (R Z7808 u52 52) u104 104) u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3757,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1224 u8 8),(R (R Z5131 u14 14) u48 48),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2257 108),(R (R Z6660 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2979 121),(R (R Z7393 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z462,(R (R Z4131 u14 14) u86 86),Z462,Z462⟩,⟨(R u91 Z1425 91),(R Z5487 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2406 u39 39) u48 48),(R Z7015 u104 104),(R (R Z2406 u39 39) u48 48),(R (R Z2406 u39 39) u48 48)⟩,⟨Z3201,(R (R (R Z7593 u52 52) u85 85) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R Z771 u80 80),Z4436,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1592 91),(R Z5798 u48 48),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,Z7165,Z2639,Z2639⟩,⟨Z3321,(R (R Z7728 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z4680,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u101 Z1903 101),(R Z6350 u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2853,(R Z7264 u74 74),Z2853,Z2853⟩,⟨Z3566,Z7841,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3823,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5212 u36 36) u86 86),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2273 108),(R Z6911 u74 74),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7511,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z565,(R Z4216 u36 36),Z565,Z565⟩,⟨(R Z1498 u85 85),(R Z5571 u48 48),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2464,(R Z7052 u74 74),Z2464,Z2464⟩,⟨Z3240,(R Z7618 u85 85),Z3240,Z3240⟩⟩,⟨⟨(R u65 Z866 65),Z4524,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1643,(R Z6072 u104 104),Z1643,Z1643⟩,⟨(R u101 Z2732 101),(R (R Z7202 u74 74) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3376,Z7756,Z3376,Z3376⟩⟩,⟨⟨Z1105,(R (R Z4906 u14 14) u86 86),Z1105,Z1105⟩,⟨(R u57 Z2076 57),(R Z6428 u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2879,(R (R (R Z7289 u52 52) u74 74) u116 116),Z2879,Z2879⟩,Z3599⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3864,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1358 u74 74),(R (R Z5320 u48 48) u86 86),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2313 101),(R Z6962 u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),Z7537,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z657,Z4296,Z657,Z657⟩,⟨Z1527,Z5649,Z1527,Z1527⟩,⟨Z2541,(R (R (R Z7103 u52 52) u85 85) u116 116),Z2541,Z2541⟩,⟨Z3271,(R (R Z7648 u52 52) u116 116),Z3271,Z3271⟩⟩,⟨⟨(R Z930 u86 86),(R Z4576 u36 36),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6160,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2777 u38 38),(R (R Z7221 u74 74) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3443,(R Z7775 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z1158,(R Z5020 u36 36),Z1158,Z1158⟩,⟨(R Z2138 u44 44),Z6550,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2929 57),(R (R Z7339 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1164,(R (R Z5066 u14 14) u48 48),Z1164,Z1164⟩,⟨(R u108 Z2144 108),Z6558,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2934 121),Z7351,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3875,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1381 91),(R Z5356 u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,(R Z6970 u85 85),Z2325,Z2325⟩,⟨(R u121 Z3144 121),(R Z7544 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z670,Z4308,Z670,Z670⟩,⟨Z1536,(R Z5689 u48 48),Z1536,Z1536⟩,⟨Z2559,Z7118,Z2559,Z2559⟩,⟨Z3282,(R (R Z7656 u52 52) u116 116),Z3282,Z3282⟩⟩,⟨⟨(R Z935 u86 86),(R Z4588 u36 36),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6182 u74 74) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2784,(R Z7228 u74 74),Z2784,Z2784⟩,⟨Z3469,Z7789,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1200 u85 85),(R (R Z5098 u14 14) u86 86),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2205 108),(R Z6612 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2952 57),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z4080,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨(R u27 Z1398 27),(R Z5443 u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2376 u102 102),Z7000,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3186,(R (R (R Z7574 u52 52) u85 85) u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z732 16),(R Z4368 u86 86),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1565 27),Z5752,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2590 u116 116),(R Z7146 u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3304,(R (R Z7693 u52 52) u116 116),Z3304,Z3304⟩⟩,⟨⟨(R u4 Z995 4),(R Z4662 u48 48),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6224 u74 74),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2824,(R Z7252 u74 74),Z2824,Z2824⟩,⟨Z3524,(R (R (R Z7813 u52 52) u104 104) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u72 Z1235 72),(R Z5144 u14 14),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2262 108),(R (R Z6690 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7492 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z4150 u14 14) u36 36),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u91 Z1430 91),(R (R Z5493 u48 48) u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2420,(R (R Z7031 u52 52) u116 116),Z2420,Z2420⟩,⟨Z3206,(R Z7599 u85 85),Z3206,Z3206⟩⟩,⟨⟨(R u16 Z783 16),Z4464,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1606,(R Z5847 u48 48),Z1606,Z1606⟩,⟨Z2646,(R (R Z7175 u74 74) u85 85),Z2646,Z2646⟩,⟨Z3339,Z7738,Z3339,Z3339⟩⟩,⟨⟨Z1067,Z4700,Z1067,Z1067⟩,⟨(R u101 Z1998 101),Z6377,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,(R (R Z7270 u74 74) u104 104),Z2858,Z2858⟩,⟨Z3574,(R (R Z7851 u52 52) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3833,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,Z5257,Z1307,Z1307⟩,⟨(R u37 Z2281 37),(R Z6916 u74 74),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3100 u116 116),Z7520,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),(R Z4256 u86 86),(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨Z1504,(R Z5601 u48 48),Z1504,Z1504⟩,⟨(R u57 Z2490 57),(R Z7060 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3257,(R Z7626 u85 85),Z3257,Z3257⟩⟩,⟨⟨Z896,Z4536,Z896,Z896⟩,⟨(R Z1655 u80 80),Z6106,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2753,(R Z7209 u74 74),Z2753,Z2753⟩,⟨Z3385,Z7761,Z3385,Z3385⟩⟩,⟨⟨Z1110,(R Z4917 u14 14),Z1110,Z1110⟩,⟨(R u121 Z2102 121),Z6460,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2894,(R Z7312 u104 104),Z2894,Z2894⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3696,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1170,(R (R Z5073 u14 14) u86 86),Z1170,Z1170⟩,⟨(R u108 Z2155 108),(R Z6570 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2940 121),(R (R Z7358 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u72 Z284 72),Z3881,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1385 91),Z5386,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2351 u14 14) u38 38) u48 48),(R (R Z6978 u52 52) u116 116),(R (R (R Z2351 u14 14) u38 38) u48 48),(R (R (R Z2351 u14 14) u38 38) u48 48)⟩,⟨Z3158,Z7556,Z3158,Z3158⟩⟩,⟨⟨Z717,(R Z4322 u86 86),Z717,Z717⟩,⟨Z1545,(R Z5713 u36 36),Z1545,Z1545⟩,⟨(R Z2563 u52 52),Z7126,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3291,(R (R (R Z7663 u52 52) u104 104) u116 116),Z3291,Z3291⟩⟩,⟨⟨(R u27 Z951 27),Z4608,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1761 u102 102),(R Z6190 u74 74),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7233 u74 74),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3479,(R (R Z7793 u52 52) u116 116),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1206,(R Z5115 u14 14),Z1206,Z1206⟩,⟨(R u108 Z2250 108),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2956 57),Z7383,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,⟨(R u27 Z1402 27),(R (R Z5454 u36 36) u86 86),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2381 u102 102),(R (R Z7005 u52 52) u116 116),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3193,(R Z7582 u85 85),Z3193,Z3193⟩⟩,⟨⟨Z742,Z4400,Z742,Z742⟩,⟨(R u27 Z1572 27),(R (R Z5771 u36 36) u48 48),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,(R Z7151 u104 104),Z2594,Z2594⟩,⟨Z3310,(R (R Z7701 u52 52) u116 116),Z3310,Z3310⟩⟩,⟨⟨(R Z1011 u52 52),(R Z4667 u48 48),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1894 101),Z6238,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2831 u39 39),(R Z7256 u74 74),(R Z2831 u39 39),(R Z2831 u39 39)⟩,⟨Z3540,(R Z7817 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3792,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1245,(R (R Z5175 u14 14) u48 48),Z1245,Z1245⟩,⟨(R u108 Z2266 108),Z6712,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7497 u52 52) u85 85) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4164 u14 14) u48 48),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1467,(R Z5506 u86 86),Z1467,Z1467⟩,⟨Z2429,(R (R Z7040 u74 74) u85 85),Z2429,Z2429⟩,⟨Z3210,(R Z7603 u85 85),Z3210,Z3210⟩⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),(R Z4488 u48 48),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48)⟩,⟨Z1621,(R Z5851 u48 48),Z1621,Z1621⟩,⟨(R u37 Z2708 37),(R Z7179 u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3353,(R Z7743 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z1098,Z4712,Z1098,Z1098⟩,⟨(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u48 48),(R (R Z6387 u52 52) u116 116),(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u48 48),(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u48 48)⟩,⟨Z2863,(R Z7281 u74 74),Z2863,Z2863⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3840,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,(R Z5297 u48 48),Z1330,Z1330⟩,⟨(R u37 Z2291 37),Z6929,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3111 57),Z7526,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z639 u14 14),Z4272,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1511,Z5607,Z1511,Z1511⟩,⟨(R u57 Z2503 57),Z7067,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3262,(R Z7631 u85 85),Z3262,Z3262⟩⟩,⟨⟨Z906,Z4552,Z906,Z906⟩,⟨Z1659,Z6126,Z1659,Z1659⟩,⟨Z2762,(R Z7213 u74 74),Z2762,Z2762⟩,⟨Z3403,Z7767,Z3403,Z3403⟩⟩,⟨⟨Z1114,(R Z4953 u86 86),Z1114,Z1114⟩,⟨Z2117,(R (R Z6480 u52 52) u116 116),Z2117,Z2117⟩,⟨(R Z2909 u104 104),(R (R Z7324 u85 85) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1182,(R (R Z5081 u14 14) u48 48),Z1182,Z1182⟩,⟨Z2170,Z6579,Z2170,Z2170⟩,⟨(R u121 Z2944 121),(R Z7362 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3885,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u91 Z1390 91),(R Z5402 u48 48),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2358,Z6986,Z2358,Z2358⟩,⟨Z3173,(R (R Z7562 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4336 u86 86),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R Z1550 u86 86),(R Z5735 u48 48),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2574,(R (R Z7133 u52 52) u116 116),Z2574,Z2574⟩,⟨Z3296,Z7676,Z3296,Z3296⟩⟩,⟨⟨(R u91 Z973 91),Z4640,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z6201 u74 74) u104 104),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2808,(R Z7238 u74 74),Z2808,Z2808⟩,⟨Z3495,(R Z7805 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1214,(R Z5125 u14 14),Z1214,Z1214⟩,⟨(R u108 Z2254 108),(R (R Z6657 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2976 121),(R (R Z7388 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4124 u14 14),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1422 91),(R Z5462 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2403 u39 39) u48 48),(R (R (R Z7012 u52 52) u104 104) u116 116),(R (R Z2403 u39 39) u48 48),(R (R Z2403 u39 39) u48 48)⟩,⟨Z3198,(R (R Z7589 u85 85) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z765,Z4420,Z765,Z765⟩,⟨(R u91 Z1586 91),(R Z5782 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,Z7162,Z2632,Z2632⟩,⟨Z3314,Z7721,Z3314,Z3314⟩⟩,⟨⟨(R Z1037 u116 116),(R Z4671 u48 48),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1899 101),Z6270,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2841,(R (R (R Z7261 u52 52) u74 74) u116 116),Z2841,Z2841⟩,⟨Z3550,(R (R Z7837 u52 52) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3814,Z88,Z88⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5190 u14 14),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2270 108),(R Z6907 u74 74),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3052,Z7503,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z550 91),(R Z4188 u14 14),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1494 u85 85),Z5538,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2433,(R (R (R Z7049 u52 52) u74 74) u116 116),Z2433,Z2433⟩,⟨Z3233,(R (R Z7609 u85 85) u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u1 Z849 1),Z4512,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1628,Z5871,Z1628,Z1628⟩,⟨(R u37 Z2716 37),(R Z7185 u74 74),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3372,(R Z7747 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z1102,Z4728,Z1102,Z1102⟩,⟨Z2064,(R Z6411 u85 85),Z2064,Z2064⟩,⟨Z2873,(R Z7285 u74 74),Z2873,Z2873⟩,Z3594⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u36 36),Z3859,(R (R (R u4 Z166 4) u8 8) u36 36),(R (R (R u4 Z166 4) u8 8) u36 36)⟩,⟨Z1355,(R Z5315 u86 86),Z1355,Z1355⟩,⟨(R u101 Z2307 101),(R (R Z6955 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3118 57),(R Z7531 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z644,(R Z4287 u48 48),Z644,Z644⟩,⟨(R Z1521 u14 14),(R Z5637 u48 48),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u121 Z2529 121),(R Z7096 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3266,Z7643,Z3266,Z3266⟩⟩,⟨⟨Z924,(R Z4568 u36 36),Z924,Z924⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6152,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2771,(R (R Z7217 u74 74) u85 85),Z2771,Z2771⟩,⟨Z3417,(R (R (R Z7772 u52 52) u104 104) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z1150,(R Z4962 u86 86),Z1150,Z1150⟩,⟨Z2135,Z6514,Z2135,Z2135⟩,⟨(R u57 Z2923 57),Z7333,(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1194,(R (R Z5090 u14 14) u86 86),Z1194,Z1194⟩,⟨(R u108 Z2197 108),(R (R Z6586 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2948 57),Z7368,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u72 Z336 72),(R Z3934 u36 36),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1394,(R Z5432 u86 86),Z1394,Z1394⟩,⟨Z2367,(R Z6993 u104 104),Z2367,Z2367⟩,⟨Z3179,(R Z7568 u85 85),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z727 16),(R Z4355 u86 86),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u27 Z1558 27),Z5748,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2586,Z7139,Z2586,Z2586⟩,⟨Z3300,(R (R Z7683 u52 52) u116 116),Z3300,Z3300⟩⟩,⟨⟨(R u91 Z982 91),(R Z4657 u48 48),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1814,(R (R (R Z6217 u52 52) u74 74) u116 116),Z1814,Z1814⟩,⟨Z2815,(R Z7246 u74 74),Z2815,Z2815⟩,⟨Z3512,(R Z7809 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3763,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1225 u8 8),(R Z5134 u14 14),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2258 108),Z6667,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2980 121),(R (R Z7394 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z463,(R (R Z4132 u14 14) u86 86),Z463,Z463⟩,⟨(R u91 Z1426 91),(R (R Z5488 u48 48) u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2407 u39 39) u48 48),(R (R Z7023 u52 52) u116 116),(R (R Z2407 u39 39) u48 48),(R (R Z2407 u39 39) u48 48)⟩,⟨Z3202,(R Z7594 u85 85),Z3202,Z3202⟩⟩,⟨⟨(R Z772 u80 80),(R Z4444 u48 48),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1596 91),Z5813,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2641 u116 116),Z7166,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3322,(R (R Z7729 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z1044,Z4684,Z1044,Z1044⟩,⟨(R (R u101 Z1904 101) u102 102),Z6356,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2854,(R (R Z7266 u74 74) u104 104),Z2854,Z2854⟩,⟨Z3568,(R (R Z7843 u52 52) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3824,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5215 u48 48) u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2274 108),(R Z6912 u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7512,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),(R Z4227 u48 48),(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨(R Z1499 u85 85),Z5583,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2467 108),Z7054,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3245,(R (R (R Z7619 u52 52) u85 85) u116 116),Z3245,Z3245⟩⟩,⟨⟨(R Z878 u85 85),(R Z4526 u48 48),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1647,(R (R Z6086 u52 52) u116 116),Z1647,Z1647⟩,⟨(R u101 Z2734 101),(R Z7204 u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3378,Z7757,Z3378,Z3378⟩⟩,⟨⟨Z1106,(R Z4909 u14 14),Z1106,Z1106⟩,⟨(R u57 Z2083 57),(R Z6430 u85 85),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R Z2881 u52 52),(R Z7291 u74 74),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3601⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3866,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1377 27),(R Z5323 u86 86),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),(R (R Z6963 u85 85) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),(R Z7540 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z665,Z4297,Z665,Z665⟩,⟨Z1529,Z5659,Z1529,Z1529⟩,⟨Z2547,(R Z7104 u85 85),Z2547,Z2547⟩,⟨Z3273,Z7649,Z3273,Z3273⟩⟩,⟨⟨(R Z931 u86 86),(R Z4580 u36 36),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6170 u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2778 u38 38),(R (R Z7222 u74 74) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3445,(R (R Z7783 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z1160,(R Z5038 u48 48),Z1160,Z1160⟩,⟨(R Z2139 u44 44),(R (R Z6553 u52 52) u116 116),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2930 121),Z7342,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1167,(R Z5067 u14 14),Z1167,Z1167⟩,⟨(R u108 Z2145 108),Z6560,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2935 121),Z7353,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨(R u91 Z1382 91),(R Z5366 u48 48),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,Z6972,Z2329,Z2329⟩,⟨(R u121 Z3149 121),(R Z7545 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z705,Z4312,Z705,Z705⟩,⟨Z1538,(R Z5692 u48 48),Z1538,Z1538⟩,⟨Z2560,Z7119,Z2560,Z2560⟩,⟨(R Z3285 u48 48),Z7659,(R Z3285 u48 48),(R Z3285 u48 48)⟩⟩,⟨⟨Z936,(R Z4596 u48 48),Z936,Z936⟩,⟨(R Z1737 u38 38),(R (R Z6184 u74 74) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2790,(R Z7229 u74 74),Z2790,Z2790⟩,⟨Z3470,Z7790,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1201,(R (R Z5099 u14 14) u86 86),Z1201,Z1201⟩,⟨Z2207,(R (R (R Z6613 u52 52) u104 104) u116 116),Z2207,Z2207⟩,⟨(R u57 Z2953 57),(R Z7374 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R Z4084 u36 36),(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u27 Z1399 27),(R (R Z5447 u48 48) u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2377 u102 102),(R Z7001 u104 104),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3187,(R Z7577 u85 85),Z3187,Z3187⟩⟩,⟨⟨(R u16 Z733 16),Z4380,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1566 27),(R Z5760 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2591 u116 116),(R Z7147 u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3306,Z7695,Z3306,Z3306⟩⟩,⟨⟨(R u4 Z1001 4),(R Z4664 u48 48),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u37 Z1882 37),(R Z6229 u74 74),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2827 u39 39),(R (R (R Z7253 u52 52) u74 74) u116 116),(R Z2827 u39 39),(R Z2827 u39 39)⟩,⟨Z3525,(R (R (R Z7814 u52 52) u104 104) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1236,(R Z5147 u14 14),Z1236,Z1236⟩,⟨(R u108 Z2263 108),(R (R Z6692 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7493 u85 85) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4152 u14 14) u36 36),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1446,(R Z5503 u86 86),Z1446,Z1446⟩,⟨Z2421,(R (R Z7032 u52 52) u116 116),Z2421,Z2421⟩,⟨Z3207,(R Z7600 u85 85),Z3207,Z3207⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4468,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u16 Z1616 16),(R Z5848 u48 48),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2700,(R Z7176 u74 74),Z2700,Z2700⟩,⟨Z3341,Z7739,Z3341,Z3341⟩⟩,⟨⟨Z1068,Z4704,Z1068,Z1068⟩,⟨(R u101 Z1999 101),Z6378,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2859,(R (R Z7271 u74 74) u104 104),Z2859,Z2859⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3835,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1324,(R Z5261 u48 48),Z1324,Z1324⟩,⟨(R u37 Z2284 37),Z6923,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3105,Z7522,Z3105,Z3105⟩⟩,⟨⟨Z618,Z4260,Z618,Z618⟩,⟨Z1505,Z5602,Z1505,Z1505⟩,⟨(R u57 Z2493 57),(R (R Z7064 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3258,(R (R (R Z7627 u52 52) u85 85) u116 116),Z3258,Z3258⟩⟩,⟨⟨Z898,Z4540,Z898,Z898⟩,⟨(R Z1656 u80 80),Z6107,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2755,(R Z7210 u74 74),Z2755,Z2755⟩,⟨Z3386,(R (R Z7763 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z1111,(R Z4937 u86 86),Z1111,Z1111⟩,⟨(R u121 Z2106 121),(R (R Z6477 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2900,(R (R Z7316 u52 52) u116 116),Z2900,Z2900⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1173,(R Z5074 u14 14),Z1173,Z1173⟩,⟨(R u108 Z2157 108),(R Z6571 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2941 121),Z7359,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3882,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u91 Z1387 91),Z5393,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2353 u14 14) u38 38) u48 48),Z6980,(R (R (R Z2353 u14 14) u38 38) u48 48),(R (R (R Z2353 u14 14) u38 38) u48 48)⟩,⟨Z3160,(R (R Z7557 u52 52) u116 116),Z3160,Z3160⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4324 u86 86),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1547 u86 86),(R Z5716 u36 36),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2565 u52 52),Z7128,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3292,(R Z7665 u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u27 Z954 27),Z4616,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1763 u102 102),(R Z6192 u74 74),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R (R Z7234 u52 52) u74 74) u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3489,Z7794,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3747,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1208,(R Z5116 u14 14),Z1208,Z1208⟩,⟨(R u108 Z2251 108),(R Z6622 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2973 121),(R (R Z7384 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4108,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1403 27),(R (R Z5457 u48 48) u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2382,Z7007,Z2382,Z2382⟩,⟨Z3194,(R (R (R Z7584 u52 52) u85 85) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z744,Z4408,Z744,Z744⟩,⟨(R u91 Z1580 91),(R (R Z5772 u36 36) u48 48),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2615 u52 52),Z7158,(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3311,Z7703,Z3311,Z3311⟩⟩,⟨⟨Z1016,(R Z4668 u48 48),Z1016,Z1016⟩,⟨(R u101 Z1895 101),(R Z6242 u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2833,(R (R Z7257 u74 74) u104 104),Z2833,Z2833⟩,⟨Z3545,(R (R Z7833 u52 52) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u72 Z1246 72),(R (R Z5176 u14 14) u48 48),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2267 108),Z6891,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7499 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4176 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1469,(R Z5507 u86 86),Z1469,Z1469⟩,⟨Z2430,(R Z7042 u74 74),Z2430,Z2430⟩,⟨Z3211,(R (R Z7606 u85 85) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z830,Z4500,Z830,Z830⟩,⟨(R u16 Z1622 16),(R Z5852 u48 48),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u37 Z2710 37),(R (R Z7180 u74 74) u104 104),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3355,(R (R (R Z7744 u52 52) u104 104) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z1099,Z4716,Z1099,Z1099⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R Z6388 u52 52) u116 116),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2867,(R Z7282 u74 74),Z2867,Z2867⟩,Z3589⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3841,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨Z1331,Z5309,Z1331,Z1331⟩,⟨(R u37 Z2294 37),Z6949,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3112 57),(R (R Z7527 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z640 u14 14),(R Z4276 u36 36),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1513,(R Z5616 u36 36),Z1513,Z1513⟩,⟨(R u121 Z2516 121),Z7085,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,Z7634,Z3263,Z3263⟩⟩,⟨⟨Z908,(R Z4556 u36 36),Z908,Z908⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6128,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2764,(R Z7214 u74 74),Z2764,Z2764⟩,⟨Z3412,Z7768,Z3412,Z3412⟩⟩,⟨⟨Z1115,(R Z4954 u86 86),Z1115,Z1115⟩,⟨Z2122,Z6497,Z2122,Z2122⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7327 u85 85),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1183,(R Z5087 u14 14),Z1183,Z1183⟩,⟨Z2181,Z6580,Z2181,Z2181⟩,⟨(R u121 Z2945 121),Z7364,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3886,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u91 Z1391 91),Z5404,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2359,(R (R Z6988 u52 52) u116 116),Z2359,Z2359⟩,⟨Z3174,(R (R Z7563 u52 52) u116 116),Z3174,Z3174⟩⟩,⟨⟨Z724,(R (R Z4344 u48 48) u86 86),Z724,Z724⟩,⟨(R Z1551 u86 86),(R Z5736 u48 48),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2577,Z7134,Z2577,Z2577⟩,⟨Z3297,(R (R Z7678 u52 52) u116 116),Z3297,Z3297⟩⟩,⟨⟨(R u91 Z977 91),Z4644,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1801,(R (R Z6203 u74 74) u104 104),Z1801,Z1801⟩,⟨Z2810,(R Z7239 u74 74),Z2810,Z2810⟩,⟨Z3508,(R Z7806 u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1216,(R Z5127 u14 14),Z1216,Z1216⟩,⟨(R u108 Z2255 108),(R (R Z6658 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2977 121),Z7390,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4128 u14 14),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1423 91),(R Z5463 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2404 u39 39) u48 48),(R Z7013 u104 104),(R (R Z2404 u39 39) u48 48),(R (R Z2404 u39 39) u48 48)⟩,⟨Z3199,(R Z7591 u85 85),Z3199,Z3199⟩⟩,⟨⟨Z768,Z4428,Z768,Z768⟩,⟨(R u91 Z1590 91),(R Z5785 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2633,(R (R Z7163 u52 52) u116 116),Z2633,Z2633⟩,⟨Z3317,(R (R Z7723 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R (R Z1038 u68 68) u116 116),(R Z4672 u48 48),(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u101 Z1901 101),(R (R Z6278 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2843,(R Z7262 u74 74),Z2843,Z2843⟩,⟨Z3563,(R (R Z7838 u52 52) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3816,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5210 u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2271 108),(R Z6908 u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7504 u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z554 91),Z4192,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1495 u85 85),(R Z5550 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2434,(R Z7050 u74 74),Z2434,Z2434⟩,⟨Z3234,(R (R Z7610 u85 85) u104 104),Z3234,Z3234⟩⟩,⟨⟨Z852,(R Z4516 u36 36),Z852,Z852⟩,⟨Z1634,Z5872,Z1634,Z1634⟩,⟨(R u37 Z2720 37),(R Z7186 u74 74),(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3373,Z7754,Z3373,Z3373⟩⟩,⟨⟨Z1103,Z4732,Z1103,Z1103⟩,⟨(R u57 Z2067 57),(R Z6425 u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2874,(R (R (R Z7287 u52 52) u74 74) u116 116),Z2874,Z2874⟩,Z3596⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u36 36),Z3861,(R (R (R u4 Z167 4) u8 8) u36 36),(R (R (R u4 Z167 4) u8 8) u36 36)⟩,⟨(R Z1356 u74 74),(R Z5316 u86 86),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2310 101),Z6957,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3124 57),Z7533,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z647,(R Z4288 u48 48),Z647,Z647⟩,⟨(R Z1524 u14 14),Z5640,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u121 Z2532 121),(R Z7097 u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3268,(R Z7644 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z925,(R Z4572 u36 36),Z925,Z925⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6154 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2774 u38 38),(R (R Z7218 u74 74) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3420,(R Z7773 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z1151,Z4979,Z1151,Z1151⟩,⟨Z2136,Z6536,Z2136,Z2136⟩,⟨(R u57 Z2924 57),(R Z7335 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1195 u85 85),(R (R Z5091 u14 14) u86 86),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2198 108),(R (R Z6587 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2949 57),Z7369,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z352,(R Z4052 u14 14),Z352,Z352⟩,⟨(R u27 Z1395 27),(R (R Z5436 u48 48) u86 86),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2368,Z6996,Z2368,Z2368⟩,⟨Z3180,(R Z7569 u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z728 16),(R Z4356 u86 86),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1559 27),Z5749,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2587,(R (R Z7141 u52 52) u116 116),Z2587,Z2587⟩,⟨Z3301,(R (R Z7684 u52 52) u116 116),Z3301,Z3301⟩⟩,⟨⟨Z985,(R Z4658 u48 48),Z985,Z985⟩,⟨Z1815,(R (R (R Z6219 u52 52) u74 74) u116 116),Z1815,Z1815⟩,⟨Z2817,(R Z7248 u74 74),Z2817,Z2817⟩,⟨Z3517,(R Z7810 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3775,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1227 u8 8),(R Z5135 u14 14),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2259 108),Z6672,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2981 121),(R Z7489 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z475,(R Z4140 u14 14),Z475,Z475⟩,⟨(R u91 Z1427 91),(R (R Z5490 u48 48) u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2412,(R (R Z7027 u52 52) u116 116),Z2412,Z2412⟩,⟨Z3203,(R Z7595 u85 85),Z3203,Z3203⟩⟩,⟨⟨(R Z773 u80 80),Z4448,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1597 91),(R Z5819 u48 48),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2642 u116 116),(R (R Z7167 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3325,Z7735,Z3325,Z3325⟩⟩,⟨⟨Z1063,Z4688,Z1063,Z1063⟩,⟨(R u101 Z1995 101),Z6357,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2855,(R (R Z7267 u74 74) u104 104),Z2855,Z2855⟩,⟨Z3569,(R (R Z7844 u52 52) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5221 u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2275 108),(R (R (R Z6913 u52 52) u74 74) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3090 108),Z7513,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 (R u4 Z576 4) 16),(R Z4228 u48 48),(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨Z1500,Z5587,Z1500,Z1500⟩,⟨(R u108 Z2473 108),(R Z7055 u85 85),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3246,(R Z7622 u85 85),Z3246,Z3246⟩⟩,⟨⟨Z883,(R Z4527 u48 48),Z883,Z883⟩,⟨Z1650,(R (R Z6088 u52 52) u116 116),Z1650,Z1650⟩,⟨(R u101 Z2738 101),(R Z7205 u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3380,Z7758,Z3380,Z3380⟩⟩,⟨⟨Z1107,(R Z4910 u14 14),Z1107,Z1107⟩,⟨(R u121 Z2093 121),(R (R (R Z6434 u52 52) u85 85) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2884 u52 52),(R Z7292 u74 74),(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3602⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3868,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1378 91),(R Z5345 u48 48),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),(R Z6966 u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),(R Z7541 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z666,Z4299,Z666,Z666⟩,⟨Z1530,Z5661,Z1530,Z1530⟩,⟨Z2548,(R Z7110 u104 104),Z2548,Z2548⟩,⟨Z3275,Z7650,Z3275,Z3275⟩⟩,⟨⟨(R Z932 u86 86),(R Z4584 u36 36),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1712,(R Z6172 u74 74),Z1712,Z1712⟩,⟨(R Z2779 u38 38),(R (R (R (R Z7223 u52 52) u74 74) u85 85) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3446,Z7785,Z3446,Z3446⟩⟩,⟨⟨Z1161,(R Z5041 u48 48),Z1161,Z1161⟩,⟨(R Z2140 u44 44),(R (R Z6554 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2931 121),Z7343,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29845 ok29845)
