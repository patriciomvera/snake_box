import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s27738 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539315) (lf 57349) (lf 57349)) (node (lf 16040452263) (lf 1008898685977034780) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 14765416540) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8121131093)) (node (node (lf 17985282052) (lf 878307491057238046) (lf 17985282052) (lf 17985282052)) (node (lf 3825639449) (lf 1080980469405351966) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862815) (lf 129751499767816) (lf 140202833862815) (lf 140202833862815)) (lf 114852675792886373586534460)) (node (node (lf 466969) (lf 1035935129564659776) (lf 466969) (lf 466969)) (node (lf 9298023808193998979228) (lf 1144030865128407124) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076843046387410583718) (lf 108861986488346) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141303956250849)) (node (node (lf 6778429481) (lf 95669055520814) (lf 6778429481) (lf 6778429481)) (node (lf 15570903238) (lf 1117024664285020260) (lf 15570903238) (lf 15570903238)) (node (lf 9298240007368016167116) (lf 15570108496) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391803))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 132504104607919) (lf 1008901984511967260) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107586587) (lf 108863664291910) (lf 6107586587) (lf 6107586587)) (lf 9298276040562678857908)) (node (node (lf 113261375783046) (lf 1026927928699289640) (lf 113261375783046) (lf 113261375783046)) (node (lf 9150449853405299277976) (lf 7084387486198430908456) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140752589668572) (lf 8560289124092278980616) (lf 140752589668572) (lf 140752589668572)) (lf 139104127525053)) (node (node (lf 981886983952629915) (lf 131955624009812) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 9150422825756193669166) (lf 12819325087) (lf 12819325087)) (node (lf 136904835915977) (lf 1071941381092147226) (lf 136904835915977) (lf 136904835915977)) (lf 3178761)) (node (node (lf 11745419399) (lf 123158188392512) (lf 11745419399) (lf 11745419399)) (node (lf 1695939) (lf 990890333439754248) (lf 1695939) (lf 1695939)) (node (lf 140203907735787) (lf 140753327095916) (lf 140203907735787) (lf 140203907735787)) (lf 3260747))) (node (node (node (lf 10134560903) (lf 116561319952468) (lf 10134560903) (lf 10134560903)) (node (lf 434227) (lf 1117002669220626460) (lf 434227) (lf 434227)) (node (lf 1567320846287716380) (lf 1112516666208354398) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 1153058410315284664)) (node (node (lf 12147990675) (lf 136352529481848) (lf 12147990675) (lf 12147990675)) (node (lf 68723839311931) (lf 1080980470076440616) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693667) (lf 108861046964236) (lf 7315693667) (lf 7315693667)) (lf 141304358887647)) (node (node (lf 14832345243) (lf 131956831969382) (lf 14832345243) (lf 14832345243)) (node (lf 96718788228421268288241712) (lf 1008923977160769600) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9150666052578913616040) (lf 8117459201921619902512) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178785)) (node (node (lf 101716705222793) (lf 138553498665084) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449731143) (lf 1062926485121556492) (lf 7449731143) (lf 7449731143)) (node (lf 141303419363565) (lf 1044956066809086032) (lf 141303419363565) (lf 141303419363565)) (lf 3342685))) (node (node (node (lf 84122371432581) (lf 131954482806808) (lf 84122371432581) (lf 84122371432581)) (node (lf 1564857) (lf 1144046257217454108) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811278492) (lf 693629114774667272) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 16846250171)) (node (node (lf 1237015) (lf 1135014320561684532) (lf 1237015) (lf 1237015)) (node (lf 139100906021037) (lf 123158188621888) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731273252903) (lf 1062926485121794060) (lf 57731273252903) (lf 57731273252903)) (lf 1729453183866961984)) (node (node (lf 12819095707) (lf 94568470151196) (lf 12819095707) (lf 12819095707)) (node (lf 811075) (lf 1117015867118256212) (lf 811075) (lf 811075)) (node (lf 1126030764565946594) (lf 8117459208518689669180) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3326251)) (node (node (lf 130304007577741) (lf 9150422813661565763608) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 11812134960) (lf 14430134419) (lf 14430134419)) (lf 2056437) (lf 3309929)))) (node (node (node (node (lf 548871) (lf 3424633) (lf 548871) (lf 548871)) (node (lf 35737416622121) (lf 9150341751067296202780) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885333) (lf 15570722920) (lf 8120885333) (lf 8120885333)) (lf 8389566517)) (node (node (lf 95118293082253) (lf 1116999920575774750) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639529) (lf 1117024659587399710) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579599) (lf 8117459179931387346952) (lf 140202699579599) (lf 140202699579599)) (lf 139105067180253)) (node (node (lf 1269787) (lf 1144021520621748288) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 16107962540) (lf 8523358271) (lf 8523358271)) (node (lf 66527500755045) (lf 129752707727386) (lf 66527500755045) (lf 66527500755045)) (lf 9482770506747171700960)) (node (node (lf 160535408869380) (lf 15033794704) (lf 160535408869380) (lf 160535408869380)) (node (lf 15570903176) (lf 1144052859924365436) (lf 15570903176) (lf 15570903176)) (node (lf 9298226494919463764140) (lf 122060555403356) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3277117))) (node (node (node (lf 73733) (lf 3506559) (lf 73733) (lf 73733)) (node (lf 132503030833321) (lf 1008908581581832220) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846135515) (lf 1062958375723958342) (lf 16846135515) (lf 16846135515)) (lf 974935)) (node (node (lf 11879456909) (lf 1135014319756378152) (lf 11879456909) (lf 11879456909)) (node (lf 8254873627) (lf 1080966176425066536) (lf 8254873627) (lf 8254873627)) (node (lf 6913040483) (lf 84671790792716) (lf 6913040483) (lf 6913040483)) (lf 9445872513899808129212)) (node (node (lf 1946378253) (lf 125359359549540) (lf 1946378253) (lf 1946378253)) (node (lf 17114325151) (lf 1008923976355463220) (lf 17114325151) (lf 17114325151)) (node (lf 136904835899593) (lf 8707854079378573721626) (lf 136904835899593) (lf 136904835899593)) (lf 3326217)) (node (node (lf 1384489) (lf 125357748519012) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 1112473779751305228) (lf 1925315) (lf 1925315)) (node (lf 140203907735759) (lf 1062958370958999622) (lf 140203907735759) (lf 140203907735759)) (lf 3211601))) (node (node (node (lf 1368199) (lf 125357412974692) (lf 1368199) (lf 1368199)) (node (lf 1532083) (lf 1080981568782778396) (lf 1532083) (lf 1532083)) (node (lf 123709890977949) (lf 5682227753418909384712) (lf 123709890977949) (lf 123709890977949)) (lf 8523849851)) (node (node (lf 14295474329) (lf 109964250431534) (lf 14295474329) (lf 14295474329)) (node (lf 68723839311925) (lf 1080990365681238056) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852630117) (lf 127552744914956) (lf 7852630117) (lf 7852630117)) (lf 140203773386943)) (node (node (lf 12684861581) (lf 136355549569144) (lf 12684861581) (lf 12684861581)) (node (lf 106115557171377) (lf 131955624050772) (lf 106115557171377) (lf 106115557171377)) (node (lf 8255283307) (lf 1044931877553176624) (lf 8255283307) (lf 8255283307)) (lf 3293473)) (node (node (lf 828759099802173576) (lf 1144039659342381156) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1695943) (lf 1071955127001006092) (lf 1695943) (lf 1695943)) (node (lf 141303419363505) (lf 1062971565098647632) (lf 141303419363505) (lf 141303419363505)) (lf 3277151))) (node (node (node (lf 92919001391241) (lf 878294296783290396) (lf 92919001391241) (lf 92919001391241)) (node (lf 1564851) (lf 1008898686111252510) (lf 1564851) (lf 1564851)) (node (lf 69825364451415) (lf 7305703361494888349704) (lf 69825364451415) (lf 69825364451415)) (lf 70926889607277)) (node (node (lf 10268893319) (lf 123158390063162) (lf 10268893319) (lf 10268893319)) (node (lf 106115557073053) (lf 1144019870012129344) (lf 106115557073053) (lf 106115557073053)) (node (lf 108203214755541699262988326) (lf 8560280119092047478796) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141304359002305)) (node (node (lf 999903581552459926) (lf 1026906486611935260) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 1144046260975550548) (lf 1630279) (lf 1630279)) (node (lf 200119438647402) (lf 8781541995173441486908) (lf 200119438647402) (lf 200119438647402)) (lf 3244337)) (node (node (lf 129754184654988) (lf 1026943870544150552) (lf 129754184654988) (lf 129754184654988)) (node (lf 6241820755) (lf 891816092325429308) (lf 6241820755) (lf 6241820755)) (lf 2023651) (lf 3260781)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 1369129474381430824) (lf 109962706780188) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 189121772027928) (lf 15838666860) (lf 189121772027928) (lf 189121772027928)) (lf 16712114389)) (node (node (lf 918828891648401540) (lf 878297596123529256) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416622745) (lf 109962706878504) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 8781541966586139164680) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224719069)) (node (node (lf 50031738740763) (lf 125357748936804) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 131956697563236) (lf 4228243487) (lf 4228243487)) (node (lf 1621353597059760168) (lf 8117459189826991996954) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 9482770504547611443392)) (node (node (lf 6912548903) (lf 139649520631934) (lf 6912548903) (lf 6912548903)) (node (lf 745539) (lf 806229004821676040) (lf 745539) (lf 745539)) (node (lf 61030076833839) (lf 140752253354076) (lf 61030076833839) (lf 61030076833839)) (lf 3547567))) (node (node (node (lf 1155205) (lf 107212853870620) (lf 1155205) (lf 1155205)) (node (lf 106114751733905) (lf 7896071240443822080028) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967070875) (lf 122057803939920) (lf 14967070875) (lf 14967070875)) (lf 2023639)) (node (node (lf 1204243) (lf 107214867365946) (lf 1204243) (lf 1204243)) (node (lf 1126004373065261234) (lf 1080969474959999016) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15369789603) (lf 8707556834106585333772) (lf 15369789603) (lf 15369789603)) (lf 70927023726687)) (node (node (lf 51129237069837) (lf 136354475827320) (lf 51129237069837) (lf 51129237069837)) (node (lf 8657575999) (lf 1035951072080609338) (lf 8657575999) (lf 8657575999)) (node (lf 136905372803241) (lf 108863462883376) (lf 136905372803241) (lf 136905372803241)) (lf 3260685)) (node (node (lf 3288670217) (lf 139651399680126) (lf 3288670217) (lf 3288670217)) (node (lf 14832738445) (lf 16577036300) (lf 14832738445) (lf 14832738445)) (node (lf 140203773452463) (lf 8707854103567829532742) (lf 140203773452463) (lf 140203773452463)) (lf 3342673))) (node (node (node (lf 1188972292462395396) (lf 139651064135806) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11363716799950966136882) (lf 1135030261869674524) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 139103322218709) (lf 8190984947447971807240) (lf 139103322218709) (lf 139103322218709)) (lf 8523833403)) (node (node (lf 12147990661) (lf 1135014320159031342) (lf 12147990661) (lf 12147990661)) (node (lf 11658900736126696767516) (lf 864793394579767354) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1099008067021611234) (lf 891789697402585100) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 9445881518900173848766)) (node (node (lf 990895282651873420) (lf 1144050657881211000) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9445602264933595545776) (lf 1035953272043389028) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 909419) (lf 12617121852) (lf 909419) (lf 909419)) (lf 3227941)) (node (node (lf 7181131823) (lf 1008893188150378520) (lf 7181131823) (lf 7181131823)) (node (lf 22549241934) (lf 12013748250) (lf 22549241934) (lf 22549241934)) (node (lf 141303419314353) (lf 1153049056546455632) (lf 141303419314353) (lf 141303419314353)) (lf 3375461))) (node (node (node (lf 6198790635083801870468) (lf 954870333855924252) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1564823) (lf 131952939352094) (lf 1564823) (lf 1564823)) (node (lf 12913288357382577569822) (lf 8191201120230085984264) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 70926889361469)) (node (node (lf 10671546503) (lf 1135014320964337722) (lf 10671546503) (lf 10671546503)) (node (lf 139100905971885) (lf 16107765932) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108608643239) (lf 96767358402586) (lf 128108608643239) (lf 128108608643239)) (lf 141304358904001)) (node (node (lf 4362313753) (lf 109961767157790) (lf 4362313753) (lf 4362313753)) (node (lf 12027736546106338197510) (lf 1144037465016746070) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127639725) (lf 120959567364166) (lf 139104127639725) (lf 139104127639725)) (lf 3424565)) (node (node (lf 3288719399) (lf 1144046256949018648) (lf 3288719399) (lf 3288719399)) (node (lf 134155184283858) (lf 13288128563) (lf 134155184283858) (lf 134155184283858)) (lf 2056371) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 132503030849709) (lf 131952939335708) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241869907) (lf 15972884590) (lf 6241869907) (lf 6241869907)) (lf 16980549813)) (node (node (lf 11745353873) (lf 109964250382376) (lf 11745353873) (lf 11745353873)) (node (lf 16711688377) (lf 1144008874627416104) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 1062924286098538504) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224522429)) (node (node (lf 102815008792731) (lf 138551888470140) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575599) (lf 1144050656337707128) (lf 12953575599) (lf 12953575599)) (node (lf 128108608659625) (lf 9445624763136495632410) (lf 128108608659625) (lf 128108608659625)) (lf 3318163)) (node (node (lf 11342766215) (lf 123157785739322) (lf 11342766215) (lf 11342766215)) (node (lf 1695949) (lf 891811141637423112) (lf 1695949) (lf 1695949)) (node (lf 13503516619794991923246) (lf 140752387571806) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 102264245608506) (lf 4764803079) (lf 4764803079)) (node (lf 8855301943827497320616) (lf 9298023790048298139676) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1810525) (lf 1112516666074136668) (lf 1810525) (lf 1810525)) (lf 141303956283625)) (node (node (lf 14161240211) (lf 125357413204068) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 131954818482216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8634112179769926238370) (lf 8707655913298387664908) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 115457138711704186634616894)) (node (node (lf 6241624093) (lf 131956697751652) (lf 6241624093) (lf 6241624093)) (node (lf 8657575997) (lf 9150611983537613340730) (lf 8657575997) (lf 8657575997)) (node (lf 9150666052579048063144) (lf 127555160834096) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195163)) (node (node (lf 57727649128457) (lf 131955757809750) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465223) (lf 990890333708189708) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762365821102) (lf 8781713137456840015942) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3195229))) (node (node (node (lf 84122371432583) (lf 878307490654584856) (lf 84122371432583) (lf 84122371432583)) (node (lf 1098981675520925874) (lf 9371972895929856196636) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 139103053717661) (lf 9445363544462503018504) (lf 139103053717661) (lf 139103053717661)) (lf 16980598971)) (node (node (lf 954862087519273106) (lf 123158390014004) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 106115557187741) (lf 1035930180420157498) (lf 106115557187741) (lf 106115557187741)) (node (lf 134156258156770) (lf 8781541968785162420236) (lf 134156258156770) (lf 134156258156770)) (lf 70927023841345)) (node (node (lf 6375596059) (lf 123155504037912) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620096901296) (lf 1117019164847833190) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906726115) (lf 129754989428796) (lf 15906726115) (lf 15906726115)) (lf 3195179)) (node (node (lf 19999309882) (lf 7896017195049270280216) (lf 19999309882) (lf 19999309882)) (node (lf 22549241934) (lf 1071955127940530202) (lf 22549241934) (lf 22549241934)) (node (lf 1153054011597586608) (lf 8707908158857985982556) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3408231))) (node (node (node (lf 7379454317793767399558) (lf 131954482839580) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 2023575) (lf 1080962877219045406) (lf 2023575) (lf 2023575)) (node (lf 123710025195679) (lf 9127460872) (lf 123710025195679) (lf 123710025195679)) (lf 114852675792889672658419804)) (node (node (lf 1677910025) (lf 963877535526600768) (lf 1677910025) (lf 1677910025)) (node (lf 9298023808194401697964) (lf 963886880033259604) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143526599) (lf 7305757414586021543962) (lf 131407143526599) (lf 131407143526599)) (lf 141304224751809)) (node (node (lf 158333969612824) (lf 109962438246440) (lf 158333969612824) (lf 158333969612824)) (node (lf 7896134315035445444742) (lf 136355549806712) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091565) (lf 130855172161606) (lf 139104396091565) (lf 139104396091565)) (lf 3424567)) (node (node (lf 11142328850567662002214) (lf 774711505353768988) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 52232641470535) (lf 655411) (lf 52232641470535) (lf 52232641470535)) (lf 9224480056518695862450) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 16040583343) (lf 8412471988117571960860) (lf 16040583343) (lf 16040583343)) (node (lf 1108003719927611542) (lf 16577691740) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8121131061)) (node (node (lf 17985404941) (lf 109964250300446) (lf 17985404941) (lf 17985404941)) (node (lf 8120639541) (lf 1026943870946803742) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612375) (lf 130851011411976) (lf 140202699612375) (lf 140202699612375)) (lf 141304224768237)) (node (node (lf 10268893321) (lf 131954483134528) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 123159665016918) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266164902) (lf 10335420442) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141303956250817)) (node (node (lf 6778331141) (lf 102266125287482) (lf 6778331141) (lf 6778331141)) (node (lf 13490503816) (lf 1117024664419237990) (lf 13490503816) (lf 13490503816)) (node (lf 9298240007368016167084) (lf 15838576720) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3440955))) (node (node (node (lf 873787397950718084) (lf 3408255) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 132503030849681) (lf 1080959578549895196) (lf 132503030849681) (lf 132503030849681)) (node (lf 8255135771) (lf 990900781685899334) (lf 8255135771) (lf 8255135771)) (lf 991351)) (node (node (lf 113261375897744) (lf 1035935127954047016) (lf 113261375897744) (lf 113261375897744)) (node (lf 1531963) (lf 900822191330246696) (lf 1531963) (lf 1531963)) (node (lf 140752589668572) (lf 8707863076682223829000) (lf 140752589668572) (lf 140752589668572)) (lf 9445872513900345131228)) (node (node (lf 981886983818403986) (lf 123159665205334) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325179) (lf 131956429144110) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803301) (lf 1153006175592775706) (lf 136905372803301) (lf 136905372803301)) (lf 3211529)) (node (node (lf 15503581351) (lf 131954281414720) (lf 15503581351) (lf 15503581351)) (node (lf 1794255) (lf 1062947927477813256) (lf 1794255) (lf 1794255)) (node (lf 132507192090799) (lf 990900775847329862) (lf 132507192090799) (lf 132507192090799)) (lf 3293515))) (node (node (node (lf 11208302727) (lf 117660831580246) (lf 11208302727) (lf 11208302727)) (node (lf 483379) (lf 8412670146501176623132) (lf 483379) (lf 483379)) (node (lf 12839492372788973043740) (lf 1071978769118249054) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1121531563521933496)) (node (node (lf 14295474323) (lf 138551552737404) (lf 14295474323) (lf 14295474323)) (node (lf 33539064504349) (lf 1008923975550156840) (lf 33539064504349) (lf 33539064504349)) (node (lf 64328745951333) (lf 9395896332) (lf 64328745951333) (lf 64328745951333)) (lf 141304358887615)) (node (node (lf 103914386186381) (lf 1117019164512288870) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421873) (lf 131956429291584) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925227) (lf 8191246178216592326704) (lf 1925227) (lf 1925227)) (lf 3211553)) (node (node (lf 128105521225897) (lf 139653010292862) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449862223) (lf 1062947927746248716) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107185) (lf 1062970465587003472) (lf 132507192107185) (lf 132507192107185)) (lf 3162463))) (node (node (node (lf 110510650499205) (lf 1116999920173121560) (lf 110510650499205) (lf 110510650499205)) (node (lf 1515687) (lf 9298275991627431346204) (lf 1515687) (lf 1515687)) (node (lf 9298154428528259072156) (lf 8559982879317617229832) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16846119099)) (node (node (lf 2080579607) (lf 1144021519816441908) (lf 2080579607) (lf 2080579607)) (node (lf 106115557138605) (lf 131954281644096) (lf 106115557138605) (lf 106115557138605)) (node (lf 61029808365639) (lf 1071933684510752780) (lf 61029808365639) (lf 61029808365639)) (lf 141304359002361)) (node (node (lf 14966579355) (lf 864776900026302492) (lf 14966579355) (lf 14966579355)) (node (lf 1630403) (lf 1080990368634028116) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 8191246184813662093372) (lf 1941613) (lf 1941613)) (lf 3440943)) (node (node (lf 130304812884109) (lf 123158725328920) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569875) (lf 16577331248) (lf 14698569875) (lf 14698569875)) (lf 2007267) (lf 3178861)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 1369129474381430824) (lf 783720903631814684) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5839167513) (lf 16577790056) (lf 5839167513) (lf 5839167513)) (lf 7852564533)) (node (node (lf 112711552868493) (lf 1135014319085289502) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639513) (lf 1135039058096914462) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579551) (lf 8191246156226359771144) (lf 140202699579551) (lf 140202699579551)) (lf 139105067180221)) (node (node (lf 32437673631771) (lf 116561655914580) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 138553498894460) (lf 4228341807) (lf 4228341807)) (node (lf 57731273498665) (lf 130852219371546) (lf 57731273498665) (lf 57731273498665)) (lf 9482770506747171700928)) (node (node (lf 160535408967684) (lf 16107536528) (lf 160535408967684) (lf 160535408967684)) (node (lf 647235) (lf 630578718045208584) (lf 647235) (lf 647235)) (node (lf 9298240007367613317292) (lf 127558113624156) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3309885))) (node (node (node (lf 106501) (lf 3309953) (lf 106501) (lf 106501)) (node (lf 106114751766673) (lf 8412553052910864777244) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853147) (lf 1071965574978715718) (lf 14832853147) (lf 14832853147)) (lf 2040055)) (node (node (lf 11879456905) (lf 1144021519011135528) (lf 11879456905) (lf 11879456905)) (node (lf 94905178124558541550665754) (lf 9150422822457658785832) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7181475939) (lf 7305604284502109274124) (lf 7181475939) (lf 7181475939)) (lf 9335178535360133824700)) (node (node (lf 4093878299) (lf 126458871177318) (lf 4093878299) (lf 4093878299)) (node (lf 1581121) (lf 1080969476167958586) (lf 1581121) (lf 1581121)) (node (lf 136904835899561) (lf 9445723842328297963546) (lf 136904835899561) (lf 136904835899561)) (lf 3178765)) (node (node (lf 3288670247) (lf 16107765904) (lf 3288670247) (lf 3288670247)) (node (lf 1925339) (lf 9395658764) (lf 1925339) (lf 1925339)) (node (lf 140203907735727) (lf 1071965570347958342) (lf 140203907735727) (lf 140203907735727)) (lf 3244369))) (node (node (node (lf 1630343) (lf 16107724944) (lf 1630343) (lf 1630343)) (node (lf 1466531) (lf 1035951070067343388) (lf 1466531) (lf 1466531)) (node (lf 139103053766869) (lf 6493884492663606050824) (lf 139103053766869) (lf 139103053766869)) (lf 8389615723)) (node (node (lf 12147957893) (lf 1035935128356700206) (lf 12147957893) (lf 12147957893)) (node (lf 68723839311901) (lf 1117024660258488360) (lf 68723839311901) (lf 68723839311901)) (node (lf 13134604257418583777378) (lf 129751768203276) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 9445881521099734106334)) (node (node (lf 14832345229) (lf 138554572824700) (lf 14832345229) (lf 14832345229)) (node (lf 141300197728433) (lf 123159665246294) (lf 141300197728433) (lf 141300197728433)) (node (lf 893035) (lf 8560280138883256778800) (lf 893035) (lf 893035)) (lf 3326241)) (node (node (lf 1044936280432255142) (lf 136355549151352) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 16040845519) (lf 1071933685114978316) (lf 16040845519) (lf 16040845519)) (node (lf 141303419347177) (lf 1071978764487606352) (lf 141303419347177) (lf 141303419347177)) (lf 3318163))) (node (node (node (lf 110511187435657) (lf 107213927710748) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466535) (lf 864785697058848798) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 8560081958509419560968) (lf 69825364418591) (lf 69825364418591)) (lf 68727732019293)) (node (node (lf 14429659287) (lf 1035935129162006586) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472877) (lf 116561655726164) (lf 139101174472877) (lf 139101174472877)) (node (lf 108203214782563297027211302) (lf 8560289126291302236172) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 141304358969569)) (node (node (lf 2080612377) (lf 131951865495580) (lf 2080612377) (lf 2080612377)) (node (lf 56630687948871) (lf 1026943874704900182) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639378441399517284) (lf 9445624781828193304636) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3309873)) (node (node (lf 1062952877965025420) (lf 1035951069798907928) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7852499029) (lf 990895284127760444) (lf 7852499029) (lf 7852499029)) (lf 2023603) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 167130062790696) (lf 954857689472204828) (lf 167130062790696) (lf 167130062790696)) (node (lf 189124053745688) (lf 16577822828) (lf 189124053745688) (lf 189124053745688)) (lf 16712114357)) (node (node (lf 918828892453732493) (lf 878300894658461736) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622837) (lf 954857690277511208) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194654) (lf 9445624753240890982408) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224719037)) (node (node (lf 10404368998033204142098) (lf 126457260564582) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523341871) (lf 1117018063457157220) (lf 8523341871) (lf 8523341871)) (node (lf 1621361843598295080) (lf 8191246166121964421146) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 9482761497348356702400)) (node (node (lf 6912598055) (lf 109962840899630) (lf 6912598055) (lf 6912598055)) (node (lf 876611) (lf 9127223304) (lf 876611) (lf 876611)) (node (lf 69826438291535) (lf 127558247841886) (lf 69826438291535) (lf 69826438291535)) (lf 3162439))) (node (node (node (lf 1105927) (lf 107213659177000) (lf 1105927) (lf 1105927)) (node (lf 132504104607913) (lf 8486367050803601473564) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569883) (lf 135804584968272) (lf 14698569883) (lf 14698569883)) (lf 2039929)) (node (node (lf 1237139) (lf 107215270019136) (lf 1237139) (lf 1237139)) (node (lf 9224227824150620029082) (lf 963880282695057448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772475619) (lf 8781343810401557757964) (lf 15772475619) (lf 15772475619)) (lf 69827243663455)) (node (node (lf 51131384569883) (lf 138553499082876) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222010417) (lf 131956429242426) (lf 35738222010417) (lf 35738222010417)) (node (lf 132506789159081) (lf 11811815472) (lf 132506789159081) (lf 132506789159081)) (lf 3293453)) (node (node (lf 7046832169) (lf 123159530569812) (lf 7046832169) (lf 7046832169)) (node (lf 15906480269) (lf 891811141905858572) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762366017742) (lf 8707863110767084290118) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3227993))) (node (node (node (lf 9740061028098481635332) (lf 878287699444989976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12685090997) (lf 1144037461124431900) (lf 12685090997) (lf 12685090997)) (node (lf 123709890928797) (lf 8559919828922833928200) (lf 123709890928797) (lf 123709890928797)) (lf 17114833147)) (node (node (lf 14295670941) (lf 1144021519413788718) (lf 14295670941) (lf 14295670941)) (node (lf 11658900736126696718364) (lf 109963646435386) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1099008067021611234) (lf 8117459182130410602508) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 9408965512754617893054)) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 131956697792612) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876643) (lf 120958896275516) (lf 876643) (lf 876643)) (lf 3309861)) (node (node (lf 19998916654) (lf 1008898685708599320) (lf 19998916654) (lf 19998916654)) (node (lf 22549241934) (lf 16577151002) (lf 22549241934) (lf 22549241934)) (node (lf 1085498367919587504) (lf 1071986461069115472) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3457381))) (node (node (node (lf 7379382255801213173892) (lf 963877533110681628) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2023615) (lf 1144008873956327454) (lf 2023615) (lf 2023615)) (node (lf 12913288357382309134366) (lf 8560136001704948105224) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 68727329366109)) (node (node (lf 14429708439) (lf 1144021520219095098) (lf 14429708439) (lf 14429708439)) (node (lf 139100905971869) (lf 136352865026168) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407277777095) (lf 7305703371390492999706) (lf 131407277777095) (lf 131407277777095)) (lf 141304358772929)) (node (node (lf 1297071879068287000) (lf 123155906691102) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12027736550504384708614) (lf 131956697989220) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091621) (lf 122059079008326) (lf 139104396091621) (lf 139104396091621)) (lf 3522869)) (node (node (lf 4228259887) (lf 1008893188418813980) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 13289021510) (lf 1761367) (lf 1761367)) (lf 1859795) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 106114751783081) (lf 1116987276057837596) (lf 106114751783081) (lf 106114751783081)) (node (lf 6241869851) (lf 16577839214) (lf 6241869851) (lf 6241869851)) (lf 16443547861)) (node (node (lf 13892837521) (lf 954870334661230632) (lf 13892837521) (lf 13892837521)) (node (lf 12416524441) (lf 6862972514117985091624) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490653) (lf 1071931485487497224) (lf 141302345490653) (lf 141302345490653)) (lf 139104664527069)) (node (node (lf 120407194837147) (lf 139651400097918) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575583) (lf 1144052855360962684) (lf 12953575583) (lf 12953575583)) (node (lf 136905372803303) (lf 990876586591518746) (lf 136905372803303) (lf 136905372803303)) (lf 3416479)) (node (node (lf 15503532199) (lf 131953878761530) (lf 15503532199) (lf 15503532199)) (node (lf 1679555) (lf 1112497968739041288) (lf 1679555) (lf 1679555)) (node (lf 13503584176538449985582) (lf 129757942218856) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3162443))) (node (node (node (lf 4764917767) (lf 107214867136570) (lf 4764917767) (lf 4764917767)) (node (lf 8855234388183685070992) (lf 123158725361692) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 68725718556701) (lf 1062970470351863900) (lf 68725718556701) (lf 68725718556701)) (lf 141303956185273)) (node (node (lf 10537345171) (lf 126456924831846) (lf 10537345171) (lf 10537345171)) (node (lf 1548349) (lf 1117002670025932840) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 103363488743436) (lf 1876069) (lf 1876069)) (lf 115457138711701987074490430)) (node (node (lf 51131384569869) (lf 1117018065000661092) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543153) (lf 9150620990736868098106) (lf 4362543153) (lf 4362543153)) (node (lf 8855486620552901755048) (lf 129754184122416) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277083)) (node (node (lf 97318121824393) (lf 125359359131748) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376005711) (lf 999897532962947084) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762097385646) (lf 9445795924111591833670) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3244381))) (node (node (node (lf 110510650499207) (lf 109964250251288) (lf 110510650499207) (lf 110510650499207)) (node (lf 516135) (lf 9150620974244193681436) (lf 516135) (lf 516135)) (node (lf 9298167940976811344076) (lf 6936669400828223897608) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17114816747)) (node (node (lf 954862087250788484) (lf 1035935128759353396) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 103916399665325) (lf 131953878990906) (lf 103916399665325) (lf 103916399665325)) (node (lf 134156258181349) (lf 9445624755439914237964) (lf 134156258181349) (lf 134156258181349)) (lf 70927023808577)) (node (node (lf 6375596055) (lf 1026904287588679704) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 136355549610104) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 130854501072956) (lf 16846266603) (lf 16846266603)) (lf 3244331)) (node (node (lf 163834346553390) (lf 900822190256504856) (lf 163834346553390) (lf 163834346553390)) (node (lf 2752593) (lf 1112519960179884058) (lf 2752593) (lf 2752593)) (lf 1007715) (lf 3457383))) (node (node (node (lf 7379454317793767399556) (lf 1116999920441557020) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 9076653869361316282518) (lf 1008908581716049950) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862871) (lf 120955406614536) (lf 140202833862871) (lf 140202833862871)) (lf 114852675792889672658419772)) (node (node (lf 204823) (lf 123158187761728) (lf 204823) (lf 204823)) (node (lf 9298023808194401697948) (lf 123159530799188) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407143297191) (lf 8117414153830718210074) (lf 131407143297191) (lf 131407143297191)) (lf 141304224686305)) (node (node (lf 158333969596440) (lf 123156577779752) (lf 158333969596440) (lf 158333969596440)) (node (lf 8486430125394151096454) (lf 138554573062268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057627309) (lf 140750776959046) (lf 132507057627309) (lf 132507057627309)) (lf 3473719)) (node (node (lf 11879702695) (lf 6862945485923151052828) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631495) (lf 1466448) (lf 122609976631495) (lf 122609976631495)) (lf 2007157) (lf 3359091))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 1071961176731410598) (lf 8486258964412544385052) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1108007568553853078) (lf 14899634270) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389566565)) (node (node (lf 147336437276676) (lf 123158389833758) (lf 147336437276676) (lf 147336437276676)) (node (lf 4362543145) (lf 1035951070201561118) (lf 4362543145) (lf 4362543145)) (node (lf 122610245099679) (lf 140746616209416) (lf 122610245099679) (lf 122610245099679)) (lf 141304224768221)) (node (node (lf 12416393353) (lf 1116999922857476160) (lf 12416393353) (lf 12416393353)) (node (lf 4362592315) (lf 131955758039126) (lf 4362592315) (lf 4362592315)) (node (lf 9076870067985174806694) (lf 120956614574106) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141303956119745)) (node (node (lf 160532187643908) (lf 105564660170816) (lf 160532187643908) (lf 160532187643908)) (node (lf 127556839325832) (lf 1135039062928752742) (lf 127556839325832) (lf 127556839325832)) (node (lf 8855504637150434525356) (lf 15972810832) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3522875))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 106114751766697) (lf 7084387479601361141788) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967087323) (lf 999907980940656710) (lf 14967087323) (lf 14967087323)) (lf 1040503)) (node (node (lf 113261375897734) (lf 131954482937896) (lf 113261375897734) (lf 113261375897734)) (node (lf 4094124059) (lf 1008908582387138600) (lf 4094124059) (lf 4094124059)) (node (lf 17181712606) (lf 6493947545257412608012) (lf 17181712606) (lf 17181712606)) (lf 9445872513900345131196)) (node (node (lf 981886983952621714) (lf 1035945575126450262) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819226783) (lf 1008908583192444980) (lf 12819226783) (lf 12819226783)) (node (lf 132506789388489) (lf 8191345245313766752282) (lf 132506789388489) (lf 132506789388489)) (lf 3227913)) (node (node (lf 15503515783) (lf 1135012668878323776) (lf 15503515783) (lf 15503515783)) (node (lf 1925327) (lf 1071955126732570632) (lf 1925327) (lf 1925327)) (node (lf 140203907735783) (lf 999907975236288582) (lf 140203907735783) (lf 140203907735783)) (lf 3342667))) (node (node (node (lf 13355786375) (lf 15033565251) (lf 13355786375) (lf 13355786375)) (node (lf 417811) (lf 1080980469271134236) (lf 417811) (lf 417811)) (node (lf 1567320846287667228) (lf 1112519964743286878) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 1153058410315186360)) (node (node (lf 10537345157) (lf 139651064365182) (lf 10537345157) (lf 10537345157)) (node (lf 68723570860085) (lf 1117015864165466152) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315726437) (lf 120955675049996) (lf 7315726437) (lf 7315726437)) (lf 141304358756543)) (node (node (lf 121506572230797) (lf 1135033563021803622) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744829) (lf 1135039060378615872) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449976939) (lf 8560181059691454447664) (lf 7449976939) (lf 7449976939)) (lf 3244321)) (node (node (lf 128104984289417) (lf 131956697333860) (lf 128104984289417) (lf 128104984289417)) (node (lf 14966972615) (lf 1062926485860220940) (lf 14966972615) (lf 14966972615)) (node (lf 141303419363561) (lf 1071977664975962192) (lf 141303419363561) (lf 141303419363561)) (lf 3211615))) (node (node (node (lf 92919001325701) (lf 1135014318682636312) (lf 92919001325701) (lf 92919001325701)) (node (lf 1515671) (lf 774711505487986718) (lf 1515671) (lf 1515671)) (node (lf 9298167940976408625308) (lf 8707556831907562078216) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9372081034554964132026)) (node (node (lf 5838725143) (lf 878307492936286266) (lf 5838725143) (lf 5838725143)) (node (lf 106115557138589) (lf 1116998272247857216) (lf 106115557138589) (lf 106115557138589)) (node (lf 61029808136231) (lf 1152998479011381260) (lf 61029808136231) (lf 61029808136231)) (lf 141304359002353)) (node (node (lf 14966579351) (lf 109961632940060) (lf 14966579351) (lf 14966579351)) (node (lf 1728707) (lf 1117024663211278420) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517284) (lf 8560181066288524214332) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178801)) (node (node (lf 103365905588364) (lf 1008922874964770840) (lf 103365905588364) (lf 103365905588364)) (node (lf 8043744303020015894674) (lf 12616958003) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007251) (lf 3195245)))) (node (node (node (node (lf 1161964988953313284) (lf 3473785) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 167129056133160) (lf 837764099160358940) (lf 167129056133160) (lf 167129056133160)) (node (lf 8120885273) (lf 15838576691) (lf 8120885273) (lf 8120885273)) (lf 16980582645)) (node (node (lf 774704907479523460) (lf 1144021518340046878) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12953526453) (lf 1144046257351671838) (lf 12953526453) (lf 12953526453)) (node (lf 140202699514015) (lf 8560181037701221892104) (lf 140202699514015) (lf 140202699514015)) (lf 139105067049149)) (node (node (lf 50029859676187) (lf 117661167542358) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 139653010522238) (lf 4228341791) (lf 4228341791)) (node (lf 66527500754985) (lf 140747824168986) (lf 66527500754985) (lf 66527500754985)) (lf 9482770506747171569856)) (node (node (lf 1368103) (lf 136350985748600) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 806221308240166920) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 129757136912476) (lf 1957999) (lf 1957999)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 107212585435160) (lf 9463472261) (lf 9463472261)) (node (lf 132504104607917) (lf 1080966175619760156) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070931) (lf 1153030368271532102) (lf 14967070931) (lf 14967070931)) (lf 2089207)) (node (node (lf 97316510998665) (lf 107214062059566) (lf 97316510998665) (lf 97316510998665)) (node (lf 138001394393243) (lf 900825489865179176) (lf 138001394393243) (lf 138001394393243)) (node (lf 13060772241828668530754) (lf 693631313797922828) (lf 13060772241828668530754) (lf 13060772241828668530754)) (lf 9445872510601273245884)) (node (node (lf 6241361947) (lf 16107962435) (lf 6241361947) (lf 6241361947)) (node (lf 35738356260913) (lf 1080980471284400186) (lf 35738356260913) (lf 35738356260913)) (node (lf 128108474212521) (lf 8707908122574102265882) (lf 128108474212521) (lf 128108474212521)) (lf 3195149)) (node (node (lf 2751782921) (lf 136352864796792) (lf 2751782921) (lf 2751782921)) (node (lf 1053962173398220994) (lf 12013633548) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 131407411994799) (lf 1153030364848586822) (lf 131407411994799) (lf 131407411994799)) (lf 3260753))) (node (node (node (lf 13356032135) (lf 136352529252472) (lf 13356032135) (lf 13356032135)) (node (lf 1466515) (lf 131956428996636) (lf 1466515) (lf 1466515)) (node (lf 139103053766813) (lf 76974940848136) (lf 139103053766813) (lf 139103053766813)) (lf 8389615707)) (node (node (lf 14295441541) (lf 131954482987054) (lf 14295441541) (lf 14295441541)) (node (lf 68723570810909) (lf 1135039058768003112) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307766132963) (lf 130851279847436) (lf 130307766132963) (lf 130307766132963)) (lf 9445881521099734106302)) (node (node (lf 14832607389) (lf 139654084452478) (lf 14832607389) (lf 14832607389)) (node (lf 141300197695665) (lf 136354475868280) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449960547) (lf 8560289146082511536176) (lf 7449960547) (lf 7449960547)) (lf 3178789)) (node (node (lf 1044931881915957384) (lf 139654084034686) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1827023) (lf 1153019920293822476) (lf 1827023) (lf 1827023)) (node (lf 132507057856689) (lf 1153043558988234832) (lf 132507057856689) (lf 132507057856689)) (lf 3514795))) (node (node (node (lf 110512261177481) (lf 878300893853155356) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466519) (lf 954857689606422558) (lf 1466519) (lf 1466519)) (node (lf 12913288357382577635406) (lf 103363220307976) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 70926889492573)) (node (node (lf 10671546515) (lf 131954483085370) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472861) (lf 117661167353942) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407277777123) (lf 8707863078881247084556) (lf 131407277777123) (lf 131407277777123)) (lf 141304358969537)) (node (node (lf 4362330141) (lf 1116978479159509020) (lf 4362330141) (lf 4362330141)) (node (lf 12027736550504854511682) (lf 131956429471830) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 200119438647396) (lf 8560280145480326545468) (lf 200119438647396) (lf 200119438647396)) (lf 3375413)) (node (node (lf 1062952877965025420) (lf 1117015863091724312) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14832804051) (lf 1062952878165819452) (lf 14832804051) (lf 14832804051)) (lf 2056419) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 106114751783085) (lf 123156846313500) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 15972810803) (lf 1794139) (lf 1794139)) (lf 16980549861)) (node (node (lf 918828892453707908) (lf 878304193193394216) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953526441) (lf 1026915284315570216) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161129118) (lf 990866690986868744) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224653533)) (node (node (lf 10404369013426501156891) (lf 16107765955) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523341855) (lf 139654084264062) (lf 8523341855) (lf 8523341855)) (node (lf 136904835916005) (lf 8560181047596826542106) (lf 136904835916005) (lf 136904835916005)) (lf 3162371)) (node (node (lf 11342766243) (lf 131953073455150) (lf 11342766243) (lf 11342766243)) (node (lf 876635) (lf 12013600776) (lf 876635) (lf 876635)) (node (lf 69826438291503) (lf 129757271130206) (lf 69826438291503) (lf 69826438291503)) (lf 3227975))) (node (node (node (lf 1543577607) (lf 13087637648) (lf 1543577607) (lf 1543577607)) (node (lf 132503030800529) (lf 1080969474154692636) (lf 132503030800529) (lf 132503030800529)) (node (lf 16846119067) (lf 129754385449040) (lf 16846119067) (lf 16846119067)) (lf 8658034793)) (node (node (lf 1269907) (lf 13423370412) (lf 1269907) (lf 1269907)) (node (lf 1126004373065261210) (lf 1026930677478359080) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15504007331) (lf 96766418878476) (lf 15504007331) (lf 15504007331)) (lf 115457138711704186634747998)) (node (node (lf 4093878285) (lf 139653010710654) (lf 4093878285) (lf 4093878285)) (node (lf 4362575921) (lf 1117015865373425722) (lf 4362575921) (lf 4362575921)) (node (lf 136904835670185) (lf 120958090969136) (lf 136904835670185) (lf 136904835670185)) (lf 3326221)) (node (node (lf 3825541129) (lf 131955623592020) (lf 3825541129) (lf 3825541129)) (node (lf 129757137707148) (lf 1112497969007476748) (lf 129757137707148) (lf 129757137707148)) (node (lf 9372026984762366017710) (lf 8781650087062056714310) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3277145))) (node (node (node (lf 1188972293469052934) (lf 878294296514854936) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 16443187381) (lf 8486529180390187106332) (lf 16443187381) (lf 16443187381)) (node (lf 123709890863261) (lf 8707493781512778776584) (lf 123709890863261) (lf 123709890863261)) (lf 16980599019)) (node (node (lf 810733705035399300) (lf 878307492533633076) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 106115557187765) (lf 954865387127341114) (lf 106115557187765) (lf 106115557187765)) (node (lf 129757943210210) (lf 8191246158425383026700) (lf 129757943210210) (lf 129757943210210)) (lf 2105473)) (node (node (lf 2080595991) (lf 756688309945958424) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231151792) (lf 1117018065336205412) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1007723) (lf 122058407919676) (lf 1007723) (lf 1007723)) (lf 3326245)) (node (node (lf 19999309870) (lf 1080959578281459736) (lf 19999309870) (lf 19999309870)) (node (lf 22549241934) (lf 891811142845382682) (lf 22549241934) (lf 22549241934)) (node (lf 1153054011731837104) (lf 1153051255569743952) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3539301))) (node (node (node (lf 7379454313395251101828) (lf 123158389817372) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1368215) (lf 1008901984646184990) (lf 1368215) (lf 1368215)) (node (lf 123710025195735) (lf 8707709954294892953608) (lf 123710025195735) (lf 123710025195735)) (lf 68727329235005)) (node (node (lf 14429642887) (lf 109964250579008) (lf 14429642887) (lf 14429642887)) (node (lf 139100905906333) (lf 138551888281724) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407277777063) (lf 8560081968405024210970) (lf 131407277777063) (lf 131407277777063)) (lf 141304224751857)) (node (node (lf 158331687895064) (lf 94569275457576) (lf 158331687895064) (lf 158331687895064)) (node (lf 127008023060679) (lf 1117018066946818148) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057823949) (lf 127556637229126) (lf 132507057823949) (lf 132507057823949)) (lf 3359031)) (node (node (lf 7449485359) (lf 8412426952121298173980) (lf 7449485359) (lf 7449485359)) (node (lf 6376054855) (lf 13288529990) (lf 6376054855) (lf 6376054855)) (lf 1859763) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 132503030849705) (lf 1135001674567352348) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376087635) (lf 17181335680) (lf 6376087635) (lf 6376087635)) (lf 16443547829)) (node (node (lf 95668115996806) (lf 963877533915988008) (lf 95668115996806) (lf 95668115996806)) (node (lf 16711622825) (lf 900818892795314216) (lf 16711622825) (lf 16711622825)) (node (lf 140752589668572) (lf 8560280116893024223240) (lf 140752589668572) (lf 140752589668572)) (lf 139104664527037)) (node (node (lf 837756402579759250) (lf 123159530987604) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114341567) (lf 1008908582789791790) (lf 17114341567) (lf 17114341567)) (node (lf 132506789404873) (lf 999883785980477466) (lf 132506789404873) (lf 132506789404873)) (lf 3547567)) (node (node (lf 11745419427) (lf 1135009370343440442) (lf 11745419427) (lf 11745419427)) (node (lf 1794253) (lf 98415418146824) (lf 1794253) (lf 1794253)) (node (lf 13503584176538181550126) (lf 130857453863016) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3195211))) (node (node (node (lf 4765048839) (lf 107215269789760) (lf 4765048839) (lf 4765048839)) (node (lf 8855301943827497320592) (lf 1026930676673052700) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1567320846287716436) (lf 1112518865097424988) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 1153058410315284712)) (node (node (lf 12147957907) (lf 16107536451) (lf 12147957907) (lf 12147957907)) (node (lf 35738222026805) (lf 1135017068535447592) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930430972003) (lf 8117414146134136815628) (lf 59930430972003) (lf 59930430972003)) (lf 141304358985967)) (node (node (lf 10537361549) (lf 1135032463510175844) (lf 10537361549) (lf 10537361549)) (node (lf 8657575993) (lf 1135039059975962682) (lf 8657575993) (lf 8657575993)) (node (lf 9150634525732254580904) (lf 130853695766576) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293467)) (node (node (lf 128104984289447) (lf 16107962512) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449747535) (lf 1044912086343639052) (lf 7449747535) (lf 7449747535)) (node (lf 9372022478413690945710) (lf 9445804931310846591046) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3277149))) (node (node (node (lf 92919001325703) (lf 123158389784600) (lf 92919001325703) (lf 92919001325703)) (node (lf 93696104730989123072213014) (lf 1117024659453181980) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8265136760400524181660) (lf 84671522357256) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 17114816731)) (node (node (lf 954862087519223940) (lf 131954483036212) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 139100906021045) (lf 1144016571477246010) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 990868890010124300) (lf 1892455) (lf 1892455)) (lf 70926889590849)) (node (node (lf 10551960982613777399830) (lf 131951597060120) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 138554572865660) (lf 581699) (lf 581699)) (node (lf 16040943843) (lf 140750105870396) (lf 16040943843) (lf 16040943843)) (lf 3260715)) (node (node (lf 103915728511117) (lf 1008908581313396760) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 11811577904) (lf 14430150867) (lf 14430150867)) (lf 111830139851395718072385586) (lf 3539303))) (node (node (node (lf 1155085) (lf 1135014318951071772) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 8486340030305348829214) (lf 1515577) (lf 1515577)) (node (lf 123710025162911) (lf 122054918258696) (lf 123710025162911) (lf 123710025162911)) (lf 114852675792889672658288700)) (node (node (lf 3825410057) (lf 123158390112320) (lf 3825410057) (lf 3825410057)) (node (lf 9298023808194401632412) (lf 1026937274816561236) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870068535266394310) (lf 8560136011600552755226) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141304224686273)) (node (node (lf 15235080355) (lf 1026913083681701928) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 139654084690046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590573) (lf 14764703824) (lf 139104127590573) (lf 139104127590573)) (lf 3522871)) (node (node (lf 12819243183) (lf 7084306414808068325404) (lf 12819243183) (lf 12819243183)) (node (lf 122609976533143) (lf 974928) (lf 122609976533143) (lf 122609976533143)) (lf 8389599349) (lf 3391859))))) (node (node (node (node (node (lf 155655) (lf 3408249) (lf 155655) (lf 155655)) (node (lf 1450033) (lf 1080956280014962716) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 16577708126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389566549)) (node (node (lf 95117487743109) (lf 1035935127282958366) (lf 95117487743109) (lf 95117487743109)) (node (lf 8120705081) (lf 131956429013022) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612319) (lf 891787498379329544) (lf 140202699612319) (lf 140202699612319)) (lf 141304224768189)) (node (node (lf 101165338640520) (lf 1135014321366990912) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362592303) (lf 1117010366875762774) (lf 4362592303) (lf 4362592303)) (node (lf 1908841) (lf 127553684439066) (lf 1908841) (lf 1908841)) (lf 141303419248833)) (node (node (lf 160535408967720) (lf 13423181968) (lf 160535408967720) (lf 160535408967720)) (node (lf 127556839325832) (lf 1135043461646352504) (lf 127556839325832) (lf 127556839325832)) (node (lf 9298240007368015970476) (lf 17180917840) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3178813))) (node (node (node (lf 872488965) (lf 3473791) (lf 872488965) (lf 872488965)) (node (lf 97318390276241) (lf 900822190524940316) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832853203) (lf 1112511167039520838) (lf 14832853203) (lf 14832853203)) (lf 974951)) (node (node (lf 9731940489) (lf 1116999921246863400) (lf 9731940489) (lf 9731940489)) (node (lf 4228341787) (lf 8486340035802906968104) (lf 4228341787) (lf 4228341787)) (node (lf 17181712604) (lf 6936669403027247153164) (lf 17181712604) (lf 17181712604)) (lf 9445872513900345000124)) (node (node (lf 1286173) (lf 131955758227542) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 9150422829054728552500) (lf 17114325167) (lf 17114325167)) (node (lf 132506789388457) (lf 8560280126788628873242) (lf 132506789388457) (lf 132506789388457)) (lf 3260681)) (node (node (lf 8486285992611741450374) (lf 15034024080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 806229005090111500) (lf 1794243) (lf 1794243)) (node (lf 132507192058031) (lf 1044943972181082182) (lf 132507192058031) (lf 132507192058031)) (lf 3178833))) (node (node (node (lf 1237127) (lf 15033983120) (lf 1237127) (lf 1237127)) (node (lf 1482931) (lf 1008923974744850460) (lf 1482931) (lf 1482931)) (node (lf 123709890978005) (lf 1071986465699643500) (lf 123709890978005) (lf 123709890978005)) (lf 2056315)) (node (node (lf 12147990681) (lf 878307492130979886) (lf 12147990681) (lf 12147990681)) (node (lf 68723570860061) (lf 1080989266169593896) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 122055186694156) (lf 7852597349) (lf 7852597349)) (lf 140204578824415)) (node (node (lf 121508719730843) (lf 1144040762276560998) (lf 121508719730843) (lf 121508719730843)) (node (lf 141300197744817) (lf 123159531028564) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315742819) (lf 999895880608383024) (lf 7315742819) (lf 7315742819)) (lf 3277089)) (node (node (lf 128105521160329) (lf 1135032460087623780) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714439) (lf 1071933684510515212) (lf 16040714439) (lf 16040714439)) (node (lf 132507192074417) (lf 1153042459476590672) (lf 132507192074417) (lf 132507192074417)) (lf 3244383))) (node (node (node (lf 110512261111941) (lf 1144021517937393688) (lf 110512261111941) (lf 110512261111941)) (node (lf 2023609) (lf 6862945487022662680606) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 96766150443016) (lf 1826911) (lf 1826911)) (lf 2072701)) (node (node (lf 10671562903) (lf 963877535123947578) (lf 10671562903) (lf 10671562903)) (node (lf 139101174472885) (lf 1135012670757371968) (lf 139101174472885) (lf 139101174472885)) (node (lf 108203214782563847118798886) (lf 8191345237617185357836) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304359002337)) (node (node (lf 14966841503) (lf 123155772473372) (lf 14966841503) (lf 14966841503)) (node (lf 1859779) (lf 1135039061720793172) (lf 1859779) (lf 1859779)) (node (lf 200118431989860) (lf 8707755018878469062716) (lf 200118431989860) (lf 200118431989860)) (lf 3211569)) (node (node (lf 129754989985965) (lf 1008923974476415000) (lf 129754989985965) (lf 129754989985965)) (node (lf 1744981) (lf 12617932860) (lf 1744981) (lf 1744981)) (lf 2007219) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 167130062790702) (lf 864785696924631068) (lf 167130062790702) (lf 167130062790702)) (node (lf 8120868889) (lf 15839158380) (lf 8120868889) (lf 8120868889)) (lf 16712114405)) (node (node (lf 918820095555379332) (lf 107213927809064) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622761) (lf 837764099965665320) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 8707754990291166740488) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224719085)) (node (node (lf 50031738724379) (lf 15034024131) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 1035953270164340836) (lf 8523341883) (lf 8523341883)) (node (lf 66527500738601) (lf 891797393983979546) (lf 66527500738601) (lf 66527500738601)) (lf 9482770506746634698944)) (node (node (lf 3154452519) (lf 138550009004156) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 630578722608611336) (lf 876623) (lf 876623)) (node (lf 69826438324327) (lf 130856648556636) (lf 69826438324327) (lf 69826438324327)) (lf 3440961))) (node (node (node (lf 1122437) (lf 85771571191836) (lf 1122437) (lf 1122437)) (node (lf 132503030833297) (lf 7822284264148849655836) (lf 132503030833297) (lf 132503030833297)) (node (lf 16846151899) (lf 1153057307581481030) (lf 16846151899) (lf 16846151899)) (lf 2023655)) (node (node (lf 96766755176584) (lf 107214464712756) (lf 96766755176584) (lf 96766755176584)) (node (lf 855787295844221082) (lf 1008911880922071080) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504023779) (lf 8117261023746805940236) (lf 15504023779) (lf 15504023779)) (lf 2089087)) (node (node (lf 33537051025421) (lf 16107962563) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592305) (lf 1008923976758116410) (lf 4362592305) (lf 4362592305)) (node (lf 136905372803273) (lf 103365904662576) (lf 136905372803273) (lf 136905372803273)) (lf 3244301)) (node (node (lf 3825606697) (lf 138551888052348) (lf 3825606697) (lf 3825606697)) (node (lf 15906611405) (lf 9396215820) (lf 15906611405) (lf 15906611405)) (node (lf 140203773485231) (lf 8191345269503022563398) (lf 140203773485231) (lf 140203773485231)) (lf 3293521))) (node (node (node (lf 1188963496369373188) (lf 138551552508028) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1482805) (lf 1117015863360159772) (lf 1482805) (lf 1482805)) (node (lf 123709890928845) (lf 7305541231908302716936) (lf 123709890928845) (lf 123709890928845)) (lf 8389615675)) (node (node (lf 14295670937) (lf 1116999921649516590) (lf 14295670937) (lf 14295670937)) (node (lf 11658900736126696767540) (lf 131953073684526) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 134706081112293) (lf 140746884644876) (lf 134706081112293) (lf 134706081112293)) (lf 9445881521099733975230)) (node (node (lf 121508719730829) (lf 1135043458626453624) (lf 121508719730829) (lf 121508719730829)) (node (lf 869299194305118384) (lf 138553499123836) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8255299691) (lf 108864268189756) (lf 8255299691) (lf 8255299691)) (lf 3195173)) (node (node (lf 1044936280432255112) (lf 1080949682676662296) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1958095) (lf 846775146571595802) (lf 1958095) (lf 1958095)) (node (lf 141303419347121) (lf 1062977062656868432) (lf 141303419347121) (lf 141303419347121)) (lf 3309923))) (node (node (node (lf 110512261243017) (lf 878307490923020316) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564839) (lf 123156846329886) (lf 1564839) (lf 1564839)) (node (lf 12913148743045081579550) (lf 7305757404690416893960) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 70926889492541)) (node (node (lf 14429642899) (lf 1116999922454822970) (lf 14429642899) (lf 14429642899)) (node (lf 103915996946589) (lf 126457260376166) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108608643271) (lf 8781713105571002810380) (lf 128108608643271) (lf 128108608643271)) (lf 141304358904033)) (node (node (lf 4362330137) (lf 94568604368926) (lf 4362330137) (lf 4362330137)) (node (lf 12027664488512300269574) (lf 1117015867252473942) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091627) (lf 13288210502) (lf 139104396091627) (lf 139104396091627)) (lf 3391797)) (node (node (lf 1433647) (lf 1080990364607496216) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 1071960077420576828) (lf 16443482325) (lf 16443482325)) (lf 2056403) (lf 3162479)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 97318524526737) (lf 1026915283510263836) (lf 97318524526737) (lf 97318524526737)) (node (lf 6376104027) (lf 15973376110) (lf 6376104027) (lf 6376104027)) (lf 16980549845)) (node (node (lf 10671497351) (lf 878307491728326696) (lf 10671497351) (lf 10671497351)) (node (lf 12953526425) (lf 131952939434024) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918370892693662) (lf 999873890375827464) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224653501)) (node (node (lf 10404369013426366930962) (lf 136352865214584) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953575611) (lf 1135043457082949752) (lf 12953575611) (lf 12953575611)) (node (lf 128108608659657) (lf 8707755000186771390490) (lf 128108608659657) (lf 128108608659657)) (lf 3227907)) (node (node (lf 11745435815) (lf 864793392700719162) (lf 11745435815) (lf 11745435815)) (node (lf 1486246157188972610) (lf 9127780360) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13503584176538450182222) (lf 130856782774366) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3260743))) (node (node (node (lf 2617319431) (lf 107214464483380) (lf 2617319431) (lf 2617319431)) (node (lf 132504104607889) (lf 9150449837458353291292) (lf 132504104607889) (lf 132504104607889)) (node (lf 9224371956933029675162) (lf 135805524607056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 113643749955258445950943288)) (node (node (lf 1728659) (lf 15033983148) (lf 1728659) (lf 1728659)) (node (lf 1126003273486450842) (lf 1035937876733116456) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15772442787) (lf 8560081960708442816524) (lf 15772442787) (lf 15772442787)) (lf 115457138711704186634747966)) (node (node (lf 6241361933) (lf 1035953271707844708) (lf 6241361933) (lf 6241361933)) (node (lf 70922862567473) (lf 1135030263882940474) (lf 70922862567473) (lf 70922862567473)) (node (lf 9150666052579048063176) (lf 122057602613296) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162395)) (node (node (lf 7046766601) (lf 123159664787542) (lf 7046766601) (lf 7046766601)) (node (lf 1695823) (lf 98415686582284) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 8707908146763358076998) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178845))) (node (node (node (lf 1188972293469052932) (lf 878304192119652376) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16443220149) (lf 9150611967044938924060) (lf 16443220149) (lf 16443220149)) (node (lf 139103322218653) (lf 8781280757807751200776) (lf 139103322218653) (lf 139103322218653)) (lf 16980599003)) (node (node (lf 954848893111255172) (lf 109964250480692) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 106115557187757) (lf 963872586382098490) (lf 106115557187757) (lf 106115557187757)) (node (lf 134155989721314) (lf 8707754992490189996044) (lf 134155989721314) (lf 134155989721314)) (lf 70927023841401)) (node (node (lf 4228112411) (lf 109961364504600) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231119024) (lf 131956832010342) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040960235) (lf 127555966140476) (lf 16040960235) (lf 16040960235)) (lf 3162411)) (node (node (lf 163834346553390) (lf 6862999526919656341528) (lf 163834346553390) (lf 163834346553390)) (node (lf 22549241934) (lf 1062947928685772826) (lf 22549241934) (lf 22549241934)) (node (lf 1153054011731804336) (lf 1153052355081388112) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3359079))) (node (node (node (lf 7379454317793297612932) (lf 1026927927893983260) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 2023591) (lf 1008905283181117470) (lf 2023591) (lf 2023591)) (node (lf 140202833862875) (lf 108860778528776) (lf 140202833862875) (lf 140202833862875)) (lf 68726792364093)) (node (node (lf 1253401) (lf 954870336271843392) (lf 1253401) (lf 1253401)) (node (lf 7084401006900703232156) (lf 139651399909502) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108608413863) (lf 103364428267546) (lf 128108608413863) (lf 128108608413863)) (lf 141304224751841)) (node (node (lf 158333969612828) (lf 837761899331797032) (lf 158333969612828) (lf 158333969612828)) (node (lf 127008023044231) (lf 131956832206950) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057823917) (lf 129755660517446) (lf 132507057823917) (lf 132507057823917)) (lf 3408183)) (node (node (lf 7449600047) (lf 1080950782456741916) (lf 7449600047) (lf 7449600047)) (node (lf 5839052823) (lf 16577511494) (lf 5839052823) (lf 5839052823)) (lf 1728691) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 106114751783057) (lf 1144008873822109724) (lf 106114751783057) (lf 106114751783057)) (node (lf 6376087579) (lf 17181892736) (lf 6376087579) (lf 6376087579)) (lf 16443416757)) (node (node (lf 113260302041222) (lf 123158389915688) (lf 113260302041222) (lf 113260302041222)) (node (lf 16711622809) (lf 1080962877890134056) (lf 16711622809) (lf 16711622809)) (node (lf 15101313244) (lf 8707854069482969071624) (lf 15101313244) (lf 15101313244)) (lf 139104664395965)) (node (node (lf 981871590655615122) (lf 1035944475614822484) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325103) (lf 8486340039101441851438) (lf 12819325103) (lf 12819325103)) (node (lf 132506789404841) (lf 1062934181703188506) (lf 132506789404841) (lf 132506789404841)) (lf 3383707)) (node (node (lf 15503515811) (lf 109964048859200) (lf 15503515811) (lf 15503515811)) (node (lf 1925325) (lf 135798813491208) (lf 1925325) (lf 1925325)) (node (lf 132507192090855) (lf 130857722298476) (lf 132507192090855) (lf 132507192090855)) (lf 3244363))) (node (node (node (lf 1122439) (lf 13423370384) (lf 1122439) (lf 1122439)) (node (lf 8855301943827497287824) (lf 1035937875927810076) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1567303803656110108) (lf 1071977669606621276) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 9445854497302812360888)) (node (node (lf 14295441555) (lf 16107724972) (lf 14295441555) (lf 14295441555)) (node (lf 35738222026781) (lf 1008922876038512680) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258211) (lf 8781496932788888633356) (lf 7047258211) (lf 7047258211)) (lf 141304358985951)) (node (node (lf 12684861595) (lf 1144039662764933220) (lf 12684861595) (lf 12684861595)) (node (lf 8657575985) (lf 9298276008120105762874) (lf 8657575985) (lf 8657575985)) (node (lf 9150666052579047833768) (lf 140749300564016) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490079)) (node (node (lf 128104447402121) (lf 136354475409528) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989319) (lf 1044912087350706188) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107241) (lf 999920069864292432) (lf 132507192107241) (lf 132507192107241)) (lf 3293533))) (node (node (node (lf 110511187370119) (lf 1035935126880305176) (lf 110511187370119) (lf 110511187370119)) (node (lf 1515699) (lf 1135039057962696732) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344028) (lf 7305604282303086018568) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17114816699)) (node (node (lf 954862087519273092) (lf 1116999922052169780) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 103916399599773) (lf 109964049088576) (lf 103916399599773) (lf 103916399599773)) (node (lf 61029942616135) (lf 999876089399083020) (lf 61029942616135) (lf 61029942616135)) (lf 1729453183866994752)) (node (node (lf 10671579287) (lf 756690508969213980) (lf 10671579287) (lf 10671579287)) (node (lf 680003) (lf 1008923978502946900) (lf 680003) (lf 680003)) (node (lf 16846282987) (lf 891816085681651772) (lf 16846282987) (lf 16846282987)) (lf 3309867)) (node (node (lf 130304812916909) (lf 1080966175351324696) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698602707) (lf 12013928496) (lf 14698602707) (lf 14698602707)) (lf 2023669) (lf 3228009))) (node (node (node (lf 147336437276676) (lf 1144021518205829148) (lf 147336437276676) (lf 147336437276676)) (node (lf 4362543157) (lf 9150422816960100646942) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862863) (lf 127552476479496) (lf 140202833862863) (lf 140202833862863)) (lf 114852565098911132447113276)) (node (node (lf 204809) (lf 1026927930309902400) (lf 204809) (lf 204809)) (node (lf 9298010295745849426076) (lf 1117009267364134996) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870068535266394278) (lf 8781496940485470027802) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141304224555201)) (node (node (lf 124256760676515) (lf 131952670801960) (lf 124256760676515) (lf 124256760676515)) (node (lf 128106595147913) (lf 1080990369707769956) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307497500845) (lf 14898937936) (lf 130307497500845) (lf 130307497500845)) (lf 3359035)) (node (node (lf 16040468655) (lf 900812294920142876) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951430) (lf 2023504) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121131109) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p27738 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x54c67c8cab826a04ac6554cf9871e33e46558eb31a2d33e61c78d6b0ad2335c0418cf90e5935ae1c68ec10fc5266e40887b8856b345c107821303de06e46db85c50b72157c15a82a5145a266c0448ada9ac7358c3f24d6987da100a6b1c8110ece0cd47824d618fca33e6408874302ed3246099844095c30ef457083bb076e0e3c6488d631ad6359c6b485691dee1fa46b087f30f7a0eec6b1838d0882049c0968eeb19f13ba6318840299230ef457083bb076e0e3c1c68eef1dea3ba46478c910ad23c346444ee987763ba47688ede9dd33c241c78ed71dd236c2786c1391e171fa470e84409e130ef4570838f1e123b5c6dd4f09876e0cd41c78ef90d8236e4783c5690fca20443b38f058362084a781c38f03de3c0615281d69ddf081c1db83351dde20443b3820f03de3bfe0518efd814a3bee01f80ae9ddf0e3c3f285691ddd32466458c9119263bde21286c11ded3be62128ef78936125277ac03f014e027a779c13908813bc605a86ac95c30e3c5708ed78ad23b463f288111da12b866b38337076e3bc476b83bb1b661b5410383551dd2268447e8ae11b62022c2128edc9de3359c1db8eef10221d9c107821303de029401f81b1191d3bbe66b872d1dd93b5e6b386d5040e3ba476b8db09ddb04d40414ee99ace0eec6d98ee9024e04cc68b8eeb816a10c408f4ee9871a11043de87f30f5a0f6a76bc3551dae335c09a8ee781063b9639a8ee38f1a1ec41ed4ed7866e0e3c7718ee1005a3b5a771c457134b2b9c04489a49dc30ec41db808f014e323c07f83db0f5e1ec43e5878d0ed61d2c107817b03de04ac0528d17002e1ab276fc38f0ad236ca76ec49516863b6e74985d49db3009c0404ed7867e3b4440887e50ad2323c0d88ed587b6084c769ce9f0f5d3b463d483da9d9f18c431684989d9b18c4316848e9d9709ac2fa84fe9d9301fc395872d101e204439b87230226001c0284ec7804e0142721ce4301ad1cee3f9873a9d8b3304761c0830e563b0640787371d7f0a9408a46938d821252343c6870d2617e275ec1b31c4d3aee01380810e661f2c3b58eb98362083273bc7e30fd6203c3e587370e6639da75bcea901013ad633b813b1d6715a46f980829d6315a4757ce950f7d3ab61cd8eab849a092c0114ea99be615a2753c0811d4b1ccc751c7cb0ebe0752750c6670ad13a7e3e5876a9d3b004474dc3b301293a660e3810500ed3a5e0c88dda9d2b1f2c3f544978536041a249c4970746124a749c5a90b420eb2077c0ef0801391e31683231c8d1b3e31686ce9d230b8432c86a4855f09241574e8f8c2203723d2c7a5072d3a360408e8b87a63a2639a878d0f610abe19082ae9d0f0c741a846418c561902716c62b1c593a1639780511d07200c39246458c560a6429786449cbb18ac322481f9cba207a740c8110fc938163158e049cff0a7c7024e7d863a1bc41ab42ab8486042c1554e7b84860aaa410c821103d39e613883569cef01fc00181129ceb37d43954e2d8a6a38b2739c0f31ce30f742014e6f8f86203c3d3477190161dc23bfc8210efd147e28f819a8edf12a4265419b8336140238dc71b0ede0942736c4cd0bf1395672a82509c8b18ac14e8e449cd718ac295863e9cd318ac7224e6786360d5a732c62b053a1834298863e9cc70c9c2db4773852a0c7411983508e3b1c743b9425184820942730c62d0ca61b2a72fc22f03d1397641088048f1f1e3c404c80b1011396e30a86a69cb314942ec4e578ca61a9272ace49100d394e11785d89ca305d4727c72d10221d0a726c6190d4d33a6693812919d11f6e3fc87da8ff718ac30982930c7d1c7e38f87fb0bb9392e25785009c93205c3b74e478cbe1b3a3bac71f0eea09723ebc8210fad3916306863e9c870b9406d4de9849237a2720c2490c5a197c2fc4259848e096271fcd3b0cda34d26f4c65f1bd138f62a585689c77194c36646ad8856047a354c6ad0bc21aa271cc2490cb20ada55fc249055d136e3158abe89ab18bc0cf84b509fd0d6626a85e309b50d561ac826106a938de05a811e9c6b186c26847e18de60c74367434d8062023a1a3c34d068e09ea38cc7190fc138ce13783509c630ec4018814b011d1d8e14c864483f307e412e876310161de21bdc36306f538be3158e2d853a1912281c0eb020d073e0cd8502839b073413181ce93db0a7432149e593ca27b2715c29f0c892afe14f864293cf2b145618409157d27964f3840913c938a6307863c9c4f00ac040820d1c4b1cb440887669c47027c050807500e603cc192829b1bd5388640787569c3f1cc470ec7f30f79386e0db81889c33067c0ce85b69c2f00a40db80509c2b1c643af4e138aae0eb23a9c7cb0ea5384621685f89c1f20443ac4e0d88620eb26f8c02b1be20202705c1b11c1300e40284e078aa207d40ea4e058c1a1902701c019002638060e280749bff0a6c0e54dfd852e0d5a6fdc8170ff91e4e40787929bf3152c2b34df78eae203c39540c58652194c0624df5901e1cda6f9c7eb0f961cca6f8c1890e5e1d4640187509bdf13142b340c58c5a120437386ce817702ec06280229bdb0f2c2dd4deb8c5e066c13d4de986460ae2159c3230cbe0aca6f3c3cf0149379614b81068b6318b42d88b8383461412565cb830a162b2a6f1c2271bc302240f64ddf81d610026eec1c3037a09ea6edc4a909cd) (q (ReplayFast.packedGroup 6 0x1c2414c834f02ce080c24a83ab0b71369e0f7820e9a2f3bdc0b28ee0856b0ad46a74cd3804e3b940404c8f83721c9619a80ff04261da4401872500af015c0008054991709c41a74c2f8e623bbc0bd4bb58c6239ca570c19704090b3e12482b0856b0b3c3338bb5056a36a466986770cde36b46458f310762199c1c78335191e054c617815f028a10ac2308ae1014e3c5407f81790e861d2440887cb0eb21dac10981b91b4e171468b82c703b1345e4e78de514692b86570896b0e0e258a617c153071a3c6c6178d0e9a231cdc4078740991f323c08481451e31323e6d2838d1e36343c0ac8c2e991736b424d8ad18762109479042b5859e0eec56882b51b5e19dc6d942b5859e2b4478783bd176a0edc645815302ce058c6888db11b7236ec68b833502721b047598d5f1a261d2464787cb0ed60ad2688c6771e5a3442689c03f014e0282645c2cf15a22ed41db8ef5191636c46478335027236f2645c67719120cd47948d11086236f40938e3695a32ed41dd8ad1066a344c0a98ee302f203fc6458f35814e38c2799c03f005a029c03a4f2d8256357c771cee30e95344e1dd8f2d1a2605147784f2d87760edc77a8c8b1e530cd40958dbd81fe0f6c0bd8d198f6230b63c6874a95a30ef45da82cf0cce0e34568815302c60594616866f1a2e04ac617cd5f0e86204439c8ebe985b10941d88207076e36f47708355185a30bc68c833502563c9e0a5846310de0fbc1f68f258aba0eb2770c42509361b0422d848f1ce318c4738455d8abe15742fc4ad1884a2ed416786671e4a19bc19b8ad1028a047c0088ee095a30b3c3338bb5077a3c943378db91852081c36a8355066e10941d883b71a2e3acc05180a5001e006c1d6855f056e3b84152808915a13c962128207076e3c9477b8355066a3c9c093812b1c6e3462793c3b1076e3c9c0a2811f10de28d400b83ad0b460292793cc2d076e346475980a3014a006c1d6855f056e0a94568808914493c961de8dbd884a0ec46de849b1e43052c2304f0f8cde19c46d84cd39b5219dc6d14bb5859e2ed46698207076e0cd46b1c1351dda1ccc39687cb10221dac3a1820f03de3bfc66bc1531abd334e66b867719a5357e19a817699f3357c152875d0e76045266cc1ef03ad2ed61db8bb519f233447768135066a1ccc39687cb10221dac3a1820f03de3cb466c4cf9876e0eec66a83351dda04d4399872d0f9620443b58743041e07bc6b180a1014600fc0a98cf919153b16146834e9ac70eec7938cd4976b2ed46b74cd98142028c01f815319f2321a5dac207076e0ef47878bb519ae36e419a8eed0e5a20443a18cd9015e359c7944cd9866a335c77687330f961dac10781ef0e5a20443a18f0f076e00fc7904bb59d8a0b3c3378cd91e1e0ef41678667076e2ed419a8eed0e661cb43e588110ed61d0c10781ef1ace028a66cc2cf0cde0ef47628667040e0edc057803f1e4a2ed62128bb519b6336424d8ef70d82116c0b28d629e4b0cd478783b71e493b167628d6f077635ca762cec51e1e3ccc4b58207066a258c1aa870712cd3cce22a820703d62622794cef706aa07ac4c24ec5840e02bc7628f291e5b3344793c1351e4d3ca61dd8cd5026a3cca762cd6f077a3c3c7968f291d8a3c3c10383b71dee0cd41aa81eb141d3cb60938f2d1e4f081c057803f076e3ccc7938cd09e6700fc1db83bb1e4e3352798cdb51b560f0c6d24db5877a0eec6da4f2d824e081c0578f2d1e521154093803f1e623b160a981631a020e347624f31873a081c1db8ef7092a029419a83551e5f16ac0f58ae29e5b0ef46688083066a1ccc3e5876b1e5707d41074f29840e02bc01f83b719b23c9e19a8f259dda1ccc39687cb10221dac3a18f23841e07bc790cd6701493c7e00f83ac9e3b03dc06b4f138d8216e2786c65905613c1e1b385f89e0303fc0bd4ae182722b826b0c297069d1d5e3ab880f0f0d357e1c78f00989f38843f14ae19c62368a167cae11abe313c5708d61066a04e40958127071e36a478d8da31e3215a401880b50856054c3f287e9024620443f982a30e861e24167824f1e3935865708f0702a60cd41c78d611b513c1e19a8ae1189e3c4c1c78f071b51313e5708c4f1abd32ae0f781d4989f0e3c7868127066a32ac09a813919ae334c2b480b50d5a10ac3f287e902a6048c40887f305461d0c3b38789059e084c1278f1d005e06c46274f1d81aa03dc0bc4f1b8256343a78ccd0f1de2368a78bc3e708853c560538c869e270edc77a8c869e23058c7784f0f9e1e058c6554f0f824e3bac6554f0d95c23344570838f01061ccc3e587eb0ad236a2784c7f30f113c0e15282d09dbf1e3439a4ed781ee03526b3c15302ed2b865708ed71acd39de1c681291ced3b5e1c78ed69ad70cfc0bb4d698d8210941d8814b093611746b1cd69091d2b861dd83b715c23b7c19a87e50fd620443e587670e66083c0f78d63191600fc05080a71dda33526b1cae10776358c76f4cf981fe05ca570cae102a60e3c0b18cf91ad604ac76b8d169ac335842b44eef8fe61d1a6b5c33502ee1d243e5876b1e0933e6570815302c60cd467c8eef025635aa777c3b7071e345c62f8569007e029c3f280a1102207bc760c767041d35ae19a83b7071e35ac2b48c8f007e029c0508eb383de3c0c1078db78eae203c3b24d6b866a358267cc33515c2) (ReplayFast.packedGroup 6 0x15a43f287e910221fcc3b38789066a0ee41db820f042607bc68981b11e063182158c335071a19dc68d82b102e7045439b880f0e8205da0aec3b902ba049c09581391dd6346a0aec33507820ee41c78173086211240ae85690fca1fa440887f30ece1e2416882a3024a005c6d38de682bb0ee41e083b71dea05cc2188449066a0e3c1c5866f0cee05746e38c950d8200e424c80ff0e4a0fcc0bd81a903721d0c3a58dc110221e342e287e50f323c542b383730e0a12ec26e853888930cd41db838f1b8a19dc2b487e50fd220443f987670f12083c168836b83de0a8c0528315802e04920aec3b71dea0ee433b8c950cde371c333815c82e70cd41dc838f071a05cc2b487e90fe61e243de82d108820ac61528d1a82e70ee41db8ef50cee1cd464a415d8772081c1db8daf0b8a323c6e040e180aa0ad41df83b9071e03846df8cdf1d6a3722070c2b507720cd410383b71a460ad41dc805508920cd41c7838d01c2054c0b1815102ba19dc2b487e30fca1fa43f5880f10221fcc3e587370e861e243de87331e2e05ca0aeccdd15a2346a070c2b507720f0402a836b08920cd41df8207076e3bfc10181eb089603841aa86a915ce19bc33b8dc681c31b5436080e1141e1c1c50c40e182a2042421880b51d9e12640928249056217bc323840301c209941a78a6b15d20c5431286b502ba20a43e6873e8897081c1dc83c106d60edc0f58449142a05442188693186d112609a813919b90dae1c78dc51d6a338a02ac44b0892129415a844b08aa0ee419a836b00aa049c0958f111a3d01561dc80551e6a326202ac03901fe05ec3a387f30e4e06c402a436b856a112c22a836b024e0ec410380310b3f079c04a436b856a112c22a8449040e0d5419a842507620f041dc83b7168a28dc23e814b10de28d451883ad06d6167c5194a37866a1094103835507623b3c0a5886f146a0eb476d85a30abe12640528047080617941ee86a508c5112615a844b08aa0efc1dc838f09360cd42248127025634742158e31016a029c09186ad192e0a8c0a980ff02f21d0c517c8110eb20762224c3b9077e126c19a8c330782372c1038ce51492358c2138449088e0ffc51a8a2f14621c042048a369493126c383870506360d3c132829702d210140a28a49139e103452e4d63893630cc61883b70296358c37d8a349ac70ec47934ce5877e0ee41db8ef5192e1cd60d8872488ab0ee410383b7066a11546b18ce088ab0ee41e0873509360cd42128207076e0e3c22a815302c6339433785690fca1fac40887cb0e861ccc7768d5f1a2f04ac656445586aa3bfc22a8127026a04ac7788cac88ab2d140f58ae31166283c2d1845507592d166eb85d50cde28d422b8b448e6b0efc1dc8207076e337c09a83351ace3afa2d7c1531dfd112e15a87351ad20ec41038355077e0ee41db838f0b5e37346e4866f066e15a43f187e50fd2203c40887f30e6e1d9c3c48f0502a6112c093812b1cee34742158031016a117404a81230c2e3a42225c3bf07820ee46e583b7071a0b44169824f1a2e10ac68e8113016200c40a580dd089628e268bc2a3186630c41d882a51a3a051451c886f024611741d680b90c2e15722d7cd69040e0d54760833507720f046e9842507620edc1c685af02a6058c68f812b1a2e199c152878785a204546fa87868b5f125476e85ab0b5e240c1d64ec1884a35a41d8820706aa0ee41db838f066a3b042b487e510221d9c78781631e3204ac6814f19866a0ec410383b71e2a17540a58a3910de11741d686170abe1a9278acec313453c3e1038da71dbb029400d8edc9d873c545714ec18762199c7904d699ad20efc1dc838f1b9a37243378ea91d7d35a61dc8207076e109419a8c371a47338477687330f961dac10781ef1dfe054c0b18ad11a3d30de19a83b9071e30dc0a9816319ca19bc2b487e90fd61fcc3e587890e663bb4656812b1e0533966728ad11a4530de19a820707820ee41db838f1dfe12540f78c370cde15a43f288111d8130de1aa8f2f1bad1cd615a83c1077e0ee41db8735186e37246e98ef702a6058c0b28d1f15a235a46704ad182560e347614735856a1cd45688f191e1d3c1619a8ef51e0a325a78cc38f0ad21f94408876707820ee41db84251e321b0477b848f02ca18c46b44f19866a0edc107821303de344c0d88c9a9e2b022451a4ad1871e1cd42b487eb0f961ccc15a8ad11d7f0efc1dc8eed19bd2b4615a838f0e6a15a43f587cb0e662b443f1880f0e6e0ee41db838d1dee054c0b18eed195a04ac75f4173871a3bb4656812b02260b4c0b980b1049e03dc06c4ad187820ee47768ce28e6b1cd433382b515a23c3e1dc83bf1afd3b8625d85669cef049c09584610856347268bc3b11e411cd615a87350cce0f041df83b91afe0edc68b8d848e6b199c1df83b90e6a35fa6b3c7330e5a1f2c408876b0e86083c0f78d671dfd1cd61dc8cc3073a0f041dc8207076e3b843608ef71b5e123c0a981630b8a0fcc1dc838f071a0e2c6818d81066a04d47768e770e661cd439585670f961e34407876b0f321cdc10981130a16001c1b94daf8d8236ba770c207076e0e3419a81351dda1ccc39587cb101e1dac39b820f03de3bfc0a981631d7e3482759c0ff00ad39ce0ac8dbd81fe05d26ddc01b075936e64cd87a89b67058c7754db18fca20443d44daf8e1e))) (q (q (ReplayFast.packedGroup 6 0xa44083480b878e202a79bc03101290a9e15382a914d53cc62ab8ca69e5f093c0c24f178c263c5a30fc0d50c3e035a796c55b1e5315642fc4f2787ea0dba76fcedf0f493c8651a85f90ab60eb278dc79b0f893c6667d85b69ad3155c1e385bf1ad13c5e149864081bf061412780d981be004406c4f15886617e23f2c3af0b021a2634d8689146a1f942fc47fd863e1f7a1b9c3730ffa3b62788c1531e1f0f3c77a4ab387ea2aca786ce0f1c0d3c2e1d78f058d2a1602781c02b010a3bfe6fb8e069def1cac04243238646197c3694e6d899e39b2775c7db04b93b760f7820c9d4b3a9404243dd87ba100276dc73b072d3b2e20d81169d93105c21f4ec79dbe01fa3cbc46f0f921e5a761c6170d4d3b060f3808c9d7f1b042474eb584f603c607680f100453a663a781889d2f19b42b64e91898a1442706c3cb1c1939fe02280229cef19b42b44e6b89760622732c61d1c970a4412c4e3b8e421e4c1b74e2b8732023a711ce2303a938a60208070989f075462785669c471d843d24dfb81c21f626efc72b0105376e0fe82ce9baf07546eac3c9009607bc0524dcf883604526e6c569072a11026e2cdf5083637140894dc99bea106c08b8dc580161de26e1c4df06e136fe15181d89b6b009c03f4daf8a961de26d3c3c71ad313cc2db4d6783fe028a6b1c3c706f12b3e0fa8ace9a47379c68fc1ef1467152c0ea482b8792012c0524817816a035a40ac02b0101204627a81a6901f197c19182ce901713cc1bd48038376070413d48018792012c04f47ff807e388a3fcc3b907a91b0e1e786c28fe700bc74c47ef8c4e3a5a35cc6271bb513a631384e889d7189c27544e78c4e139a31bc6230c6d189631286b88d77189435d46b58c4a1ad235bc6250d6d0db61ae836c86e30d741b8436f86ba0dba3efc2491e191e7e3cf8a328f7b0f343de479f877236d23c8c3cb1ded1e163c887848f1b202c3cf477790161dda3b0c78d0ec11d563c687548f3720443cd474f90221d3a3e9c7f90fa5038640b80e08f97205c40a4781902e1e02256c7cb09591f3e3e5882a8f171f2c3c547b58fe61ed2006c80300191f0e40187de8f67200c3d9479590061e523bcc80f0ef11c5640787148f47203c3f747a1901e1f0a2eec8010bb91e7e3ff85dc895b1f3c25643978f420e5a3cec79f072d1e6e3ce83968ef71e8c1cb47798f360e5a12ec77b04b91dde3bc825c8e2f1ddc12e400d8e2e003238ac715001919163158e7e8a3f1c0c322419b8c5e066a1f0c62f0a3d03be1f080ee9a3718b471d4d17853a39aa67dc62f1c951dce37887728fc318b43f04cf98c5638aa672c62b1c511d8e315876293db18ac4f641cf8c5e073a1bec36306f91b2e31686ca8573092415c42b784920ada369c62d0da51b3631686cc87cb0d941f246438c56190a31fc62b0c7d18f6315863c8da318b436845018c5e14025c1c62f17051416317850489fb18bc27e44ff8c5e13fa1bcc36306f112e61b384b882ff092c0bf4cdd8c62377a1ffc63107fd101e3188406880318c420044058c62101251cc3cf147117ae2f58eca997b1bd47324caf87ce11723e4c7f30f911cb63968722994f0f1c1d64a35885228d264bc1fb04f51fd63e587f480871ac42cd40418082010a396c8110e5a0202021c04304f53256015807e991f20443968082986f00b40474c35804e01ea394c78d0e5101ee745807e80f301e4007807a986719dc2204b4580723b1a568c0390e9529ae12e85dd1bf61dda524c38d19f128e60248201014128de0af827a946b109c2fc4a339e620efc1e08dca9463071c13d4a2f826a345a39ece150e791df612e87910ef91ce6408873893bf150429f84af0a091ee622087b901fe20443a1817a934b18e438947bd8862058c3de48299052329c0968cbc905304a409b8cfa8ffb1c8c3f5c8110e591f961b283ac86e7009c1b947cd9aa619b46ae47598eb201fa159c24905651ef608f8799802e027a3c4c65d0d9d1e1e33b85688ed7009c764475f807e00bc03846c38d86080c2dc47598e5a2044391874b81fe013a3a3c135025604e46574741911e22cc10488ac88970e3c1c6867708951cfe044883c8e6f07ac45947358bf215741b383ac880718c41b284028e4b098c1024693866a083a22ac3b10062052c2cf444b9e1615a21b9c1b91c110b4e1068767056b20443ac81d482bb1cf43e5875f03b1015615a83b900aa3542070c7fd0bb9015615a83bf07720e3c1c6805501c205746df8dc90cee04e419a85690fd21fcc3c487bd05a60b44221824f07ce0a941588d1c82e70a941c6878682bb0ad41dc815d00aa03841b981631a3e054c19a8dc302720a941c6817286e70ee419a8dc30272081c1db8ef51932112c218837306aa1aa46ea86710717269451c437380720cd41dc83c11ba60edc1c586c109320fcc07f817b0e4a1d243a581b90f961e346e7876b0f321714107837303de13746f6444b8772347c152833502720e3c22582d10f121fcc3ae81d888970ee468f82a5066a04e43388dd507720f046e986c1076e3bd464c8c350896028c052804708aa06e46e785c50b723b0c2af8de5056e03fc4ef4455871e084c517876688970e3c0f7820f0ece383c0eb415d81c201540ae82b4856300c409e80b501b905760ae83b902c60ac4224c12b0272346a158c15d02c6054c1dc838f0562) (ReplayFast.packedGroup 6 0x1fde3b087f6a10701141bd4b59895e13f2394c02900a50e463948050846b08a410e82350352360c1c88c8116b2332c8418d1b1aed420e3fc872916892d660188091011a0e641d880a101463634019804b02a635dc3fc87a90f561ce47418051000604f48368d088723087411a8391008a2d621c8c1c5045208d41c0898683f30c1c0fc415d8722002c1c99081054a0572840c2a50266045a83fc3b1028a30da83ec1391abd202e025880aa0f704fc6d94e1f9c3e020a83cc3cd013d16761e487af0f4e1fd43d0847108da054c1f980a506fa07bc26e859ca0ef0ef41dd8d969fdb0e747f6507584860c343be44e9832212a42745073879e012c27c837a9e3f10d41568f1ea0e3155c1d78ffb0f120eb23bdc54b054a1dec70a901a81270ecc0f18092a0df0cd4109479780720fd43cb836ea0db106c0968112a0d704e420b8c32a0d304d40424fc99bea388408a81d302a63f22833c54b20cb0f5c6d885669fdf3fbc35c456f875e0eac2b78462a0c700e41b850618362014282fc33f02f5417607984009d8f110476387c0a09b03fc8264e759cea01fa66cc2a319b1416e1a48238a0b31a5c2c15057826e4096812808286170c2c0ec49e388fa278a82ace890ff1409e7779026994f0d8c653505380960f241bc505181d63ba2827c27104c2041a826c05720973a0c3d583da9e3f3c7c0914fd59faa013a824ce2103a5411e0a98de6a08b08ac1aa50438d421a7c2685041829a0362351c4510c2e1a8a81fc48106521b427d2c3b1029e0252066cee91f4a100205fc0cd017e008a81ec4f300962696200837c8d231a444d2503b8d32117a81cc1b3158d40de2628cc8a06b1cec3d650338b824002535c1ab14d540c62668a34a05f0eac1d185c509da16da7d9c4f906f903b60768022969b19245aa867d0f96208a5a5cb4b13c610345a64ab5898a2ad21ecc3bb07b13dfe3018f7e8d03182416682510d021c7440e4b6f8efe204a5b0c62f0c5a16ca5afc20f00aa3a7c7d949e593ca2d7c5b7840b16c12d7e207840d16bd40b628b8cfa96a72ae45a9850f16b540ae2a283bd0ef140a60a983f308e53f0e7e183d6a04f1eb41eb50259c3e10fa811c3bb1f8a119620b83bb0f35117e22f839d08c940867078a329bff01cc03a81971bfd3dce0168f729d533aa4042501f87660d3280ec10504a6035280dc54b03b14066039807501ce200a715c02d1c56344a80bc3cf014140562b181e89ee70ecc7b949ed879e344a2c5c53513d9160e2c1839f0b15404e2d381a309fd404623d87e10bde3372807c0231d56067413d46558caa195c1d6500d853e041a805c3130d6d075e0fa81d6a013105c3bd500786fe01144054df3805613146f950058ca239ea801c607087619f268dc04b16b30f240504b558c921ada5a8c6e5064e16ac68d4abb8b4a1b4255bcb5115762adc2848ab496a32d54287850d16a12d565ac850b16a940062ab85869fff194c3674ffd882e11027fdc42507960eb27fcc5c3079e16da7fbc38f0acd3fd61de83d49bdb1b046f64dc38072370c7f9cfb90ff13fc609b807a9e5b0f947964fef832607527bccf791c6d3fb61d585849fd70eac22e4fe9808e0d1a7f3c13719293f96018814b01293f8e20d8f889fc304f471b4fdf9faa1d2a7eece8b1fb7009c7ecc13700fd3f5e1dc83d30f5600a47418ad09fab1ca41e94fd3815238c275fc3cb1d7d3f461e98fcf8f521fac40a4dbf9c1e152c3cd84151b7e048a7e6ce0f0fd6152c3cd8083021e07627e5c62b0a713ca62c585850caa3ca27e4c1ef01453f1e0a987909f8b1ea41e94fc38ef21e9a7e0c54b098a1fb62b381890eab1d543f64fbf8f4e0f427dec0291c121fe4394c7290f613eee3ef81249f731e543d54f198aae170c0ff83cf14723c642c24fb79d1201fa7dac54b1d02159a7d9c7af07a937ce2b38df301013ec63fc8e8901013ebe20d879a9f5b05b41074fab9d3e084a7d4c49b08c13c961b18f249f4f13dc13d4fa5878a0dea7d1c5570b713e861d1809b1c6d3e7e30e82589d3306dc74c4f9d800e1d2a7cdc56303cd3e6678d846e9f2f03dc06d4e998052131474c8e089f2b00a471d4f9387ea11ba7c8c54b1c450c2e18581f89f1f325c7c6c165013d3a6674c87229f1706dc02b4f858a963e127c4c54b0f353e1e36085b29f0b1de43f185669f073bd41928d129f030f340b38ef49e4b0f1c7924f3b82463cec08f47ff879201141bd87ff06f13dfe14186369efb09d41024f7b88c2117430b86550bf13de619081229eef0f340b18ef49eeb1f2c33d4f73815a3dc60f080909acf02a46b343979c3a0e5a7b7c2a302453db60cf84b502fd3da601f80ab192e200c7b44f6b84f63da6082875e9ecf03cc2024a31837e28c27b2c41f1ec70f0c3bc4f618252107c0ac846f0f8a1f1c39c87950226001c1b74c97813e325c0504f5f8402080c13d4f5d87da3cb27adc16502ce09ea64bc325192d3d660a08f57816a048a71dcad100720efc1fa8e3a9eab0f341d64f53875a048c33082ce9e3b02c478e4f519cf61e142ee4f4f82b2107c0894f4d8aa207527a5c3cf013d3d26023804904f5370e1e08dc2946f058451b4f47816a3cf471b4f45820a0102798c3631e61205e0a088169e8715142b34f41875e1a6c1f784629e7f155c7064f3d88c6048c79dc3210fbd38260db8e089e73)) (q (ReplayFast.packedGroup 6 0xfc01790f50ebe3aac0828f6921fa03b6317837c80cf02ac68d81fd10020f242dd803f038a0704076806706f60de42f580f31bd503b60e081c50156346c0fe81fb10020f241b185bb007e3aac3ff90fd06fa18bc26a80eca247077c8534f21875e3c82890c1371d9143c61cc90f0a23f0eec88ec41f0ef13d8e20b85511ec5446e20d84171a393e3e1e6803f01563e3a88cc41f02b20452700c03f015600bc7005117848e092417f5115849a092409151138b721abc2385111886a3c52887c1631de144361ce910b87561622884c38f03b1441e0408e8b87763a2a847cef10282423a882c7610f61440e1c4837aa2030f3405243a587320e942c450ff86fa43f631880f304f543ee2f085ed09ad0c0617c8119060143e634b8ffe9f9718bc7e544ad89e612b2021c3c3008503b601f880300ce03b287bc61509ad43d6081875ea10302ac0504db9826636e27b0c3bf1ec11e5e1df8796a0130eec80450698836420280ec02720d13fe6017901c895b07fc7fc436186c212b2871c4b70ac142ce1d990e2a15f0c24859430f861e42ba274c50b09d13ece1e38fb29c57029c715500d81d64032802c30f2009359e1e78d668fdf142c3f74fe587623f9285dc2e7217543ce37b864481df18c40774d178c1e345a878c3a50b0d43be2a881d8a14f0ebc85350ed8856329a6fbc551010237dc0ec50eb867e083a874c6a121c9198620b846e8ac319842b050e79cde11c2731ce630b653bc60a08ef0a0c70ee483150e58856051c23150e383c60242870c3f5077e11ba86fc29f0c8143761e98e891fcd436e09b8c8ea1b30f4c7c487a8a1af02f401150d580661d2a7f0c41d0cfb1c7c409867c9e0f0d947834f3d8762052c05a842b1e7a3f82869c0a9202d36ce09e8db2a19300a486450d1805206c41c850cf8c2218f2866c54b03aa07bc68d50cb86ba105c1df8778a19306dc7e050c780723c9a810d0210f51431605a81248ffb105c7b145bb807e02ac80b42e185c21ff22dac5bb074a16d2861c0b502393c9e1df8f269053193c33e47478e8e20a2860c5ff0a1e42fe14486368ee319f43b888188b1718442c550bd8c120942717c5311c5d42ee14690b98c32096237cc6f9053238123b8c77104a142de3278e7aa16b0c9c36850b38db242c63248624a15f194431242938c260a4c32150ad8526184c12c50ab85e2118a854cdb10ad1429e35085869f270d8c1b29050908f211c0114e8785321bb47434e25842638940414965853609ea19dc2e906a902b66c18965015a0cec6408f931e6a332a82ad05501053e4e7c98d82a14b0cfc84fc3d71da6083a7c9cfd112cb0cec64083b912c902b60568d8c92cb25946bb40ad9b06427c19d8c8107a61ea43d387b10fd6266c39c87a1185a02b46848fe7199642944b28f771aee365420b8f92a14b427c0a9833b1e1e3202056c33b190202b469d841b025a10fc04183e7199600b4788812d20fa41b40ba8d59016203dc0a480d6a1470834142820ea13f360c84f8d9ea14301cc2998070a13f426c70780ad1c0e34ea84ec02701021fac84dc7a91fe9426634f85f8a12f3fd46cf50958096008a849c13d06993f2620d82a51f9142461d485bca11f058405a8f529daf02c476b508d866a04e478041d78aa2075a842c7ab1d063aca1c8c03907221fe238dc0af1a350cee0568d3b182230346c1802903620f6c3d487af0f561d3c74f8e83042641bc028833b065e00d401b818503121c5c305871a92cb25946c180a7210d259668d81ef12ca0dfc6cd8d83015a34ec6e4c1b3134f08343b38e9f1c1e1ebc4b8c1d5071e0f524b2cc0f005e1ffa3fbc5510b321fdc0ea459d80961ebc2ce87f5072a165a4b1c04500e9202e1f9837c815b360c4058ccb12c602b41ea4963877a0ee46cf8d7702db07fc0548d1a815b05b405689631b4217441c449639016332c05480ad12c605b44b887b1185a1e9c4d38d59067205dc0a98801070a052c09e85c71b1a34246dc8d9e92c702b44d38d5912e2202c665816d12ca08b410c89631a360ce41c285d11b4102b64d38d5912e2202c6658d83015a04f40a58d091b1a106c1ed87a90f4e266c22086711b4217246cf83bd1b730a942a88dc8815b202c66580ad12ca30dc10c83991a2526c633889af87a226b66dc8440934f202c4c98cca933f14941ac499383ba05244b2c03112c925c64058ccb024e00c44b2822f03ba38c46ac81391b192596054808c92af0ea4011480ba116360a1dbcd771b3e08d60ff8d1a82db05b4054816d1b06332c11a8fd1076e0ef41dc8d9f1aee1724405804b06f236846cd83f30c6a03fc1ed84130f661eaa11ac0ab190105b64d38d8307b61ea43f58235212605b4640803f00ea00b4848416d9b060f6c3d487eb2126423c6c690851b3617446d085c712ae267c19c816d1ab225946da814f1995255e6c183db0f521fac84987a70f261ebc3fa90851b36171c6cf83bd0ba208844c98d1b1aee00e41b885951362423418e83cd0da105b66d0816d02e225c44ab903f13621b6c36c89ad0c8a26ba849c0a921232054665508fa10a366c2e88439094d42366cf89b1207e028c0f785510b35405e0ff9016a10b360c8429086a1173f3c1ed508988a20372842d085190208d401680ad007e01d2842cd83210a02a4843c3db1f9e332a842c235036e25e2704c0291c11) (ReplayFast.packedGroup 6 0x3dcc0558e311ed200bc033803f0b762c4c4018b570f2a38ac04e814902a63d9c0e78aef1c0207143af8b0f018e03242e885250a5e02b44f38d5523de36624f3c49f13cd2c4e09e88031c5511ce2398f6900ce16ec5898cd500561e7c7468da4962711cc589806719812c4e2398b129d1704a4745807e96270f0c01580671d1a35ba239c473162632a4661803f0156200c050809d079a054c663841f22c12c4e055803f23da331c661880307ea02740a9855107820d747cc8b13234e3312589ce150f5e0f620e7c50709be0e040e74795878235fc6c18545162511ce055803f100602841e683c108e6154401587951d1a2c4a5abc0ab007e200c05083cd013a00bc033901902d20e040e290f496270d745898d0288e702ac01f8803014202741e68153078200ac2a8879508e63a9a3cace8d1afd11ce23983c11d1911ce2a883c106ba0fd47cc8d7d1eb20a8c877875b0eba1e543e4836d0b2a11ca401c02f00ce00fc05581fb03fa3dac0e28803070247f2577cd751b26362c1ae83c11e35073e03a81cf16ae08a457752038aa23a9a54ac4c51529480645781811171441688283d093cf0fd44f38b6a81d703ac2024e6f9cde11ca8fcc4a516f945ae6d88f42965307748b547c38f8614424f3c3f513ce060459447c38f861eaa3e3c3f502b244f420f812b0f8a1f1c39c879523f2044a7c6c3cd1f192ea65d48ba704f543de1b3839b0752161c87b85849e3715441fa8f9896270fd478d4b0f807e02ac0fe809d063608fa54acb0f152a143458951f18b0e160c2ac84d6934b04dc8f845eb8bee17ac4d251ff87ea0db27b5d0f51ed5156e2ad86cca3fb040c03950998d42475a7b7cf6f21dd1a3634690988a7b18ac31785df0bd214f25adcb5b16ae143455c4115822a0e540ec51fb85de036a8fcc0071e4d47de80781a104f547d60978084a2130a9488444d589aa0b3c3ef855b0b012dc63588b70a0b3077c82c51f38756118a8f8c1291a513d1616e80dc86f30dfc1bc41c18b9a07022b7c6a10add01e601780751e8a01e201ec36f007a1c5a8f7cbdb1f1f36c47fa4f699f1e0f3413282611ed147b61e68163013d08ee6ee823aa3d73814320861108c50d261a4823ea397091c8e54e4f825205d4727807ea3d31ccc70a8d1ea3cf10dc1d64bdb8cde46425eccbd917b609ea29ec4d90a79479631685b4a3c7007400980dca3c319bc0978ea8a3bf1ea47409190a3bb18ac316871092c70dfc4b15049854a3bde09790491ded476e0258378a3b304dc8e8c66d08813e5e8e881591f2d475e215814708c13d1e0a0842b1e8d3a267448db4a3ab0534059431588620c5281dc14d20753f863fe8fe0a3a710743bc511d877e447273ac1291cea47460948f4ea39f185426c51c7877a471a8e6cfcf0ff1472e146827aa3933f343d4425384a603628e3c5450b3147167748498a38745e47dfc3bd1f7d47066d883d0a37f07d42a88e22a37b137c4a051bb8cda38f2648c677192146e60cb81caa36f36c42b651b586320d4288cc54b03b20a8c7ac4d118256446468891569e57381c6db8f2aa367186c1f851b18a2e0df28d7c70706a946b61fa890ca3570fd41ff890ca3530c7436851a79eb2469615190eea347105c7c44fc982663f228d0c1391475467e15290eea33b056420f8470a33713ec1be5199825644661529118a31b46641ed450381de037406b82910a053a86750918ca3331eac74181b11d65465e3338e3ca27307d489c4a25854a04ac51250478066411a7d4c4251f514656279837ca32719dc8c8c5450ad1463e1b183c9211d37b62e28dec9b9b19dc09c8dcca31b0ec40a58462a317452c0bb518988160db28c3c3351e553d5e09e8f56a18343048c2c7db1019460e23e84a4a30303843ec87ee934f07bc4d34f9782ea02c47cb517f9a3e344a8bec41721c145ee35785bc9e37107c78d913ca2f3106c815517787e2036a7bec2711ef945d620d8e22a2e70cfc0bc517187720eec6a1516f814e00b41d88c37012245b60a781e6a2d7052404640b3805e040c05980d6a2d33fd48b3cf0d0f51459608282532081458e26e9130a2c30f643d387a121c1457e15181daa2bb04fc091515b87ea44f28acc0e704f5455e0ac9146a2ab38545195153877a3fd426e87af0fea44c28a8ca371de13ed67da87a8a29f106c3bd4fa781e605a23f9c37f0fe63e9c1bd514d863e0812898c5512261452e0a98dd4a28f04ac6af513b82ce080c4155125879244923ccc3cd02c61e6409250ab8836451a74bc33f22763a5a79ec2b1027a0ec42158fe521563cf28a4d13b0ad9451e096843e8d5b005c1d881450d5a025c0474397872e41aa8a2d0cb0f6e41aa8a1c41b07a640ac3d3514187a644fe6e287a683af04ac15281d70e7a446289ec159083e11ba89dd13b04253ac683586771d6144ee7408766a2730cd4152820f20921d9289bc7810e2d44d605a813d01ad04860a2842b02413e6620b8f98a26710c48624f7b9ef60eb2898c1f50b3144be09e90c2a25b0cfc10950ed876243b2256c5570959423e215908e9eb310ac7ac423d83fa028c18d823ca10300fc8404f8d808e3e32895c41b0262110218ac163062a379a894c39d0756161a893c049192d4496317863100960df22b7c3af0b0615bc2c444d583be0706350858280cf019c0558d1b03fa07ec40083c906c6)))) (q (q (q (ReplayFast.packedGroup 6 0x3a2c5c64c47877609a4136846702d2105c5d28067172205646238b8d21b61f148704c4786ba0da420b83bb07b23f743d487a70f361e4c2a58c6497232e9c7ee8b9097df0eec5cc8fdd17652e9605480311ace20045878b290ef62f54614815d17d11dee135826904be09b41ae83d1188e2fbc3bd8bd89743019c5d283d1173127c65ef8ba113e20f643d487eb0776019c6388c7517463f9c5e98b8c98eb266c3f5841700ce41ac7c4800518ea02045c64c7197be2e844f883d90f4e1e4c3d4899b082e0eec7ee8bdb18e241ac63a8bb306ba3e2263ac0a900622ca45f34c7198ca02a409e901f181d31965d98bc307a2418c5e484dd18b707fc1e785570b8616da5edc24b049a0d8c025802300622eb25d0c2491eb127c65ef89f1177202a409e834d073a44524f8c067174227be1dd89d5804e3a324e7c24b049a0d8c73f449786c6011424b4799814e0d323bec4310f311c3e2f385f707e1018e0a384fe80b7016c0318eaa8d8b053417d4691820e035227fc42b222913a6057803f092f00bc755449181ae0a4406e43b5875e3ca434d8582868f133c790410d87a20d1c0868497076a3302211c3bd1b7d0ed60338c77077a3f746b8910f1a020f540948e88866303fc7c5428599ba0df20aac12d228104361a383d100ce3f3c24b8c4d077a158c2c6810d076a3fd43d387ab1d0605546628ca90836450c31d80050e95055683d81632266124441585ed1bb504361de8439221e2ebc5d58ca901fe0f4c3d487a70f561ec47408e83185a015c7a18155025600a40da81ad099213043a59191006a18ec2108423021a177433e817906621df20aac17502f613fc0ab8155050a13a40c88eea892f0d1c24b83bd1ee1125e1a38fcf1fea1e9c3d58e83092e331c66284170c761d2c002902a8c77002481544979fea1eac74187a70a8a331c31d8ca9223e001424b463b9fea1ea470791a6868f0f441a38d6e8ad73bbc6de4347868e019c63c42ad816a0ab48ae4445827211121a3c3471985158610b882a89ef03fc0ba84ef82a6347c415449780121d2a005c41f1cea0f0c03f800b1dbd0d1e2a283471afa03fc7ed81370e661cc470a8eef02ea054c6eb449187920d8c2188163226615841d643478a8a0d1c6f98d80868f009c62d910f1a0604a403f87311dde1cbc3d98e830e663a5402583c90a8a125c07f8eb3068e0df41f984910ba2361c0bd84130dba3aa2248c04b07920df41fe81a917f6019c8878d03025215142778d870ad6098c0fd8107105627544f7848b0b2a27c21a3cbfb00fe1cc477787331d2a10941e491250a8a0dd428e84f709de361c24d834702ca1242277cbdb02ea35440a9814d100220ac10b8a18868f126c1a38c6509dd15ae02583c906fa0ff424d9125068e13bc333863b0a7212ec2b5463b8792449431d86e31eb63be2277c7130e1e18ec362827a892f009c0338c5b221e340c094807f0e623bbc02583c9224a15148ed837b07fa0fec27b84ef01fe125c0ba81530447088c400449780fe1ccc74a86911aa205344e78497201a3b842a0469197f647847548d870cce126c1a3869098b7009c6388d03025201fc39585451afe316c6814c719eb20a8c0138df698cb199c75b4c5b9bea3d940058f4f1a05119600484648447088c4154411884a0fcc23e8caf0821278e1e489e323b513fe7fa87af0f6230b43fa81752296471a259c4b309fd200e30e85f88f4b054c6de46918e1e1a4466a43d1a0323da440183c106ba0f4401880a9161e019c2a88e31193e2ca463a8c5b0f4a319262dc03101522c3c03385511c62327c6d980b5027a328c1a69009073a38547b743d187820d7401880a91652019c83283d10f4e45e46df8c5b1ec636cc6385065815238c40338c7a9f9f3f3c7fa50199ed240644015031899e40c280cc3c11ee3019c7e88c4c9ed33f5c4014f278252341278dc3a308c538060188b289b7f19dc8ef83d09b73058c0524da5875e426266ac6bf0bf1307e0b1836b94660dac80d4b0f87663dc23d2c41b054a1e943b090ee9007200c6c18b0f17a702a45b8c3b303c200c40484b0f961e330a5abc2a31627058c8994b0f80ce31e40148ad11c761c8c6bf87eb1fb635f48878d0302520212577c0b522b9279e20d812d23a1200e1e0835d00ce31e42dd8cc3015200c47188b291afa354409c8677100635fc6d9914f1a0516ee01485ba888b19dc22248039ec61edc7fe45bb8e5a2b421cbc0b51b7d02ae0008f2680cf019c05585bb183502ae033912517ee0f041ae85e90bbe00fc055839717623dcc60984d90a8a200c60383cd23da42045e981ef1c46106c7188c0290072ffc7b98c13224a2fdc1e088030f2a302a401c467224a2fdc3168631038a3f2c2e883f5094a2dc460f439780ce2ffc8928bf701930f047e840678b76032460b8397019216ec0338d788f2b152c2629064872f0d7406480ab0b7600bc7b48d97077e1e546668e311ee62ca46c78d9f1ab6105c2a583968f2b16ec7b48d971b0a11ce0159106819300fc05580c908e62fcc1b18d1b1d5607bc012802d24062eb2239c03f01560d741e0802f1d563ab41d0908103de15442398bad1c62023c600813d22ea2f42239c1ef0056480a064c0ab00ce00bc7b484731c623dcc59480c90f29057620d815d0ef51e566b98d711aee353c2a28eb0839f36e43d340c988e6) (ReplayFast.packedGroup 6 0xd1e0149060837306e4826423d899a0d1a11dd017008e07fc2e3823d04752f3680b804b1e312f2680b8a391fd12f0e1dc8fd4977716cc731878895e70cfc6ae43dd88fa0f72575caeb15e610245764bb99e2e03525dad1550e652ece2d583270d99006600c801300e92eb610d82952369087610e91b88b5b16b40d184b2855b10d41564ba9814e41fa5d3d12908c12e961e585bd0b6e1b042ec4ba383c63e925d0c1e31e6d2e660a4834c97230d8c1c0883e971b0f4c3d4899b1d0237325a2cfe70e661cc474a8e1d1cee0e548ec4b298f4a20aa56fceef1e012a3601f91009513067c25a850094f3053405a8f451eb129d638185230c7d27c631384a9230103a687885b881cf039c074809e939f26dc4df8409136526762128ebf176a1e424cac0a1064a027a23fc47f08ee0eb24c2c3af0d2a40ca4acc13100fd255630886408ec31d840ec46c5804a2fea2facff320c517ae18b86648b5f00ac6f9838f1d1913a602583c906f5125e1e78dbb1bcd09361e58f128497092c126836321290e462ab83af1ff50bde0e58070849336dc106405b83622d12012c05b181e09241c88025040e0bdc0578d1b04be09ac0e48959102a1fac3d4805b0ff217ac0f4897485ef256440a87eb0f520bdc2a58df31812401c3fc8bf285ef256401288150fd61ea41ec8c05049200fc1e680a502c62f440948f03182d09264ac91e91029016e772805a8147019402e802280c70f3c4ca8de680b720541c8802500c62f3402d8bc9077a07d4852405b872200944aa826904be081c0318357179a0cfc02d82f7014602bc01f84971bce2ecc0a983b907aa34640bb40a3879e155c2fa826b1a36268c4d080a30b7e128c24085010b79016e012820704d2097c031835700b6092412386a10d89018e17b805b12aa26142748063029a288a031c39100b613a40318ba7130a0bdc134826d12aa00940fa8bc90aae0f3c2dc86c1177605a40ac814d13ed13a64c2839112aa00941038bb909d207d45e48557079e16e435786c117760eec20b83d90f4e1e842d78470932b3bec05144e9919a13a44ca4985872200942e09169179125c60fa83d30d031ea427fce0f1e990bde134825f04da016c1c889550ac600941038249048e049c17b8439075e1a8427f82fb174e0d5c7d48bbb02d2056434085c10e0e2f240fa8a748d031b5453c8a8715161a04382828315110bde134825f04da016c1c8826b004a049c4aa8249049a2ee40968ba922ba04741d183ab082a10c40a98bbb07760bdc5e683d90f521e9c70787a11c0e11c45e486af0b8216e217bc025040e016c17b826904be092412386d5067e0d5c25182fb0af22d0a4aac95512b30e445d64955902a07bc39987eb1c2a1ea44b847c59da60f6a3cbc0ff12b11df61f4878c80b70e44012820703ca2f9c0128391040e09a412f834f066a261445980af00b62b7a3bdc3af029a1a8421284628eb323742f8c2bd11d90e461c880250be200b4103826904be00fc0538eab21660d3c5f38335107917c61c88401005a00941038c0f17e6152c1dc803f014e3ab47558c3701220e840f38ef50286053c0a98bd102aa30021c8cb95004a0e4412f826b040e07240d885f08da700c40a480d48be3097c13681070be10e461c88089010e1a4612f826d048e093434846ab8492093408e9115012e0e9c75545f7866a22ca17bc26904be092412382f705fe1a5c1ab439184be09ac01282070392092c1268b95036200a444783910bee2fca2f8c0ff12a917ae0d88b98880300b44e740d9829a1a8488b4025880200945ef80d9175a019c5ca82491eb217ac5e845e7875e3cc206ccbad0bce019c1248b95180a303c6008b13026e3f6c5e8873108363bbc70e8441087e199c1f38b9504be09b41248247020e036478081510656077c17c45eb82523b946da45e7821a300403385e704be09245ca8c05175a305c7ed8b13026e07fc395873117a21e4c70e841b225647443338677183a2f9c2e4834b0d8216d438584dd0c86418c2798bf2880300945ef8249015210040ff8d67202e346c0a9800f0bd61df460245eb961e17c42f38e3116521aac2f58bcf17d22fb45f583b90a961fe4096913e8bd717ac5eb8c3b185204ac15287f9206a373a2f5c5eb054a2f422f5c249133a19dc60044018152092c124824d08021df462183d10da63092200c24b049a10040a985eb0da70d8c2fbc04b0062008a2f5c0a90bd60f445ea8551077a38c40aa8c228bd730ac1dc80310bd510060548801080230ac62183b9079a027c00785eb81522c3c134825f04d609b45ec8e31165230fc20d877a880302a440083bd07a22f547188c2308362e92012cbdf04d209b423389f102d22e4401280a91ace20047188c3f07a2308a012cb9104d209b4233816900ce092c1268bd108022e342f58ba118ca0d8c0258025004517ae094841f02b20eec03381ff079e20ac5cc835d0bd617dc2dc86af08e2323c3e245f786ba150c88e8dde8bd7170c1eb91c91745100620f81590eb22ee420087971765100623385f104d217dc13683c900962004111882b03fe085c10f86d3179204345e18a8d179a1a5420085eb0b061c2c2949052951b1ac45464759804e39d409480070eb12e46134826d08ce05a41dd8067082e2e946238bef17220d8c125824d0096008c012806718ca2f6c1dd8fdc98cb)) (q (ReplayFast.packedGroup 6 0x384c414824705220e94886896712e70c6c87e848f02d1259e0f582e705aa0b8c0308e131e720aec41489c10b063a242b1896712e60c344cc49c1874a160c2b182910b9a172c1ab830306360c644df8f1712cd26fe02c80a492cf25cc4e089bf1332270c08585fd0dae2fba414c1eb05ce0b8c2c18707094d06665028960812709dc8934061819e07ac17182e50ade0b9c2c18061046e024c2e6834b221a0b540cc896115de129c4b38ce8833301840f582e305ca033c2b782d505ce160c11b80930b9a3a241a58199221a257c6dd8aef094e27cc4b38cc5025234ac4c64061819e20a414881eb05ce0b8c2c1826f06ae280403082e50ade3a6c0cc806b0b961c0c886895f05aa36ec5778ab7142228166748a03825a341a500c7c1015d20a60f582e705c6257c1d28291019602f4024c049105126ce62581b7196d259e4d98966905309bc13b882893ef339c0948d2492bf0e6c1d485889053403c050459f874a3bec8858494833307ac17382e30b060e94137819703320284034859e8bbf1c1c1ab459f84660a441ab85cb039907ae76f829103d609bc1a742ab861a0aaa1a6c2c7105107ae2ef85070526177c76f81eb0a0e0a440e541eb8bbe167c06381eb1dbe39941a6895f00d602ba4f9c9f31412295a4f9c9f31406142450249f38a1a143c52a45e3874242422efcedf0bbe178c06381eb13e61bf4526409d807e02724f9cedf06a9178e37f83548bbf42b42f180c703d6384c2ef8a511dc2293a2efd0ad1596384c77585df06060c6c0f5859f018e0a4450e85e314423b7c12c81ed06aa17ec38485cb039628a452889f3149e280450f8a5293eb119c0758a468bc7031c0f585df06363bac7098edf159646bc1aa86d50e0a288c14880cf06063e7c52f89f7145627d452c8a4314ae178c50f8a0304c201bc51e49f78606297c3028a5d145a27dc5308a1f140e0984034896a943f090c311818f051242fc40288210eea056c8584a1d83d6031c76f8a15235e286250dc069020d284e50e8a13143e28345058a1b13f2181c36b8d1f100a42fa4b6c5290525178e300860714c5167e0f580c71e7225b476f80cb1d8207ac0638f3912da3b7c02c85e301960e6c2cf496d819e407c85680590bc63e4c6e64969947e29024afc96912da143c4af47478a0e140455b434d94b628f20f5c5df06362b2c09390c3019e3cb476f83550dfe049c3a38e7f073e0ea41488e131dd61c1c0f585df1f3e0d342f183550e0a1c1c72a805904c233f23a3c291019e3b7c7098eeb1e5a0d5438386ff03d61c1409385df0e8e3e7c6528b4f1ab20ec48278c371bee01a42a08b53025634b2652c3b30b011d1e14880cf1dbe384c7758f2d06aa1c1c37f81eb0e8e3f9478c47479dbe3e6a0f5c1270e8e39fc56785b903d63e7c7854acf87323c6a0f5c1eb197e04ac6598acf026a3292659c135196532fe6978acf19fe04a465f4b4f9a5204e46ac4b47968e10ec5a74d299ab204ac6944f2d824e033c7458acb0bbe0c6c861812708be3c6678c81390256341278ccd53025a33da67ecb530a8233f24d9c9b3138134ae69386351a553bee1cc839d0929177e14885df23953bae76f829106320d3a6dbcf4b0409178e14882591b6e178c0bf4ee3863605a20d0c3190342472a770c6d714a53b7e1488dda9da701341e3919a9d7f36ec7094ead873a3d5a2efc5df04b13a2e14890b89d131c0c3fd4e7f873e47ca24cc499094939ee32086f90e0a117a3e6ce7b0f9a356273dc6710cde363267ece7b19fa04b46b64e7b827204ac6934e758b0e44a47964a3f93fe143451f4e5580be041a727c3990746385e23184a687cb0f9433285f89c2718b418e91ca9c170c6431781a3239537de0358de497032e044a44a5b93fe143c5204a0994b6142c5044ddb80ce041a6ddc19f1bb52e0628788a495970a4418b8dbb04b10dde1bb8acb1701377e21d891c9bb706946db49b3887626ca6ebc409108537364398871081221ea6dfc317059d291e4f98a4708d6294a6ddc5e1059d36de06590d6832b06640ca4d1f8ca220840fa900a9a33009c7274ce58b56081266ac55f075932be771817499470f643d58e831c2d327e7318ffe8c7b18f4672860d0b0130be7ed8137185d259601680a7012101ce1e7803f147201cc03a899501ce25920cac1950045323e32d86ca98eb0f3c7094c71873e3faa632c6031efe311e7ba8806988713146c547c7877e1f1a61fc2a51a0d30ee258817e974311f47b34b7f8be617b421b4ac98052386a563c5e10bda136225bc02102fe17cc2f684b723cd10162f985e307e10dde1bb8ac70a122b221bbc50f0a1a2dfa07ac0ef00460ddc07a84048f8305245d04755957e0b3c05a84351ea509861378261039106260c487551bf11d863b087c0985704b47394c29805200247ef456b8ad61cc2612d02b1f7d308e8b58ff4978700e45e14c1d8406379a5d0c3b317411cf66e7873d03a530061008a3697df193c33d8b6f1cf52fb614790b8961b180c72a8f7e94df2c0c537846b16192fae1318275020d2fa60148e0a8fff06c40d98c728383077c0e0424b84961ffa53ac29914e92f6e05a8f7897b3173c82c43618aa60d82356c00f0d590f7607983dc97af0f1c81e4bd58ac62d7a153c243054d16761e1859c97a306c46f847f3808a1fca2ccc545078616625e7c80f0b71) (ReplayFast.packedGroup 6 0x15d44cf453d962a29cc18d8357046e264229dc64f0dae400c4098821061e119c25244a182fa033c1d281eb05c60b5415d8a9315fe2b54144864f0a7a2c0436b853b08721284096900489431e04411830f08ce128229ec0cf03d60b541718ad504860e9457f862302fa0aec7099011068a063457c8a6d061a0aac07291368a77033c0f582d505c62b5432783a515fe17f40be82bb05220d34409877f0556041c3a38a6c896b2a3c2cf8a64868b0c7424086cf055a3b8a0bec54102fa1bcc38386d5019e0e940f582d505ce0aec25a8345100a1dfc410853b08762e2429e8b3c8a772da45968651200a0c3c155810908ce3b8c54044b5970e10ec5b243458a8205f438381eb019e0b9c1488345096a10ec5608537169112d63838acd0a6e2d721a2c1eb05ce033c38385df0a8205f437983450daa0a4408390bf0a1a14ec21d8b49096a2d8a29dc6f30e0e07ac1a286d5019e0b9c29d8b668bbf18042fe8b668a831c1c0f582e305ca286229ec1eb05ce0aec32882ab200a0c3c08484671dc62a2a29dc1eb05ce0a4430090bf0a1a2d745c28107096b017c25a453780de041a1f2d005061e04242338ee282fb0f940f586f30e0e0d1406780610c3a0b8c17282e7052239fc24d8107214e05f42f484d882fb07ac17382e5159e39fc05e80cb00c21874148824702fa28d441484d287cb07ac05e80cb0de61c1c1a283a500c218741718291020e262c035806900b212d429f8b5b187205f426b40e99f2603a21d2c1eb00c225b430e8a7505c62bc21bbc46714de068618e86ce83330c640d0900e81d30d9c1cd8e7509b101e62ab80e880c3033c1d281eb05c60b941738291048e06641f2837700c215bc2a0853706ad01861bb81eb05c60b940658079012a0e6c320819900c208c429e853a86ef01e432080a903d60b941f2819905ce0ddc1cecb4714750dde1488107052219040f583a505c60b940658079012a0e742a083570e0a01841bb82d515de0f940cc806916a6280c5084541868a129a03cc3e5033207ac17182e505ce01e457a8afd0876285a03cc29103d60f940cc8079074a018417182e505ce091c66590370ade129c1a583450a6f1c1429b4049a1862bbc51b83a3074e01221f2c199019607ac03c83a505c60b941488cc5011a0f94083453b833207ac1a18231046e472c6dd853a87cb01a479943778e0e176203cc64100f206641d2806103d60b8c17282d50522032c05e8a1b06ee0f9450889a521862bbc04b84991eda2adc09b8dd887cb02b42a043778522376c0cc80cb03d602f432083a500c20b8c1728291142204dc1bb86ed0a7a095c03e82e505aa091c0578f272186177c1f246ed83d6095c05e80cb00fa0b9416a8291048e30e46a58a0518862f4486183e5193a177e18d817c86ef0a440f582e505c601840cc80790c82032c5088137017a0e942838b5306ee095c03e82d5048e02bc2ec83451e4e05f41f2409d86360c6404e45378bbe14da320c19903d60b8c4c3459f8c9e0aac5b7834c80f33794309819903d60a44149864100f20d1438186ed00d2016425a853a80f3184c31581eb0522091c1498641068a041c8e581bf00f106660f582e30332147c6fb898a833306646fb83a503d60b8c25389888adf2854585843b15f506666fb81eb0522041c037805f033213c6171898887cb2bbc1568f1486ef18bc54a8c3c833307ac14880cb017a0d14379870707ca12d41bb819907460e9c0508c0b201d06660f582e307ca12d41bb82e5019602341d282d515de066225ac1eb04ae02f406582d505ce091c31791cb033e12644ab86651e0e36ea1f2c1eb04ae02f406582d505ce091c29c8fcb239613c40cf849912ae0f947c98dba89330e9c01143a583d60b9416a82e70522091c1d280cf1cfe3ce424c8967074e109c214842519ba1f8406580bd04ae39ec2cf8707068a14dc0378e550a723f2c01184b50add14de2a08deb0a6d167e1d2859f12cf07ac17383a5019e0b94231839b1e722b3c14889670936032c05e87471d9e00fc4b980a4930326044c78983131a25bc4c889750bfa1b5c50f49738632403a4b3c1eb05ce0e9406782e509323ce45678e7f094a1bcc38383450e0a20a43178fcb00de14da414c1eb04ae02f406582d505ce0a44123817d0fe603ac1f24499817a12623a3c31b0e8d126614881eb05ce0b941d280cf093218c47c980cb05aa3d641718f39159e018476f89671dc603ac25280450e0e0d14807882892cf126c23e83570bb20c64414c9bf1315126679c849900ce0a441d2862b04ee09cc31785df03960ddc6054499874a126418e8f3905221bcc3a3c06706ad12660f5825703d60b9c17283a5019e3ce45678e7f05aa0a44123856f019605f418d83450932167e21284a482fb0d9c12391cb008205f4011456f946a0f921d2c1eb05ca0b9c067845e80c307ac17182e500c2033c2b7406183d60b941718f390b3e0e94030459f805a3a6a1d2c1eb05ce0b54171910d15dd01860f582e505c6259c4b0896703d60b9c17180611c2620a41238291074a44341728f3912e6167c2c1823700d2016403589bf0632382c8e5835706f618c42f4862b0b96291c3a38c409333284c6a64967848e0a440f582e705c60e9488680611c260b5479c882912e6160c15d89c11d1228144b3806900d62adc70589be92cf07ac17382e300c2))) (q (q (ReplayFast.packedGroup 6 0x39f2145c6f10f0e0b5c11b831d1bfa063c4f0851f13b5063e18e86f1046e37f414586cd0b4a2ecc367878705ae0aec3c1835704fa0a5423f818f0f020c9420688e6831f2c9430182410c4609443b6818f154e299c54d8059832601620c7c60304a21db41208623091229f458f818f00b1122630182510eda09043118a7b0322016458e447f90ae2774192c5a108fe022c031428b8f0e0b5c11b831d0de21e0c19282830516275a192c78705ae08dc18e86f109121f8442b84a7094a0c9436385d48fc3103425384a508f61b1c47383250ba9122611b831d0de21e1c16b865b0bda19741ab82630f5a0a5453d8b310cb61974311878705d60b5c15d8237063a1bc43c18b25154a23a44ee8b370482064485e840d0eda2cbc02c8b1d0b5646a42ea84890af60eb23eec01f002a03523e4ca8502d6292a3d6c5a5157614141b183c50f130eb42bd85d48f0f1bc482240e38322189c3f787dd20ea038c072818113b11e160c08a768f070a3417183508f0311ec0d0477f8a4a0e023a3ca890a020d9c01147358aae16fc2d9472d87da0fbc39a46ed988636322f4c335026a38922efc5e90bbd1a761d18c748d171ccc40a42e7832e0b9a1bac6a1214e12d41ba4651898a3b446fc464196f22dec36e8b428c0328d47bd45f38b8640022f4c5e915ce1b5c57245e98db61b6458b45df96362ba436e8b188b3f47ec06b43a3884e0e8c11e458f884a126c4ce845a8aeb14fc0f1895e8adf185c1f8455b8d061a3c783454189be2402046d0ad101e0234482453f8d161a74783443d882e19b421e453d890a417229dc1e11d3514de2a28df289e302a458744d3871241ca241c3df090610da25ac3ab1e823d721bdc99502d1013602684fb06f512c626f84af83ea1fda124c2491c0d12862a5878684770f3c11d449383c23f92200c02b0e5a38221d2c38920a50dde1e585c11e250d1614c863e86870c743c44325875e0e442ad847e86230c9475a42e7864a456216ac61121bd046608c82ae83d7323c7308586838b078c0a786a1174d069e1fa8395071e069c3e4846d0b1e0f647dc836c834f1eb41ec41958cce3b1a0bec45307e1041e22883f081d72edc2008c2081d3432c39540cd8f8234ba065c04b0792440a05ec3c90096414c28e837c81473e3c8c8408d8dae242203cc5790dae241a032c2831619018674f912c80bf1fe42628fb480bb122c19480f30d9e17bc20340598622038c3ba401980323792020c4830f1100660f580190146018430e82e305ce01240208059131101261b383a909ae13642e583e48083010405184f103d501060308291017a032c01184b10032187450d806b09ae01042e584d88083028c1d281eb05ce1c2475f853e8033018430e801909ae07ac16a82e300c20a44032819900320b941a280bd0196033c02e80a3074a0b9c12385e90be60d9c2f684af096201243a38041063a0d0c011805f008a414424980cd12d227d44cc4041848e472c02081a680330a44032806100ba149403c8019046e0d5c1378c3a80f30a440f580bd00ca032c1d280a300ba0664033835706360c0c73e807909263e4c01180590a0e0b9c17182d5130101e6123829103d60b541728061017a019406582e705c6028c067806706ae09cc024831b1cfa117c30e8a1500f20164022808d01d615bc53789f6819b117c2b7837713ed01e624c895700461994783406583d60b54172829100c202f412382e705c618741d280a300ba033c065806708be0d5c139826f06360c7418c80e9218601941a2807900be011467d8b5b140a293203cc26f0a750196137827300ca017c0dd40658a7e12bc26c90f100f2277c4df896280bb018430e81eb05c60b9c148824700ca01a4037805d032a033c25080bd020e05f428c80cd09b2161c61d8956819b028c06783a50be603344e7417da3e20d62083c4a1032a0174032839b004614ec2588357038a135a051c0610c3a07ac17182e505ce0a4412380cf02fa041c29b80cb017a128425a80a31e7201a402e81951c2e14ec1cd802306ae12c470184d28a7709cc07481bb9876008a0cac26f03760d5a051c4b500c2041c05e80cb0c3a07ac1d3819509b217a425891cb01460d0c13044b583d60b9c17282e3019e0a44030817d020e12841ba84a6894308cc293835704de072a1f2c39b0b0e1362024d0c300920c6c11b835686eb39fc85343458f820d62083c1eb05c60b9408389611bee2842155c319043e0d5a0ccc31904420d5a083c1eb05c60b9c083898f1bee2bd2083c17d019e0e940f582e305ca0b9c14882ab11820d145838631020e393c06580bd0332263402c918301490d161d281eb05c6033c1f98aeb1bee2632155c4a103d60b8c16a829105562b6c547834515ba39f411b8982868b07ac16a82e31162181c03082bb0dae19248018819101242fc569850d08122b6456b8dbb06ea40b2155c4a10c0e10ec0f582e305aa0aec148864f05562a5c1a28a990dae12d480188130efe20841f243459cfa08dc4ba42ab8c9e090c3118607087605f4067806103d60b8c17282e705760a241a2830d05561e0c3c2881d069a19fc36b85630a76384c808818d0eee0394582854115d914ee03081eb05c62c544cf8af6868b05f40f582e305760a441a2853b0a790d160be81eb05c60a4418e834506ae29c411b896e8a83129c252847708c6) (ReplayFast.packedGroup 6 0x25b623d83fe92cf141c180836706c6250428082630c7e259a474c8e912910c06180850707520e6c31e830112cf259c4a44969853a18fa4b3c63501a5258e31686531e0d13c6482850911fd0d4e5d687730bc50c0610a850706a6073418084f1044a01b44248509109912361d483a1091a0a540cc85bc89e338bc1a9c3010a0e0d8c1a9850b070224421a9c50706c60e0444c43018a0e0c041a984f10602141c1a98367002a007c1b184d70c3a186c4b188d1070a01ac06d496381a618d445348d18a1a245a2efc36300da0e12180c21511a2345c2b9857709ba034c1d483a10602258c2de8bad0bbd258e28381cd0ee6215c036884f109a1b7441e43018a0e0d9c26b861d21f608540e688d11a2e15cc2bb84dd01a60c045c8806d122e246436e848d11e90c0628381cd0752006c1d085bd032e0874101829505f20ae41808db700da239e48b89190dae246a468c507105308542eb44df86c62fdc26f8c1a88ff11fc46347ad86c634f426f8d308a8321b445444f18f5a20ca110c01b074208dc11080a086a70d9c134c60f09ad085610a882906c6019c2788385116908964888509122d085641488d111ce09a41b383a907360e844b182150b0a1f942c08353044a24e4284850b12923914452422592c609a41128d5686a720a4473836706c613f44a0426986c60d9c27e80d304be09a45f38bf31812305c1a983390a8108560698829042a43da4b1c36306ce13f45fb8c0b237a306a10ac36709ae15f4307821492af25244a088e98a1a229231fc3a9073639a431f860f0b01239e41485c306c60e0448a48d19052234242dc85b128923460ef8363070222d243bc8c111761434447486d912e1b74453485b92861b74480485791ea245c36e89188be308ac425422581a624e411289030be2252436d894d0ca6203c72687588be342b430688dd1e0e19642f84225844a42ec452883b83022372414c3630b9a019c1c18914842b085440ec94b12921b74481421580360e8410a822b014120264a686db12911f86294891481a70d8c06987e119b620543f587a907b636b23fbc2a502291f863f091cd1b0d1f860698cce8f930e6c1b383650d1a43923d6c50d109913c600d83a1043208bc05042df8e7e2394437859f05862fb446a40d39b0e00540698d3f09e20b7a3c4c8b3057a22ba3c2c8af11620b1446142df81a60b7c69f4781818e20da16fc39b002a006c1d080a9013e0284048808f042a0b7c0ee883d10763574160884f02961aa2069c785040e1e043e08d5d06aa0cd441e88b31aba0e9c1cd801f0af20224483886f025604e41668d0d1b22235479e811f01a642b40679183120a216420688f88f030d8c6bd83b906b636843c483d50f521eac7418781029e050c6c88fe31a191e061b18d7b073600543c0808e8f13081c3c285d50b1a17643c48d5c8f1f0e6c00a809105d2023a3c4c20705760cd41aa88f51cb214cc28e852f11fe225c48089050f0f43043f7478590960d8c6bd83b907aa1eac7418781814e2fa464246cd835203dc038465b86c60e0c41f45a9921a3e4c42d45a18c2a13422cfc86f11ca0b1c483442f879a10bc66a457b84ca39e21bcc04506f1147e21585e681a7116c0698460892f036c2cf90ac85cf0a6c173448d852a08cc73e44898dae192480143418f1e0d0223fc8d10dba233a10dc31904360d5a169c54b05a50d36096834c88ef0bc45f644038bfe18da16fc2df02310d0e14a8225069d0d061838340864b0a34171834e8517345c2c142818c1e29d20c7c42508c1038e383904480ef3d240524041846e0c7437887830f0e0ba4020807701c607a42bd8e9281c7022c7494077846e0c7437887830f0e0ba402091a90d9a196c2444059850242f2020c237063a1bc46fe87dc802308dc18e86f11bfa1e1c174878300ee078c043808b0baa004414584770685004637882370f0e01dc0f1831d0f060ba40088059011617642ea85a50b1a0d5c14c829504fa09946fe818f0a4a0104192840308fe038c56189d3081a2b1223fcb7513d210345b5440395061e1453443258f9227aa145ce93003e0352020c5a100823a4c6538402831f08dc37885d50b4216ac18e818f0082125a0c7c6f1046e0c741ab82991bfa2d2a04dc86910da060443b4077863a08dc378835704c6016405780772352081454640778b56018a02cc059063a08dc378835704ca37f43c382e90f0601dc3678487064a1f7474940778b521684363847f02d1016618e82370de237f43c382e90f061b343ee818e8023004402c831d046e1bc41ab82651bfa1e1c17482d700ee196c1458169013611fe78f8325811615ec0f4428b80b21e1c16b84810d8e23a40c740778d9e120424589dd081a2cba008c31d046e1bc402c835705321e1c16b80110d9e120459a40118f0e0aec18e82370de201641ab827d05321e0c16b8b2705d62cfc3048dfd05d209443b687d711de0a54555826304ca17b432e865b0f5a2cec0c7858d0d8e3a4c3f78169011615ec59c8097024602bc72c801100ed063e32d865d046e1bc48d4848d0f1101663c382eb05ae0aec11b831d0de21e0c0c7828b064a2c9c4778a7f167e090414090bd0eda11fc2f6865d0cb6147c590805916761eb41318e7c8a3f1bc411b85ab235212262ea857b1ea911fe5d986cd1642169459d80598c4e0162192c2370532)) (q (ReplayFast.packedGroup 6 0x182606980c9043a085469c8353122a16c610a821d1a720d9426780d307520e9c1cd8367003e14a429285871292252c36b894d063a39043c188ed11ba0b1469781e305d232d443c8523824604a4678435391ea148c294881c8643148c190421b854a33c2064c2150ee62f8c1b18d3117be087469c821b01a60ea41cd83391a5e0d4c2c085750b7e32d469e80c91a650d4e06982150ee6087469c821b06560d4c291c5250a46215a1a9c21d042a1dcc69c821b0656034c190c7e110390b863ea893284d30ea41cd836704d2160215ec015003e036a13ec8c311c215dc0c0893c84370854069821b04fa14fc19f8bde84fb0cfc5f1421b842a034c304833901a5066e1a9819b0c1a18ac1d4839b06ce00541b283a1003e381478b864504be1a248bb419b84360d4c13e819b043a158c1d4839b06ce0d941b1878906422d442d883270b0a14e47ff82e108ee0af4497847b124e10240838920857b24ec4a188ef11be12a413f82bd0c1618fa190c0d30336086c3c483211012229c299891690131b6c455853312350c861d4839b0b0a0c844a4478984360d4c069857310120d4c0cd83650c5a194c3628e6c8437086c0cd889712061b6629988f48a3715e448141078c2e041a1a9c21b0336034c28d83528a57254436c894e86a7086c0cd80d30a822294297889884fb086c0cd80d300360e8413e889706a625cc452889f0b7e123681f80a486a709f4452827d091901e6482890900f2240a190c6dd0db6254c2bc894c84fb086c0cd80d304fa0d4c463852b064211fa295c0d30a561e24469452b8db6233429888ce86a709f410d819b042a034c1d483a106a61e24295862b0a6214fc2dc8bdf03ea305a295c36706c614ac48189090d8a16fc1f0853f1202165460d47898c5a1c76362853e8a5714ac36d89490af22302295c94d0af223121a9c21b0336034c00d83a106a60c8405285270a56253c36d8933207e254a295c0d30faa1b7436c903f12a1149e0698907120a1b5c484903f11f909f610d819b01a609f428dc321103a14cc42b432187520e6c298852b0b010b7e1d3801f028a047a13ec01b074209f43ef8321014909f65f680d3042a066c10d851b05be149c13e8d2e8a4f1e2419c88e485bf2fb410a85790a4e1d6416f45279a5e1dcc481443b803610ea28dc01b0742079428d85271166230436d88b7118a031606280a48cff0ce4304c33f1a5d169673380a486a70ea41cd83a10b7e16dc28c858084370d4c14a821500360e841ab821b0601149e1d4839b0b0e149c4af451b87520e6c298852b0b0910ee1d080a486a70d4c24688a486a7066c10a80d3115222942df8353114e1b5c455889f063a1b4423d889d1cfa0a5c206885486a7066c10a88a5115208742b183a90736146c29182991146162445084a90c0a132c3e9881b06a6259c1a8435385320aec17482d710d22254327867f0876255444d419b86a6066c304871d0656169238ec0d3103a25a4452460983360d4c10e82151a72302460580d30a7e355c19b85a5914a0a54481419b843a085469c8c091816034c2d2819b0a7e15e46ab83371165066e2d2819b01a6087410a8d3904fb0cfc459419b8b4a0d4c13e819b043a085469c856301a615dc38e829d051e216c304894f120e24f44708603066e12a431f460986a616942bb871d053a034c30488fd0fab1b74498460981a616941a985770e3a0a74147821d042a34e4304836706ca0cdc338890511aa362c36b82cd058a242443788e508a61884720460981a616940cd83530aee1c7414e885b051e08742b187d511fe12a446a827d0c1218fa3eac21d042a34e43b9c33f01a51c761a9827d0336087410a8d390ac6034c4518541112e22a445087fb066e12a430288930c7f132c3ea871d04a116961a980d305320a54453848d11521b5c45585a5002220ca2d2c353052a223a246c579111d0d4e0cd821d042a34e46048c0b01a6123429f8d57066e16942bc888f116622ec1a98bad0ee63674456859511891696069821d042a34e46048c0b0a7e355c19b8903043a355c10a83a7003e0d4418d8317024a30fc476448d81a6123431f881d12ce08541ab448d83361694414848d0b4a087410a8d3901a60cfc41e85df11e9259e00d83a106320c022d2c21d042a34e4069801b07420cfc44b835703320c0618d80a483370854069836706c6137427e819b0a02098c1378301114a16944b98357130d0c0626e821d042a34e46048c0b01a614fc4c78d57066e261a10ec96712de25d42bc88c112ce25d42bc83010a0e08541b383631302143c10e88bb0bc7169427e421d8d8a034c4c486db130e263c451821d0bc6175a10ec2950439263e1b383630c5e140429f898d84c638ca4c4c36706c6251c0cd88aa930f0d9c1b189010336225a4c0c5730d8a034c1b38363126e18bc27e85010b4a14fc131826f127e0d4436d88fe92eb0d8c28383670602259c4b78975130213f42d280d30702239a4c0c3631286143c49b877f122525d64b789670602141c10a80d312ea250c42d894511461b5c14a8e7d128d25d61b3836309fa0d9c1b1819b0b4a229c45486d7115525be283836706c625bc28082631cb925ce45486d9115525be4b3830112de15e445d496f8a0e0c04069894512de251c36c8763120125be180850706ca0d8c4958cf9219e217c48f840b124a) (ReplayFast.packedGroup 6 0x32f40cd419986ce1362046c08d094e21d2046c01110de034c00d83a1011a066443d86db10ea21fc43c80c596a203120ccc875002221bc04690f310a6114443883a707360d941b191eb04ca3ba42058872811b034c1d3839b002a007c43e84630dba21ec16a8bb88023004445f808d002217c2064c6a301b9023600a801f06aa023419d82e312ce11ea046c8bf0023005406481a1046e0d540088fa5094e22da008c0c9034208dc2bd8355043a023403c80d3074e0d941d0836306760bac008830d0baa06641ab831b238a12920ccc2eb00220ea41d08297033216f428e88e6833302640cc82210dae222c432816b10f9088643d888902d6218a0ccc87f10ce05ac44640c9802a007c110823303320a5c14680c904660664146829700f20874110835501a6230412e88c30dae2314134c5ab0ba9097600a801f04b908ce03c821d04420d5400a801b0742007c052831b06ae37f414681e9118208cc461825d85da0352119c0d30dae22dc462822d8902129210ec21d00360a640cc83a10141087614c819900360e8411b85a483430e6c00a878f012208b41aa40e58c2e0372046c08d043a0394174883481cb01e40d08763011a08743c7825d045a08cc1ac80e51182223c28788b884bb06843b1808d043a034c41a82e305d6005400f884d109e1b5c42880d5052e39f2118c4811c8d08760d08355011a08b441a421586ce0d8c2f141a190960236046904500f222fc11b85d8811b01e404682e905ca068403c85d9117d0686118835903374804447408d811a01e400a801f033608dc118835903421fec747834483432e0449c419b8336023400d83a10342085410e835705560c0210ec36706c6098c14a850112ad085603c85d883431fec14c8e6905fe0c5c1ab419b80f208ac00f82eb05c60054729894b01aa034c67c8dfd12920c7436b894c811b01e4046819b045634e40d08cc9014e176463f81cd036222920d0c0790136394c43c419b8736005404a80e5999221ac04dcc09181604a409b8d071b160ab43e483ef1e0d0236195812705d20b6403c8d9b1b02152c1b18d75074e0d6c00a801f07720f5c3d487b10f3630b40bb8153024a341c7e6841b19923e946c5407981a60ea41cd8215043a066c03c808d1816302404d80e5063237f4134853f06ae0a6414687dd05d2161c2d5827704f9039600d83a1014201e410a8355043a02346048c0b0a7e026c1d4836700360e841b180a506360d5c13185010b6e16f400888b712be43ec24081a081370234072809b043a367410a81f50bae2332072c079042a0c64102826306ad023616b826900f2085400a801f011a0c5c16c847a811b02342df8079042a039418c87250331039600f826900f209741d4839b042a023436285bf01ca0b5c069835105021624174801500360e84052831b08f737f406a428187520e9c1b2801b07420a041ab826704c639b4102848d0cc90d462df801b07420c3418e8e7d04c608140508011116d0c3649889350dae24ca16bc26904ba1b1403c821505c60a344af835705030ea41d3836504e60c7418b86651cd909de46086d7118909a610a835500f109760468079033615e42b9860a81cb02343628079033618ac14080e50af214fc856920081cb023403c82810c561b1410a83a90736005400f858901ca3c1c308861306760372072c08d00f20a041d4839b0b120a6410a83a701ca0b5c73e866481cb0a641d483a71d0e17ac1a8408d87520e6c046858100f2026c10a836501ca1b1412e82691cd9097612e835484d30ea41d0827304ee2d8460d820503ea233212ec3a90736161c16b83a70cca0c741ab40e587520e6c2c38079042a005400f8297051a03261aa82e901a9023645f80790df2085403c82eb131a066c0d4857d06ce0e841b18539011a14147d183190f0623740c08938811b066c0d4857d1f9601e4175821507520e6c1b380150742007c18e86530f060d4412f82970d123b0c06d40798192240c0cd80c9011a2414144862301a6097403c8269043a158c2bc85770b7e241c47f85270bfa220447e843b04362ecc85a89010cbe11ec0c884a911ca23e4265824301c9023613480c9011a14bc47a408d8c56023438e80c904d2034c1d4839b06a61602134c08d04ba03240cd821d01a6302c604853f061a23540c088ff0aee09a440e430d81920874046825d03c633241d3801f05b60bbc43781230252341a12ec0c91165023606488b3042a02340f240e5861a1f4c072825c84370d9c1b185a71705023606489030192066c10d808d11a90b7e6a882a51a05086e2bb818111fd02360648579120e15dc47f8605033608740698363215a023403c88e50486193c47e821b06521204293805d157616342df88f9120227c46ba83f91b25086e47283a7003e2204092873f0b3e21bc0c1c10b19ed026e064819b043a085406983a9073634e42d8851b12be16042df8d330136241c47f8181030623542918d2f215a19c42938d350aea32d404682df043623922bac3631f6234c2291cbe317be0e9c00f857505b60bbc65a852310dd026e10a85b10a36257c5f18bdf033606a41d3801f0c1215d417182e905ae32d4291809a8c1308541aa451b8192182428d88b28c1742ec9004609842a2f7c5f1853f06a916c62d885730afa22fa2d8c215043a34e406480d306a616c430485771169))))) (q (q (q (q (ReplayFast.packedGroup 6 0x456a064c0312269031e1ef853c809b0f1c02640c582523e5a04dc49b133902561d784d4811b060446c407986ca114c110405d86ce0d8c48983e11131004602e8011011a049c00a801f01ba0b5406a405d9e2e0046008807901a605ac02e80c5103a2304729884c80bb08cc02e80d30dba031c0b5801106c6207410a885b012a142449e877f10ad025602e808d019223c415f816b01a6004440e80951992026c6ab405d818e007c0468127074e0324091816b002201e4069836706c6241447286230486039440e89070b3e02b410a85fd0cd219b442d88fd02162204293832900ba12042c685ab11f21b3c23f85e10326134447f84f109521ae46ba8d930fb20fe407040e5802208cc48240c78022034c063890512121b5c48380e50452004406380e5120a034c48486d7120e047c0468127002a007c84440e581a60044063890512121b5c12c8906812b023409380790736005404a8e53011d031e069808d019205ac13480c70db623cc15f86c501ca060c31a8d5683070d9c1b2868d208618bc605893f0a12251a072c2590451031e06982690022047c04680e50306031c10e4183811a049c00a801f03310396046812700f2005400f81990d5103260468127002201e40698015003e039408f8183019209a20c1c0d30022039408f808d024e01e400a801f120a242436b8907019319640d080c8823f09f447e40e58022034c1b383651c82047c07282e111f90396046812700f2005400f81a101c9047e0468127023e37a20b5c08d024e004406980c50306241448386d7121223f408f8de9011a049c00880c50306241c06989050dae242403c881d015a19bc33688fd023e042c11688808217239409383a70736042c67b8d0505f6118c0b580cf10b1060e0698011018a20740468127073600540c18095011e08bc33f80d3018a09a4046812705c2047c0c1839b002a02546f48011103a023c11780790baa086436384a484330234093801105f618b436282571e0d060e046812701a603141708269023e37a410c80c5011a049c00882fb03050866046812701a603141708269023e004440e80790462060c17e8291207e086421d42918b8e07a20c1c08d024e034c06282e104d2047c008881d030640fc2e3867e83070a4436e88ef03062222148c8f10306222a118c36706ca0acc12b8e40823f0e9c00f81230462047a134c52b0dba1b6c4a940c5818a08ce119825980f2023400880d304b21aa417882690db622ca12cc619003e049c00a825911fa114406b8e4b05e222ca12cc2470c32258c00f8127002a1b6c13e845101ae0a4412c8269848e18644b182f1118908ce04681270022034c00a801f01ba185c114845111fa09f431686530d8a3c1a114c08d043b049c00a801f01ba185c1b283f083070afc0c140c5811a049c00a801f126203140ccc45101ba02344988451024e005400f819901ad068630c865905ba1a920ccc2910c32031c12c40c586ca15bc03c86a9011a0314063c2f1118103160938015003e0372046c0c5011a0664063814d2159031e0cc80c7018a0234008807901a6087436e82290342230a114c0d308ae0bcc119421d8332031c062808d00f2034c114821d08ae08ce30c8e5704f908a617788c0843b034c03c8011103a0234426821d1181066606380c5011a0044069819904d20a5c40e823311be23040a6818104521502119c269033212ec14b808d018a034c06382e108a61884008881d06ce0d9436e86db11c2254c720829904660be214cc181115208a4461429784d20234062845708b20a02114c2290cfd0a0648e8931081e102442e8f93124509f649a86db126109a60cc8269107601e4046819b116a087441f426984fa38bc0cd889883330314046807903320d9c22b91cf1251066606380d3033224f436e8939127624440cdc3630a5e0e020ccc0d300f20d640088320818f004403c80d306ce031c26c83590c2a0d4a063c01111fe0664062808d002222cc0cd890511fa114c47b8269112e060446a80c7081e2162134c0c5011a01e41148269029e07a2134c08d002201e46f1883c833700440cc80c5011a066c717889683370534856818111a9031604680c50022066c48380790d520bd4459419b802201e4069819b06b223fc376866d015a240a0cdc0d300f21f340088281033623fc14b8269112d0a5e29a88f48503034c03c87cd0cce004440e86d90022034c333886d04d20d4c47f4269830222cc17788d48333004448140c5811a034c03c80c50f9a066417782690332034c03c86dd0cce004440e87731c7e08bc426426980f2066c134893911ba060413ec8a51c5a245213bc36506c625b2134c0790336034c056866d1c5e09a4376852f11ae060444c4269914209a4297891084d301e400a801b1ca6362c67c81b700e231ea0ccc0d300f206640cd8269117e02b4298866d188622e2134c0790336223c78b92008333034c36e88c0818b02340cc826900f21aa417a80d300360e8446086db116e231406288be84d3066404682331185097630e84d884330864134423381a6004440e8079109e08760448e5e83432074177833f067234bc117884e833306640d0821d053e397448c852f129508761b2821d044318441f8421d802a007c24b419b86ce066a0d0c1991185066e30784d88333023403c86a905e60bd43068199117e) (ReplayFast.packedGroup 6 0x1af4374880f055a1d6448141998cce042c04685630022048c37e80a3062635440f385f68247137410d411f80220d9430b834507e1042e046810b023e048a0c6c70f050105ae1d483a116c2306a091c01105761b544a488bf05e208a208fc0110d320e9c1b3835b06ca0e8436286fb0d0e302c5ff8ecd1806171460383e51835042e04684dd00ba004436a821b05fe08dc0b58353069e06040918199011a0d4c02e82ff0ac6004436a8287023e20143eb88210336228445488910d72063412d810b16aa22aa0cdc1910fde139c2a38c4e82471374046821b02d6017417f80110daa0e9c00f893b114e253c46084c90fde066c3ec82ef05b61f2c43d812311de0d341a84181811a060420788a68303004436a8181033323fc3c388968303064c00886d504120a1c4508273230a1ae20b5c23700ba1374046821b05fe0aec00886d502d607bc0c088c11166230c3a081988303017401083630302029c1c14181804208bc80a416b835e15140c086af02d6166a0d7c363077a0f046b7416b89fe1fc208fc0110daa05ac08f8636830308dc02e84dd04360bfc17581af118a0604484886705de05c443f41af80ba0bac26e808d04360aec1ab8301035e0d8c0108d6f1e9a029c3ad8c791d062fa20d7c3631ade13942718bf90ac6164c2a2862700221b541ad8cc3102a00ac71387330e563adc0d78e9f0ef2047c324820f1fc20c26184864900221b543128327104a218c07d877686af0c04189c0111b02174469943018b1a0d5a11bc05d09ba023410d82ff0042004411b86f1053e17141898301069e34cc2ca83578d020bea180c32b06ae361417d87a90f5e1fac74f8815042606c418043578656165410784ff0ecd0c4e46282e303010c060108ccd014e320a17dc3631fea0f541dc8d78853f00443788021046e0cac2b183a907420d8c6ba85d31b0234e42de83b903de427a114c06511b9086e17d805c842b22ac1048908811b137402e8229011a0bfc14f41a180220ea41cd85890b0a1b142e085cb0ab6137c605418380ba0a2400840758a0e43da02ec91500220fe448a836706c601d41f083570a0e068402e85730601017603a891503520d5c283836706c60f840d089170806246c02e80110daa2464324890f0e0e060c47a407588760d5c283891500221b541b18899122e234428789131222086c10a8b591192246c2c685c106260c0448c864900ea2d5221dc91500220fe6380890e87cb105c612435787f210ec228836506c60ffc1f2835706ca0d8c1ff890d122a00442e885c50f3e0f543d3845307ea34c21f2c9150022243c37d87010dde0f92229c9150022172c05686d506b6243c37d87010dde1c1c48c8917123623d42fe846906120cd48158b4c88a30fe41b283631afe46ac6b7443b87f210e424f890e881f082448243e58e0e004436a83e488072454201801087f3245400883f908071bbc48743f988ce245400886d505ae1bec380870707cb246c48c891711ea0c9e2fe832686af46b46ba4353802217442e48d9c86a3004468385c51a150d3e0088d390b8a34f2067c0cf11990d163428f06868300441b283a106c60ffc77480f30d7e3be219dc21722990c9e1438637103e42ba190c3a906ce0b8c1f2431b86ca0d8c24583fe863324cc6ef8874862f00841d4839b046e08ac2c34305802a007c06d83051d890c361328c8a860b005400f8e4286030d9c2d0408d811a143c285894285ff008429985de85f700841b18381070601b429c42f586ce473a179c015003e0bac06a42ed86c60e0a175c02106c60b96035838285c311246a842258e0e089216ec2a51161060649f88e3030222aa16cc935110a11ac49142d7874e0e84110848e855b0d9c1b282ac85ab0d948d942938bfa0a1c6238636833317f414383410c6d060e03a81990306232203ac0110daa17f41b3836510461f2c03a890b0c360fc471a84390ac619e20c1c02106ca0d8c857846707fe0264486846b110505f61b2861b02f901d6204840f0b510086425818300420a4c41f402180ea0082149c84b06c60e0400a801b070642847c98292855b091c30c85f8852721346eb884084e717fc284863684d3099c139834e80eb01d4083c365020d066e46f81811275060e0cd883e819f25342ca8940811b24ec286893680eb00440c180150036196c03a884b019e1c04134852f0526227c0468928819f033c426429786c614741c0428986c6172c1c040cf8042060c00a801b0cb601c47c9801100ea212c1b187070efe0e042838297107a004442782890306005400d865b00e2212c4218849019e06043c08830819f0b2c36a85fd0c6e201c3e586ef10a212242068841105a0194067883685571eb469c429f914e1424450429987520e6c7cf8580852f060c419429185d20ea41cd858706b109f64a588dd0592240a134c60f002a006c03a80710a52136a12ec36704b909661b38365048e200a119c30517dd08c645982c9115d08b6315862d0e1508a64a489410a1224e20c1c1831095086649182191239089638186f10442087642e821d124508861d3836507420d8c1ff8ee901e6125210ec40d12610866205885c8307060c5c841a1844a244a0ccc5952015008601080150036007c42341838a6620fa0b5c94f080624f208fc3670bf618142fe84d91275042e1938ce481cb019c63640d3877e)) (q (ReplayFast.packedGroup 6 0x248200ac0110002007c38083a90dd60e8402e836300420e0429085b30c72005431583a706ca006c45f804917423ba413682751e0e199419d80a48093000400f80110e02249a00fc00100ba042c297892e802b000402e801100420ea41d086e30dea1bdc16b8221002a14842d9801f182e3014067809905b1007e000805d00221bdc37182210c5600841b1811f05ca086200ac01100021bdc37182210c1a18ac00a86430432097c08f401580ba00840358388800301741d4839b06c6000400f80150092160428b838080930054000801106ce0d8c2e085cb09f9005600f801500020174008804905121c4a024c00100ba0044144804900ba0bac42f8943002a007c008870b04ee1034492401f8092007c4958049003e250c0008011020e1b1448f855b0c621024492401f8002004431786c50ab500560008011002a1bfc34a804f0c5e007a027c011002a1ba400086950dfe1bf4010804f043e033c0c6816b0ab5013e008801500021a5c34a86ff04d2007e0c6855a802b000402e801100420ea41cd8317009e1bc42c0805500da01d400a819912ad0056027839b0752000400886f10b020154036831d0c5a0c5c1b380150036007c1b184fd0e8e1af41358f07024602340c04075809e0e6c1d4800100221bc42c0805500da0c74379862d062e0e9c1b38363181201d427e86bd1e0e048c22d8d8b063202361488d61060901d60008011009e1bc402a831d062e01241b38365128a236c03a82bb058a35844758e4102460c1203ac0491286004436a8001009e1bc402a88db1efe201c7248283128a17f4128406d8002158c024805d00221b541b383650a0e133c28b8e411286251446d88eb0c9e0b14632404f80ba0bac0008011009e01542e5810a80ab0a341d4839b0b0e0b8c14c404f800200441d4839b002a007c15e810b0b961604384817d01a9000602e804f052e013c010804906c622ec11780551a6234cc1dc85f507aa319c3d3879306e200040538fb119690156024804f00220154383892a80ab0124027805d05fe228c480820911960124480805d05d6217c010809902de221a027c8bf009e028c03381e8809f028c05380208093017401083a907420d8c26e80550092013c0568d77011a366c6c1807504ba14e40368227051e320469d81c900720d1c0cb8e830b6e1eac84b4075809e015405688be809f013c024805d07520e6c1b380750342161c292861d09ad01d603a8011015617042e785cb1b3a0aac8b48d80815701d4027804900220ea41cd836706ca160430e80ab04b2191c0cd8299051a1c2c720894b120623b41608182833701241cd83a9009e160405582590c8e01d415d82e30307013c02a80110daa25244a58293120502ae1cd83a90b0218740088267045a0c8414c404f8092091c008804f0d2e156c13390b8809f012402a84dd015a02346cd88bf04ba11dc29c404980aa0044010836706ca060402480ab181e304c0278687011204f46ac8d091c720b72055c04901561374008802107520e8434a868f0d2e060c0c6855b12c62d8460d91dd0336033a055c05d002a007c08380aa8337087c13440498302049c008802106c60124044804f00ea066c2e58d811aea4154664419b804206040248089009e017400a801f01560e6c1d4858102fa008404480110e260c5c17481e4809f0604093805509ba01740108015003e02b46078c13011a332c6cd819b0a72013c640806b01b6186c0be82d51e0e0d0410e404f89ba01540468d9b015a0604093819b0a720d8c6bb8367002a007c01c80271b6a1cbc741804f01ee036c30d84d883370d8c6bb805d004206a40368c810072009c7428db48093015400886d5118222bc4618603009202347bf8065101a0aec11887850fa6066c3b788b883372b1c6df404980ba004401083a90736005400f83630342161c292838500d6012430d80da811b141c1ac808c80eb023426e805d00ea0bfc2bb887680eb141c02e802100ea23a4113819980da07320c0c2f300b9048e1d4839b0c2e186c2c0410b86c60e0402e405580ba0d8c02a877f00aa158c00886d5129222fc12e88dd021623a417a80651296237401082bb04fa0b341158de110f1042e02e852d06b102ae17580da81470bb402e4055824601741b18383002206bc2e2819b0042042c04680551a5e0c4c17d87a90fd63bb40538cb480ab0174010806b0336042c10d80550ac6008405383350e6d015600881af0b8a0174010806b0302042c10d81990a8a0d8c2b18055011a189c6a78be51aa2139417d80a317aa1ebc3d38e9f0fea1e4c851859b014e32ec7d880ab0611066602e82ff033200442ca82150dde07bc008801b07421c3410e831b0149086e112801083030174010806b035e00442e282ff0216356c6c282fb0f5e3a7c3498225030106be0cd805d05fe042c046856309ba0d8c6ab8d39053e36042e9858d03020cd45af419b80ba0d8c0cd80670709066604686670332081c091831301460d4a0cdc4dd002200842e888bf044e14e20ccc10b011a137400883a9074206640cd8d571ab617142d986e7125d066e0cc8667021602342b184dd00ba004436a83630336048c17f86e50dfa0d3c0c0805517aa0f54199832d0f521ebc7408e9f0ad215b410685490fde1f5c3ed8805104e09cc35b8950833700441d483a11b022ffc6c285c50b66) (ReplayFast.packedGroup 6 0xd0a064d04b068d01b633690a907a501460648143077206640d5816f177e2ef40288c5300ce055c65b4051977e0d7401c87f921a200a43d487a70f5632dc5e18e0f0f263a0c1e880fd01f2418c028819100d909760a9911282df03240a1816f035606641dc8067196a2ebc5d5815682df06ac0cc80c902860ee41ae827902de09742e381ff1fae0f4c3d487a71c1e1e84143828118910a1e4cd835d025a106c7d780d323a2150c628824d18b10a0614091a318a10a061e7818284f309e410383d118ae2f1c5e580390ff200a43d487a70f562f0c70787931d0603f407c906300a2064406a427982de09767eb8c4a82df0ee45c690d117162e3c0b741ab8192050c66241998192050c665403d87b61ec461687a70f261ebc74f87a9077200f20abcb8d02dd050e0d5825d02ae066413c8281082e0ee41ae80670a9645147118d2f03de050c715428184f209f60338f771a6d09e61dc835d00ce09e467884172286094e69e825313d909e61dc835d00ce33c469b841b079a344c129c1ef1f2106661dc8b8d07ae1ea470783b906ba066480d824304a6092460c4277805a029c01f8d131dea07bc0a9820d0d9a05d2139ca311ed506ae0ab81ab04cf019c69d41ab87720f4c3d78e9f0f52383c133858d015a303460880a71e1e27b44de8ba103de129c24f89b9041a0754875820f21461b0423383f7035615541978777139a209435a42678332367a12ec1571b1a0ee40338d35049245a46c7424993da07bc8828a3282df0ee41ae83d704a61ea2036c06d01a9055e0ab8fd7049205ba12cc6771de5094e7078e810a9637e471e8a331f12406c7d784c1099219ac0f984191ea109261dc8fc51c1e0ee41ae854b1f12406c7d7841505463d5c62e416f9fae32020abcfd718f504661fa836d07720d747c4841d1c1e3a041dc835d20ce38f42a58f891fde1304264864d1bf503260648067019204647eb8c4c8233009400783d11fae320a082c3cb0432097a007c3b303c202a40078bcc8193055c08c80c907720f4c3d88c2d0f4e1e843c987af1d3e1ea4707899b196a33241e78249198e05bc09c8d5f066a05ec07d81010209092620b83f508da0db435784dd0e6905be65d816f20f632a20b7c3b907a60f3c5d58baf196a1ea44cd87af0ac60d74096841b1f5e42ac133844107d20fac667864b0cf61b0440c87350f1a13742558360820b054c5d58baf196a018c0f781d504160e542aa85530356074c220843f20ea19d41f485dc81930094064810518160e0403940c982de105412c83b907a61ec461687ab1d061e9c3c987a90e72266c5f487c118da04e419a843f02f60f9c07b840b01920dbc62e800720d104660ab8cc5004a097408c8105804a1f04082415784a609246669169196900f64cd835d025a106c8558faf08820fa41f5854d0a9e09dc38f80e1102619ec19f905f02ee03ec080840b02ae00f2124c273049109de19a869302f616448c4427387720f4c1398d3d019a073c67883b3014e424a139c7c107720f4c3d88c2d0f52383c70383b31ab641f4053803f02a630dc83c813d1b2e1f1c6854249849209667eb8c6684930ee412483d284a709641ed416f876608ba082c3b3014e05f40b740b3816609ec082825284d30cd45794267867e0f4c3d787b11d3e30b40bb815300c607bc875425f87962d8470881a484bb31ec8688d3484b31ea47078d8f1c0e34d2124c7ab1d061ea47078be91c0e320a08ccd4b187200b41d980a7007e0f3c7878965186e05f48598a39132a04646938d6d1ed60cd41528343132d01ce01680a700e5091e0648e8b0561071e4cd812d08363ebc220864b0e3e204c896867a837f1a842c041a9879a00fc01281a9038e06fc1068f5b03de3bf404f42458a9637ba0ddc479090e1c42000c001037508f6000842e846f000430040f1800203c2118c00123ed08be0008c7481eb000407a422d80021d52114c0011e7d089e0008390844b000411e42218002423a10fc0011e4102fe00080be843b0004838421b80023aaa10cc0010ca908560008ffa835f000470641a580020eb205dc0010175008e000802283431b0424f4107800216fc1d78c750746041a0cfc7af0ff1066e3fc84c5236d06661dc8970832f0e4c3f6418d854a1cf2046c4c5036602320c1c431183d0606000907f079e3e0c01f802d1e1e28e41c8816904ca09e407380ab05ed05f60008f0f076631d408d8c3682e30e046ff416f800227b41e78f83005a3c3c51c896503ce155c2df8b611ed6071c7ad84b7062105ae33182b68247070c1a440ab8002155c1d98c750b7e0f3c1c880ab074613b46528f0b193e1cd208fc66f21521fe2048c62f23c9003e869800f079e02a42e3823b01220e7c5b0410b8aae17341e78c5b16c213b405540779eb601da083c1e51fd9040e19b821281ab152c1858a32819f04ec61940ab8002155c1e783af0d3a1f92051c6770ad2112c8e0408d8ada061c164821280f3179421b40198206006203ac1f503620922036c2450e2901ae17890b880bb029c02ac49f1379013e0008141085602d45ed8e3107623e847a94049875e43a47a340219f6e0f6a00fc001033e0694011401b87ea11b200ac16900ed00460d881b71a9900060088001003e1c0402e870505d6218400a8079120605c443c4015802a0044000801f0e02017417588610816))) (q (q (ReplayFast.packedGroup 6 0x3b0c1234297955a2af416589fe82331f041d9822f0062155c1e7803f12ca27b477a8f83014e086c1009093023217045b08f6b03960d0c132829d037605a208cc7c106aa129c0538118852700ec6614291839a2a4413fc27f18f1005e11486cf02c2307400b811c851f2b7c393428380761b140078cc284ff06c40db8d4884f306c44d9427784de33ec73140d7a0fa0cd40a980d7041509a61d790e884bb0fbc7ae42498f42034a0c8c5570b8216ca02fc67309861592020c15301ae083a01ec3af0b8209e200fc01f0e8d00ee1248fbd0322019c8e68041196a00f40c8824907720f4c3d78e9f0076473402081b3225a017c6678cc71dba090202fc03b0aae017c8e6824900820ee420b83d90f5e1e9c74f87a100ce00fc65a81b3034f066c2e0912d199d066e1e7820d03de09746f3405f80be06468e680411899017e01d8067239a01041ed87a70f4200f42ab8cc5075e08541178cc70856034c654403da39a010465a83db0f52383c8e680411c0e333201dd1cd0082066c02f8c5500ce092402091cd19721fe43d387930f5e1c6474f87a90e9e00ec02091cd197209243fc87af1d3e06cc1dc87a70f4200f4677906f0f52266c5e28bc106ba12fc263820d03de018c0a9917d19da058c6588191215500f612487f90f5e3a7c0d991cd00822f145e081a719da00f48378cb120f635620cdd1cd0082066c02f806718a9017e02f82488337473412480410336017c65c419b8492066c8e680411995066e0d987f9098a066c3d487af1d021d3c74f8719011a159c0c382130a261524301827f0c6a1dc20e1c49d137906f61e681bd038601da128c6af1f45069e0d383b907a61e9c1ae87fc8493473413b42418aae0dda0f8c14508560ec46d284610ae23a7479d40b9817204920e8c417135a0f620e7c14f0f31071e10382bb066a0d54556419f83a208320c8c3e9038d047e0d88cf481430e144bc404181420da403e8fbd008102860508f35023e028471880a918cd047e868811f06d201f402f8040823f081c08f828f0141047e0508191023e073c0cf8fbd02e1073e0a580310a7634e20cfcf35014105c60a580310a76319a08fc07d06d201040dc80a102960da403e804103220ec43cc814b006214ec0e68ba3009e0da40d9838518ba31b409589fe81430284033819101420a440b8803106d20e1463d80a9161e38046c68d530a96370c08f89ab1b1e17246c8417180ce2f4c1b48385015238040b88fbd01c905c61dc8b8d015a26aa064c7c520dd02860508d3501920a443fc87a70f261ebc38c8e9f0f521d3c0c886ed007503260508d350f82354c14881b320de3a7c0cf40a1852206440e780a080770ee40d9906f0a22061c2898213041a189c27082410c060a0c12883070eda1dd401d83f706dd02861dc835903e2028413384c5014e271412485d281430da40b88127027a05243fc87af1d3e06cc8378d59019202820b8c03f014e00c40b88e2a83e309a40e68369036643440f841cf85221f041dc8297027a0f4c3d787a70f563a7c7418293053234bc67880a7039e34f41e78fc885331ebc74f83b3077206cc83784b10352356a149c29305310a5e1d9879907720f4c3d58e83052e0a667048c66852f0ee41e987ab1d061ebc74f87c1052738240d9906f18d90a4603e827786d20102134cfbd18cd07c61c28c81037f0d6455a41a98f32049c064419180fa0da42838040820b0f2c11e81050d4e13b47c3416f883632420b2c3cd1b7104660a189a081af07bc03140c98f6230b43d78e9f079e09da050c3b906ba33dc8a18d5a80a30ecc6c640418192332402880c902de064402083b907a61e9c3c987a90b1a2ebc5d58119198d01061e783b907a61ec461687af0f9e3a7c3d4802517623f5c6268067007e32d40d481bf073e07c4667833f21d607bc54680a102a605948b9804102c6035c6544041884a113c738848f0d5e1b842068b6d160601045a041f1893617143c8824d013226f206bc02f00ce32d401f8bb1067e43ac0f78a8d02a6059c8b9914702ee03dc65d812701ae02cc00e8810837f3f5c6268067196a2ebc21283cf1c1e3a041dc835d034a150c2b4856703aa3e243338605098207bc0f8901b0b1e2a34667815302c645cc65480fb020210841534191999200946658107879e0ebc2ab85bf021608bc5b08107206206fa0b7c0c902de33341e88cb482df45a4666410f896a118a064c0510322043c064856304d20ec47e9816e84d30ee41e987a70f261ea47eb858d18fa2e4c5cb8118821f03240878d931f2a09a2087c025021e3e54149820703320a42149c025021e3e541478111804a0662087cc0701563652064cfd301923f5c1dc83d30f521ec461683b1042a150c113816f1c1e3a041dc835d18ce3e245198569203607bc33382a30b1e0c546428c5d067e044408781768523099c640428f876205bc64040c99c623cd41488039019202a41474291844e3202147c2271a750a2639c8e0f02290a1e1e584251d9a0ec410a855f02961cb463842818f523a043968ea084f3155c7824269876231fc03387991752053c0ab4181814e06020d5cd1118d506662ab85bf01560f3c5b0419180a2064479a8fd707a245a463341919fae3cd4641416f92ca45b43cc41579a72364c6ab8d111a0d050e1348d3f067234ba07ec3b1084a0f340d240f9813a) (ReplayFast.packedGroup 6 0x3cba06bc07f00ce34ca00fc19902fe401c03f803f00ce155c6be8d331b0204dc01581b3010a1ccc3988e9f0ea63bbc70e912d1b0e170436180b5045a37c40c284bb049e035c6bf816320f6079400f40d7a242035c1f38d51027e478a0ccc07f198505fe03f80c3802a35ba03fc015033201fa011cfb308f205fc01180c313c90666012801b076625943cc8f0f13da07bc0a981e3024e05f40dd81d31a0e355c5248218803727b4100806700b6029c1e78f83005a05f41d9803f0aae16fc5b08f6b00363e340cc41d393da07bc6e441bb80ce06ec69890071a7106ee1d9896503c6019c697817d00b61e6409380a713da08040f78f0f02a608bc1e78f83005a009401f850703a644947b5809119e234d40e5829d052a05545248507082a031c7d9837d202606ec4d88d3e83a7019c698407fa11601fa0aac37b013d0426772895880ff069c80380670212089c6648cb507b61ebc74f81b300fe44b41324109834e401c6648109034e05546628ca900ce32d401f81b3198e0eec2f38427082a0ebc8928025079e155c1ed87af0f4e3a7c3d0906f033644f465d85c107e61a840a684a51f6608dc1f7845e82ab401c66481d31952331c0d9815483a7019c65a41a7802a0a620cfce6b007905560ac83bb025a05541e987a90f5e0a2474f819e821302ac03380150212058c03181ef03a6401c03f8cc9034e205203fcdc91a6a32d409b802b00fe3fc40ecc733071e3a8a0e9c0ab1ae233047f381a78e6638545ab81d2821302ac01f8067053e401c0848cc91b2609346c54109815604242b182ad0366069c01588150e661cc43f585e91d3e385470e87a9042644b41ec8d89026e43741c6838f1d8e10fc303823303b1069e05582ad0366155c6628cc70776105c1ec87af0f4e3a7c3d081a6855b34dc69a824d19690a7e0558015198235cc1268d708533422c66042939f561d22141c41b20ad09ce202817e8433409c8a340e7852e162410c80e684cb07bc1208cce849b00ac1dd8ff0845b00bc14741af9eda0a3a0c0c5c10aae329c1e382970b021a0c073c299086e0f7c7694091807e265413280e7039638a203bc3eb0ef9007e2c18fed1f75006e01f802f04e5005600d86c5001e006c2ab85c3002a448c00f81df0d8a07fc1e78c5b00ce02447d184f500ee00ec63c8f951afd01de36481bd20b601da085d0f90b050056149803b1aa204d400a801b18b6042c26e8c950e561e4c1268d7e8217170c0ff8163079610c47d1880f218902ae1d78180802b00ec00d8015195a00ac40a872f1d06019c5688c60802b00540a8803b1aa2112400d85c303fe0f3c7d182b3054a28b200ac557075e085401d8d51145e042c1b4801b0d8a0ebc01d85c30aae07fc1e78c5b00ce08bc5b08fa3056602ac22680150b01042e00d86c5021502ae6a88385054a289a00dc03b1a6602ac00d87c107660a7c01d8557045a06bc170803b1aa20cd463c803900520a0a116c0ab00361f0401883b3003e16fc2ab82ad027a424c35583cf045e2d8421a84331cda32941238ec30c2e1b0c2fc822d205e026489742ad803600ec3e08d511afe00ec153cd111a050a7e055801b005e007c2df8557053e0f2c5b080a7007e3e0c51c8f8d04e7086c139429f807602ac00d849f1afe0da41fa83cf014e3bd47b389b68037006c14941998b7e155c0d282990cae19742c085190b6502ae1d780ab030310ac11740ab807634cc2ab83af00360604149821500760da411784290f82354405582b703620a9c6188d1d03320a7a153c3690076060400d82930aae0ebc10a87c1015606c4117842707fe052c0188691033207341c38ab2853f0a940e6827681570ebc1178429056e35445cf8b9d18c202ac15281cd04fe09de1c28aa28303006c149805b805a00fc10d81808037016c00d8277075e08bc215803b07ea3d846814277875e155c10a803b1afd034e0f2898480b700ec699803b102a1cbc741805b18f1006e01d801b1a6501063d082508037007c020802f007e16fc2ab83cf0a0e00ec40a87330e5638543d080d31a0602d40118f6d0b6e1cd40f786af03aa074c1c7839505462c4c00d8d7e81a704dc01d8bf917fa20543988e1d1dde1cac3d083cf0ac6034c89590ab1afe0fac1f4827703de029412081531ad6361a13bc137102a1cc477787331c2a1d4c01581d52092154c2aa871f0eda1f4440984cb0cf6062c02c905e84bf08f412f4251879e054c04c825108e105f6053817c808300ec6be401584ee33ec13a82630029007e01d8d810ac6007c020829f00ce00ec2008c78853f00ec699424d877e47fa020c03b1b02158c00f804100760a9a020c0410ac6007c01d8d7d0076155c01f829f036620543998e9f0e561e8401d820d03de09346bf83bf082e066a155c33f1e4501062e08563003e00ec1558dc11ba2205439987311d3e3bbc02042ab8b82158c00f803b053d0a9e1b98c78808301f41038137067e01040bb429f902a06cc6c380610e650a5e87d8296853310dc25b83e300450a5e5bf84370bca135a148c0b7016a10da147c0b500450a0e147874a80f3329410c80790d4d007e00f803b1b05007e141801e82331ffc697401f80760a4c08c827f039a1f046a883b3045e00c42ab83cf06d20e141488979011227fc17080b5086a0a5c2e086c3045a44bc04b8099003e16da14bc355052e)) (q (ReplayFast.packedGroup 6 0x5ac216823d002a005c012800f0036155c0448c8918d22e6c6378c5f054a04cc02085bf1cda3294082868f19260cdc1aa8b2a808331a40e68c8d03660102044c015002e35c404c81b1002a004400b8025001e00746a783b3045e10b411e8415079e006c2ab80890b7e2d847368ca50cce04e419a87b8811307341c280a11522022409c89fe813300540088017004a003c698408782863b52020c9fb12ee0224547401d802a004400b8025001e00740208d4f1ae6344468040419a8234bc6a1917119e60f4c09982a50f520564144401d802a005c00d8c77002e00441d9822f086610d400a8025001e0f3c2ab801d0b7e2d847368ca50cce353c02081b1019101066a08d430272074200ec01700220ecc1178435002a0094007801b0aae07341c28d4f1a6206c419a81c7152225e455685c10d8602241928dbf13fe2a741618aa2802f006c0088041003a005c1d98f310452012c03c81cd22764494216823d004a155c63d80cb09f613e47b685f900d60d54253838920a612141fe8801105609ec2d381030c7a022412a82a1017e0e742be8b5318fd01ae2e080f2809b25fc54b8aa90112281c16182bf058e2a7c5588acd051a01aa00bc025002e00441d98f31009601e489283c700360a5c1c4804d20a613a425b83df018e03d421b88011056178404385a71e51005e00883b31e62009400d807f00270ecc7988433086a44941e385571ad216fc2798e6d04063fb46528735059e034c00b83b31e62034c2e085570afa1a3c009407f827a01fa030c3b3006203c200ec061003600441d98f31003a012c03c80990196169c41584850749041e1aa81cd0112041c0d881b7023e046469f83391449041e1aa814313f9026603085c10082004400d83b31e6200740258079039a0262078c04b078e28e44008155096e03c2030c01107663cc400e804b00c201e61e384f30e6a0df432e848280c30044018801d00820ecc79880250036155c03c823d01e6040c78c80608207161472d912880c307340308a07011225fa079c01107663cc41e3801b0aae1b040c884f904be1a3c652860f0e1211d41d2407980960ecc79883c70aae0a5c0c08078811f00c409e8e9a803b006c020801d0b7e07342e0801107663cc4218809880ff449402583c7011e01fa04cc4a306aa01840a18aae811f10cc21a8431052200c430f84991eda0a1200ec3c70aae2d8400883b31e6210cc21a8025003600742c291291cda185403fc4d3222101860d881b71a71007600883b31e6200942ab80d300c215f40098617048d004e1e38b61086a1a9c88886c309f212e43ef85b7003a004c08e8099011d018600883b31e620f1c2ab8b61004a006c652806100fd034e044811b100101fe26991110c3a186c1584041804a003c008c0110186004466180411ad207bc008801b095a00ac63c80810e663a7c75c8d3280c30f1c2ab85bf16c2133c266857f22223cc2020c011198600440208bfb17fe01841d7801b045e089c213838920e6414c51a8cdd04ae0fbc82040618022354401580410a3e006c63c8d811a0606dc03f8d3323ea1ccc74f810301a6361a020c0410022006c13f81cd015e0e244bc40418022330c008801b18f20044030801101e607fc4158153036e01046be40f38b860f1c0ff8fa310560ca40a98107036e00ac04087311dde37c425d80f2820f07fc41581631a0503ce2e180f303be042a079cd51026a36f2030cdc1003f00ac04087311dde07fc4158153026e36f2008c01b0022313400f801b0022089c2398c7c8023018400a80111981018600f8025020e006c00f801101e601fc13c81cd196a04fc66783d900c21eba09fc5c102630e2455c40f38022007c1138cc6802327bc008801f002a089c6b940eb8aae16fc5b083af034a0874818803c802327bc00f80eb004a041c11380111db237c439984bb1d3e00f469b912d1b3103ae00d807f878e170c28f83af03fe12b403f882b1f460ca40b480f30749035e35780c480ff170c1e3807e818b0eec87383d280ff07fc117882b090e3e8a02dc48b06f90106098841b0ed5007e845801e804700ac76c81d91d19007e662801f082e0eec01181a700360f643d387a100820eec233804b078e02bc40081530cc20fcc1be84f304f2073424f897a8083012c2e181ff202e0944415401f8036069c011801f0082016c0d88cb480b7006c05788011472012c1e3805b12f225ec1c4849f09e6120439a405b803602bc1e381cd03920a6c279873506fa122c24f879680830f1c2ab85c303fe12b42dc882b19d6122c1d2403387e611b200fc1a70036008c0db801f196a269c38d401f878e155c2e181ff003e20ac2dc85070712414c2458cc68047006c626401f882e0eec0ff85c3194600cc1ec90171bce01043d3401b802a019c03f801f00fa0ecc0be805b0f322594075822f03c6006c6a883cf1f0627b4100806703de3c3c0a9812700fa03ac053802d007e03148928f6b0122031c17381cb053a008a062cd0f031a368a00fc199003e05fc055900700fe019c6818d331b0204a401581b3010a1ccc74f8753225a067c6c34091807e019c1e78a390122055200fc19901ae007c0bf900700fe35f46c08fe7018a06cc3998d7f1d3e44b46c3824103de3af2062c467005e00ac09b8fd922361ccc3958731204a1d4c6fa8eef07ce340c6c080c50366) (ReplayFast.packedGroup 6 0x66a04cccc31aa204d419a88150e663a7c3498ae3143207bc04c8063230e361204cc30d02823b8a032c35903da2c4202ac04300ca01546c18c810776036202acd831b1a0f6c02a87a9014e1fac7f38cca80cb026403280cf00ba463463d40cf8086105c03283bb07b2033c3d440bf839a0d6405f8c7e81570f1c8ca4065815631e46be80990086037c0d8854b01c635bc03280751b09019602585070052105c1e784f306fa0fcc07f80570e461c9c4cd874f0f6a09640c280650825038e63c81b10052105c1ae83bf00724514865879d001a3544390874d01621ca40c280f7049e1b4a06fc1cd06b2038a055c099008602ac06f807b1add037e6be841706ba0efc1fa854b237e3e647888d84815736041ac84c5093e2dca04cc0ab0132010c23980d380763302055c099008635f46618d6f0156205204cc0990086037c66283d90f520eec06940e7917a309206fc09908e6010a04cc0df008635f466188150e56105c1e480e706fe401c1bc84e91b0a0fcc26e809881cf330c0198d8081c702fc6c040df815e20046618d7d18f2054c7f381370ad503660d8908507a5034e20b80cf9f12127c49640c38276387c067409d813a358205fc4c5207102ae2a580e88143105c82b409987861e843d1846f22961662047c0f701bd010e69b8043011e364c6bf81b918f9023e04780a71e6a0152047cd951afe010c66385af1b25010e69b80431afe00ec6b9807b231a31f203dc02d06fe029c12540439a6e36546bf8cc7007635cc02180af18fa346c8f48ed8808700ec6b990070085014609b8f02808302bc0f4898a806713140d9802b031100860108033001e01046e58d47067e3caa020c021001e00cc0218d368043014424980331afe00cc0208d55198e04d40104041801e00cc02881df00f60f440209125184d01ee0ef8c450081014636a84a3006601446aa8339168626f41158b0880a31b54251807a80430084013806718f900ce0288033001e1b54252809880ff158440040518daa129401986d500fe003c6c286b1011e354419c8050811f2ffc043407f806601fc6a883390daa128c007808f1b0901fe01986d5094601fc00780998daa34cc6c2833f011f1ac4028407f8daa128c019800f03be01fc3588d8480ff1b540288b7d0656398485a8641051608e203dc1df161100ce019807b040e1b5404c84a5011e01fa04cc03300f6081c36a84a30f8201fa03dc033001e01ec049d16707b101ee1dd8fd1199900ce00780330daa129403d408f875e071203fc35502862d0a03dc6d500f632d469e83b30d622df402881eb03c6050a03dc6d500fe333405489bc80f30f2402586b107760282019c0790776003c0198d3d0d6200ec1eb8d310f4e012c1e4809880670eec36a800f00ce01ec35883d107ae1ea43d387eb0f42023c055804b079200cc049859c8157353c80e8c76811f0ebc04740a18f4e0266019859d0f42024e0f784dd105640a41be407b9836320c013807b026a021c6ad408f801e077c0f591f8810f077c02040798daa003c251807900ff1ac45be80510da20c8c3658e61216a09c4137830306522ccc2f785ed16f62c8c5438243058220ac2038505067a056c0ac8b6d16ee42dc3148193226d01e61dd800f1a7a363c0338137186a320a021d1691b2d00ce1e4804b07861ac43d787a70b3a1fd43d084dd00860df41ca803280d700ec69840618daa070a028cb7d23522d0a020c0d90081006e135801a809b0ec40284041829a0dd201ec00f1749006e13a80928023012c00840178e2606843854011878e027c4ca8010802b058460e40138c6203b2008c6c5078e346c51c85a721fd003e00a80c300220ecc2ab83c71e62003c1138427002616fc27987351cc6005c075401380221f0400883b31e62155c00790ed02d6005400d801304fe07346a88d0305be052c04340138d8a0262007c0110f82004400783b31e62004c025807880270ecc79884310866004c00bc26d17ad003e00d801518f200443e08015001e1b1400d827f039a005c035814306aa0e245564017802a005c00882e10062003c36283b31e6205ac025801b011e01840c08106802f00441d98f31003600c403f9093027a1aaa007c0110d8a003a00ac0170022044400887c1007a006c00a8c77003600540088017007a124c0e683b3015608bc0b5804d036e02840208d4e8143005c055803d002a3402026c011076608bc00b80ab02d6006c00a803d092607346b28d151a8a0a940d8827680830a9413b403d8022005c11380250766155c1e38f31084e01342df804116c2089401e4087825627ea026c0110f82004400b801b009a009404c855721da089c043817103660324636408798e632840d58c62809b00443e0801107663cc42ab801721da05ac00d80250132073405080bf036e021c6978d3f19e20a945528a8f009a25dc071867f154102fe05080110aae005c87680250132089c05f81b1010d02fe6978cf51a9a0eec1e987a90e724662050c011002e006c0128099039a170405081b7026102862ab90ed004a0264113815681330ecc79883c7044e155c2e181e10be62d844c2868909f22eea009c3b31e62012c0098078811f012c00883b31e620f1c00d8557006201fc073401780221f0400b408983661442020c3c70aae16fc2798bba803b0784047401780220ecc117801d0452)))) (q (q (q (ReplayFast.packedGroup 6 0x3f7a077c0091a7a0ef407983d30f6230b43d387a10792012c3628d37082e30ac67880ef02a619846de80c507e604e4358905306fa34bc1c4851d0f820172077c031105644bc18f80ee81e700247ee8cb481df3df41e4804b224a081413181a306fa03bc11840ed83de45ea074c2c111f5039e07f81750e861d1439c8e831f3a044a072c0e907b1030e07f874b208e05d2023c3bb0cc100860db8e90803f008412c401d81860e3474640098012007c07380a9003a011c5b88c80808f02a41e88c771002054c1de855118ba04b46e287b702de011a00ec0a907a231dc02591ed18fa039400e8c8081cb15444c98eb101c9039e00f800901ce0f4405483bd0872264c78c8b7101e6106c0768d771ab220042a882a502a60abc41c8edb1b9d03ce67b84231a1103b61de8c292385039e07383d10152264c00e83bd1aee35640258d1b027215448f681ef1b2a105c09e882f1c45039e05483d11326426c7408e0f232643346a7401f80121b1400f40d7877600a42a583d31fbe11943d44021854a1d8200fc01f0042320a023ce0118d900860548235001e320463b835d0772152c6b3902301ce3f0a00fc0a90076022400f80471af200846b381ff147243240a9816302ce3d6c6ba8d010b8e06f40968123047e353c195867702e60572023c0a9009608d468d880123da07bc0a98d0b025a03b42a582b50e8636f200fc0a90076022406b8d791ae600846b390d303fe0eec864854b008e01b46ba8d7b0b8e08ec5e481dd047e007c0b08ddc81af02a411a80d701db2dc46cf40d79b2e105c68d81ef20ee10e42a58e23093e2112010cd79001e0eda00fcd731a02353c1dd815c8013007c06b83bd189a00a45d58baf01da00841e987a90f56383c74180ff1fbe015c0038009006e00d40da80f31952469458940f38e72266c096906d21563ebc765907507d60fa42a6854f0bb9008601d8cc1198e008465d8ff50f521ec44cd8e0f185a04e47fe80f1a1de3d34160918a804300ec6608439021a332c2e68021199e0d2c34b8bd9093e1c4c294851509d103b66268cc91fea03a607487aa81af007c6668c4d0076330407680d7198d03b60ff882b00960f3c0078ccb01da016e2e384f300b616d2076cc4d01d7332481b80cb07b606dc26e87c281af00ec66081ff1056054c20b80eb1992171c27980d70b6903ae00790c9199503a67418330803f007c01580e919060ef47f840e9807631dc011c3c90096003c0ff8c81105620543f587a90b5e31fc2e384f30b6a0df41ec848b18f9007e00f83bd1fb9007e00f800f182a30647ed87311dde1cbc7418137004e3acc3a58f0101d6008a00fcfdb0e623bbc3998e15026e00ec07481ff003e2ca46bb401f803e00ec7ed8bf517e21cc4777872f1d061ccc70a8137004e28cc759874b1e0203ae0da81ad006a07e2074c03b1af213dc6cf40a38272028a073cc7d0836058c62e409d807e03e404e807081c71b542e2805c81770f3401f83b3014e3e046898799040a2b843af819d0175037e0d984c5229100f60f784dd0079036670a868a819f00ec6b840bf83663f02051c0a308960e544d7406592ba26e4206840b1396162c4da405d8082010c69d404d87761e52021c0430082013402e8d3f1a660eec03286c51a6a012c1e48f3518ce03fc1e987a70f621e84616808d19e2056489e919d1ce605e41f986af02560cac829837d1a5e0e2429086990e1502361e4804b07622f8c215808d034902661d883c9085606942a1882b19b20482046c42b076200c479e8f59051e0fb41f78f2521c501960358d3280bb013402080431a660eec20b843900ba319c1e987a7185236ba02ac7951a7101360208cb5008611cc69980418086015421c80411b0601940268099029e1e640464099808601540208d590132344468440999b06019401d8d77087201348c7408da31a3202032cd8308e6332a020c05500860194020808d013202fc8c68c84817f00ec1dd80cf07b21ebc3d387f50f42463462e8c77017e44f41e4804b07e60df426e84f32262320a067c69900760eec1d8842b0d5a475c87283d70f52383c8c68c77017e381c1e4836b19060f748ca409980aa1154020408d8086015403280411b0e31e404680df013206c403a82d31b0a07bc0678f951add033e1e7804b09e620ac1be85b506523e9a04cc0290d320ec435691d721ca38ec6b783c9036201d41698d8503de13cc41583dd06f902366a8804f054d01060328040811344945fb406580aa45bc04c8055008600fc1dd803b00ca0f643d787a70e321e847e88cc119520f2489e83f306fa0de426e8cc9206e0222032c0650776051c0f488bd07b20e5c3d4406583da019404683bb1fa23334654841f01cd02360678025007600fc1dd83d70f521ebc3f58e810e9e3a7c06c91250792038c0af81611fa232ec04687f31991038e0528a7103de3eb2032c3bb00760f5c3d487eb01b2401c0328fd1206d03666608eed1a9d033e0a08a18813301548b7804300aa2fe45fe843919862054399872b1d2a1fd406c80990576033c803837f1b0a13a41e185451e86464426e84c90982165c359867d06be474a067ccc3102a1ccc74a8d81019e13147fb409983da026206cccc30086015440a872b0e6638546b782492232340a067ccc3102a1cac3d087331d3e00fc6c081b30a6e37cc6c283950a86) (ReplayFast.packedGroup 6 0x16e01d80071982401c1bf8ccd22a613a202cc045079a001c0128467196a2f8c13e807b1f06029c6788d311f1a106c1ae8a31184a34f451c8f6a808b001c662803b00f635c201ec0170026011400380a7000e00f41ac846700b22e641cc83db0f52383c8bf405980b2016c6ab4059800e016c69781b3098a0f6c01d89a9137627146118e9712fa1ea43d784a70df61bbc037874f0e32271c4e4895b030e144402c808f0ed9016e33b80a2807b362c69a86ed03660f6c61187a90f5e363c7408e9f0e3200f46f74045a06e308c0358ccc8027016c00b806d0762001c0e783b1042a150c21283cb047a001c0128077008a004c1d8828107b501de01d8007005a353c6988335014e25944f6809d0b46268a036c05b00d70f6c3d48e81000e00ec6609007048a332202dc05b00bf3cd4003405b802e034c02f805b1999017e66690371845016e1de83c5000e0dfc84184dd095e32d2023c1a907b1010e03b8824804703dc657401780ce001e02d8023000e016c00b806b040e02bc68d81ef008631f481083d88087016c00b8007040e31340238ee6802f016c035800700da31f41ec87a91d021e9c3d087af0f9e3a7c1dd805f002e010c1228c7e808731f41d8804b078e081c2b184f301c602ac64284a507e6010c89e8c6d18ba465c8eb406d87b6016c00b805f0096015c07e8543172a1ea470781d503de20ac23e828680bf016c0434047989a02bc094803518b9005e02d8c7b00b62e4c5cb804b00be31f41ec87a90f4e01e43d08c83008e0fcc055801718fd011e707806b09de011a02fc05b00f2320c036838f00b6017c63f83db1b62025202fc06b00b613cc1ed87a91d02383c73b805f03a901b602d807919060f5c3d487af1d02383c74f871900b601ac04c8c7f09e6152c0ea806d00bf07bc6f68c84802f01ac00383d90f52383c74084170776152c6fc8e3d21b239dc02f84bd0cd60d7c51980e103de07cc411882b16aa005a04cc50700d6001c10384c50366025401ec511041a150c01e40959bde01aa030c06100b9023e3eb88210d761ad412d85db09d502366ba8563039a06fa035c05b00d63202043cc8300f345a4003406b80b6001c00791691905016e8c6800680af358c0558388808719bc19b8569041e1b7c2a180ec806f06c40478056806b058c4004021877634da00fc54b003d00762488273051d005e0a980c480130f3c0ff804b00b620aa003c01d18ce007401a8007005234dc1dd800f1a7616345f08bdd07b21ea43d58e0f1d0600247ef4007803a00d40038d3500420ec401d8d3100960f3c0078d3b219234e4279837d07b603fc3d487ab002e383c3d98127146610446ea4035803a01ac00e80071a6a008401a8d3b079200a400e80071a6a00841d88be30d8a00dc69b804319e210ac0d2814503e2129434a810e8087107c06a80cc806f007469e80071a6a00841ed87a91c1e00dc0b18098806f33c48cf80cc806b34f42b183bd0d8a3fd43d387a1006a34dc03c80430ba602f41f9808d227a33c201acff50f563a0c3d48e0f1d021e9c01483bd17c22f747ef80ff006e00d431d8057036a37e45199191098213240f781f70c9a20ac38b816301c210846784021803a334c65a401d800e007463d8fd3003a0084011c03b18ed008600e8c4d004631347e78c82803b001c00e80211fa6033a010c02102da0072010c01d000e02a40108e31019d008600e80071fa602a40108b711b1900866c780a91a3607bc8108ff4803b334c00e81ff00763304415804b079e003c66580eb02a600ec66085c709e616d41be86af07e6122c66383bb1cde0f6200ec0070d8a00840438095003a00ec05c401da13a009c01d80890712039c27490531b3e03bc1d783c9084a06942ac85ad1056097400e4095804200ec04a80b9a13a35e204ac021010e030c04a907713a9025601d808901ce367c2e68027084a032c06b81c1100220ac6ad81ef03fa085c8248095076a02e468540e7804e039c06b80efa0ee3a32073c027105607bc072c54b1d4d035e07f815302c6346468540cb8792012c11283fb2362414a061d09d0041021e84e8d8e8043331466683d1021a33046658021010e33240728cc6810f0ebc1e48425019606942d684b310560e245f580ff13c50086666810d199617345d88087199a04346658021198e0f4466083af07920ef406183d281ab056409580e6818732ec3d4873923320884654402181fe0f44660810d199617345d883db0f521ec47078c2d0042021c65d4021884a0084667833902f605e4093812b02a638dc65440218b9a0ebc34a849b031e2dec09380f0803b10941fd847d043e1a6c22d40099d6600dc01a81b501a9001e004800718cd005e01487a90f561ec47078e83185a152c65580c2800f001c004806a800f00740048007001e34ec1e4804b01ae36cc678802109e60df41f9801707b5007e20d801e802f04b420d80ff08721ea43d587b113361ecc61689e70882104c7808d3f0cce18cc19585c5002d00860048007001e34ec69c80cb07b613743d787190041035e0048007001e34ec06b8d36803b002465a8027000e003c69d80f3003a0eec6978d3720f604246784007801234f41de80f301fe0f4c3d487b113361ce47078c2d01de36cc678841b025a3c040ba844102a620ac0f78007022e0b0469787c1146634ea003c003000e)) (q (ReplayFast.packedGroup 6 0xfac017872b1bea1d4c032806b0176044c0bb80f7020203ec0588003065e036c12781850316130453540498076006401e802d0026019c039801501061cc4777872b1bea1ccc70a80490122455c02d8fc70131012601d802d0026005400c803d005e020c3958df5009a1b1401f814d23aa459481d8f5f0936379c02d81531e9e3c7405d40198076003c016801300ce018400a801900ba2d1402c803f01061ccc70a8e95146607bc0b280a3019637e200cc02d0076003c0338073002a0134362803f00ce00bc11680b502823bc4248881723c6300400c81e900d10056016803b0026013436283cf007e049c09b8129026a017401e8091005e08b405a907b23aa459400a81af14f24544118845f1cfe386425286ef0b790116865805e8077019c039803b008a018402381f500560392022c001009200ec01e812900a500ee009802d9e6a0004033800f13da07bc0308a331c421f8c016809103ce25941d884a100b900b602683cf1f06029c51c803f005a086c0a480b2804b1b0407140239d5a424a010c9e70f7e3a548dd401d801e000200dc1b10129005e2228eaf2325000602e80510002005c5e980a900ce3804048801b1b6604f41c1849f2341006e0548e01012200941e8803a802f02a41e4801b1002449402586c51c0200c40488017016a28dc09e801c802f2f4c05e8060800301440008045002e00840138fdb0e5e3a0c5688023021a01da022c089021a023a00bc051000204dc00b8fdb01fe1cc4777817502a620ac0f780171fb61ccc70a8f4d1466024a00bc06700f2043402240018002005c04380208003004c000806700d9000600080b5004e04dc07f8fdb0e661cc470a8eef02ea054c03f8223105607bc04f8125054601bc023409f882a06548944017811e0f4400b402180ce0082000c01300ce00040438021808a0f440104087804e3f6c3978e8300f72b4402f400180ce01b403d803d03be009c025813708363f6c07f80b91d8e1ccc398832b0cce3854777817502a6088c415858303de07ec023855122be0bf417c80d10182000203dc151007a0244013813708363f6c05c872b1d8e37d41608dcf02a601fc4158a0d03fa2afa037c55103b5014602e8073010e0274362806f00c2011c2a281f500a200f483d849f00b60f0c20b8bb51c463f9c1ae892d0026017c03d85d280a3011c026802f007e014400980a702922e6471583991efa381c04f89950eba054c102873b20da098c0588230813b011c03a806c810f01cc03787c100260144023406f80e6027406b809100de011c048806101be15143f48eb11c3a016c0b78db3007900ee01d809280df04e4044808f232615143f48eb11e12387403780cd02de0a8c5898086813b027403940ab80b6075c01e409d81220cd406b80e1005e004c1d980a712ca02ac3cc849f013a2682070c04700da02448468f0d0e85037e0309193008d035e0398091026a014e04187331c2a381c02340398062004a006ce8306ba00e40068ed700a500de741803681ab003c03040d3866a19dc06f40cfa2120572066c3350cee0b42038c0910d520d541c5866f0cee01c2065c4c500a903260a98098818b10ac0d2406992c2283c5058069041227e2061c4c5159102f600f803c8077007c01d40bb9ca2020a05cc0ff185d02b609a866f1d51009603b801f004900de0148036813b0ba404e40ab9ee602ea051c00f01c5026609787f68083081c020401b84c6006a002c005032d025619a820a800f001c16f4093800e374a048c0071aa1023e0038ce28113001c6704087800e32b203cc007193101de0038da880e7001c6994071800e371a037c00719bd01b60038c7880d7001c5fc4065800e2ff2030c0071b05017e0038d6e80bb001c6be405b800e35fa02cc0071b0d01560038d80809b001c5ff4047800e3612022c007193500f60038d028077001c6904025800e343a011c0071b5500860038c86802f001c66840139986001e845803b002e0084009800f000e333403d8d788043005c0108013001e3672010d08b002e004c0078007199a019c053802d1a7a42cc0d980c91ab5005e8b4801700423fd43d487a71336383c69a83bd0046437465a40239a6a004c0078007005a02ec1d980a712ca1e6469b849f216602740938ffd1ec634bc07490ee8043005c1de805f1fa232d2009c013210e004c0108007040e00ec6bb802d015a029c03d824b1a3620044de8d9b03de0f6c0d987af12fe3a7c0378065042211f419f80408043004c13380068027422c0098023004a0084003803b008a0f643d48e0f009a011c1cc917e804300f40098017004a008c0108d37000e34d403d84171a620d74129800700f634c41ae83e4808f00ec003807b008a011c6bc404d8076024c022c00700f635ca01ec05f004b008c0098007198e0eec00b8cb507b200ec3d78cc10fea401c1bf8ccd22c613a2011c013007a008c0038207004a0d6401d80450776013424f83d70f4e1e8401f80a7011201844dd85d30dda0f3c787807313da105c0a983810b4e202c237404d8076001c0168207004a0ec40538089175225943cc8091029e02742e9805d0cfe268a022c6511b2500f6009801700420152011c013198e01346644013802e004c01e8007004a011401f83cd00b200ec044805b005a01ec7c18f77014e3bd46808f8d02a604b4518802300e1) (ReplayFast.packedGroup 5 0x9e039805b004e344401e4043802a007c01380730016004c06a8061008e1f040558090804f000c0368073008a002c00982b1049e3cf402e800300da01cc03a854b005206c405f804700aa0614051875100b21f9c73b401f801600e400a805b002601343628027132600b45878e310122018402e854b228a017c05e83c9009604f405a815f0922325a00ac00b0026007c6d9801500e6009c4c9802d000e0abc4c1402d9ace2004016403582c600d46b3802d80be0f44023401f8016004c6d9801500e607840ee802700c2024471880bd00b9005600580131b6600540a4801e804f02a40058012803f00540058013012200f40108091007a03540a5801f00b9008689c8046803b03540234015807a0054013802100ba002c0098059003a018401e820708ce000c036806500d600a40d8802d0d82012405f818900aa13042e28a0712d629145308261011608f415c8a2d0552010c1874049943227e42e281cc805b000c04e4021800601b40228015004e008402e40278016004c001806d0762109422e849b036203fc02c833f0526417a00ac00b0026000c036804d0d8a049c096812b00ba024401c8fe50762109407e84630d3e0bc406e80b700ea1574023400b800601f40058073004e016c0578015024e04a43de803c804f00b4013404581aa00fe03a804680770aec01e80071ded00b6001806d1db21cac3c981ef005a431c02f402d801601f4001871a804f000c036800b1d7601ca005c00300da009c016803b007a00fc02d81290aa2002a01fc02d0aa200ec01e812900fa00b4086806107a2017c2c6800300da009c01f81ef010a20ac399872b02a638546fa8115000e1dec000403b800601b4016803b00c201141e8805f00960f240138551010a1cac3988e211dde07540f787a50149011609b813500ba09a4048403f800601b40138ea4807701f4086402d800601b4013804703fe0f3c06a8ed90e661cac39887531c2a38742a5803b007e02440c1805b20d6017401685c9015a016201fc0d50a9607fc001806d20f6016c061901b00aa0a8c2e38aef1eb20eac02e8da7008900ee01e804701aa000c0368ed90e661d4c061805502521cc4777803f00b6002401d403f9ce600f201dc5bb00bd00be02a80cb1c3500b67a38f59073e2f3a00cd0d502c9005600a800300da03540238eff1b69005603e800300da36d43978e83040e02bc01380151a3601ea00ac00300da47a46da4003807e00b401d800f00c2004c00a80830e66385400181531a45000e01d800f00c200fc1e7806700e600b4009801501061ccc74f87311dde0aac02c804900ba387400c803d08361104335905707d2))) (q (q (ReplayFast.packedGroup 4 0xc1f3899320f6004c02d80a100ba3d64151801a800f024400a805d0272002c0398017002600e40548b0f005a01840a9800720361d7439d8e1d1b9e41ac01e803500b5001e1518023000d005e048801500ba002c039806700da00a400183e7203a0284399872f00b63854741801701aa07fc00c80cf0079005e0008015801601cc033806d01220054009901d0e66385400b801ba03643bc00e401785463d64003401580163f4c039400b8122000c02686c5040e002c00a805d1fca013c0f3803d04ba344407e805a802b024400a8139000e005c03080cd0eae406a00bc03d0122003c0104015801604f46d98091002a003c1d980470f3201b470381f51c421d9400d4015812204e421c800b066a081c00183e700c2034c038801700aa028c023400b8122000c1f38013005604d404287330e621e2c70e800b00ba3b2402d801f007a2c4c15180cd0029007e02e8135005602143988e1d00060f9c20d84430cee005606a8052801702440098135005602143988eef0e5637d43998e15066a002c01e915700b600540bd80ff00da2a340f7803a802b004c06480908017335c77840038016004c00a801f0086009c048814900e6000c036803900ea06c4023803704260cfc02c80a300aa0e242818e9920a6023201bc00300da1d9c3b4874f006d) (ReplayFast.packedGroup 3 0xa40d880c3030a015412780a3004a17146d985b5007a13cc02f800d0f7642aa005c00900e6001c00183e7002600ac005803d0252014c042800f01aa1ccc39881e90a9600cc74f8e151dde075402a81ef00c600541e78073000605344b080af012e401c15580590136028a005c3e720f6016c050805d1eb20a8c06c801a8013001c033806d0052002401e800b1c2a1ccc4c9808100250026033806d0052001c00183e71326004c004801585060172004c01300ce01b40948db50e623bbc3978e830e661d4c02686c515a239cc02f805b079210940048047021a018412e83af03490026033806d01aa0024017400b800e)) (q (ReplayFast.packedGroup 2 0xf42238e3b02b2017c025805719ba031c4e840018f8201840a4807300ba00343df800f00b6105c21e90ab00b2010401e80b50002171402a80cb036602fc0028f8500520efc036805f014e3fe4008400f9b6642ac01e400d8f8201842a58149006201cc74a87531c2a39dc7038a3300b2011c0f789ed00da) (ReplayFast.packedGroup 1 0x24039800700060f9c00580011e6a0fb41f7806d005200fc03680ff0762013436283cf0aba03f406281a500b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27738 : (runProg 6 (evenMask 217) (s27738,get4 s27738 0) p27738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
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
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h8 h16 h18 h21 h22 h34 h36 h38 h44 h48 h56 h71 h74 h80 h82 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s27738 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3841,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1193 71),(R Z5081 u48 48),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2219 u108 108),(R (R Z6546 u34 34) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4212,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1397 27),(R Z5281 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2418,(R (R Z6845 u34 34) u98 98),Z2418,Z2418⟩,Z3184⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4536,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1552,(R Z5480 u22 22),Z1552,Z1552⟩,⟨Z2644,(R (R Z7353 u34 34) u98 98),Z2644,Z2644⟩,Z3307⟩,⟨⟨(R u18 Z898 18),(R (R Z4799 u8 8) u22 22),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5857 u56 56),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2800,(R (R (R Z7744 u34 34) u98 98) u104 104),Z2800,Z2800⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1236,(R Z5108 u48 48),Z1236,Z1236⟩,⟨(R u37 Z2294 37),(R Z6570 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z2998⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4292,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1446,Z5352,Z1446,Z1446⟩,⟨(R (R Z2484 u80 80) u108 108),Z6874,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3204⟩,⟨⟨(R Z668 u69 69),(R Z4608 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1591 91),Z5529,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2681,(R Z7375 u104 104),Z2681,Z2681⟩,Z3351⟩,⟨⟨(R u91 Z979 91),(R (R Z4852 u8 8) u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1894 101),Z6006,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2834,(R (R Z7767 u34 34) u98 98),Z2834,Z2834⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4016 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5154 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6676,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u74 Z491 74),(R Z4360 u22 22),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1504,(R Z5386 u56 56),Z1504,Z1504⟩,⟨(R u18 Z2548 18),(R (R Z6992 u34 34) u98 98),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3245⟩,⟨⟨(R u74 Z704 74),(R Z4696 u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1628,(R Z5725 u48 48),Z1628,Z1628⟩,⟨Z2699,Z7654,Z2699,Z2699⟩,Z3469⟩,⟨⟨Z1032,(R (R Z4887 u8 8) u48 48),Z1032,Z1032⟩,⟨(R u37 Z1970 37),Z6089,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2887,(R Z7804 u104 104),Z2887,Z2887⟩,Z3749⟩⟩,⟨⟨⟨Z178,(R Z4108 u56 56),Z178,Z178⟩,⟨(R u91 Z1379 91),(R Z5189 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2379,(R Z6771 u104 104),Z2379,Z2379⟩,(R u121 Z3149 121)⟩,⟨⟨Z512,Z4464,Z512,Z512⟩,⟨Z1535,(R (R Z5457 u22 22) u48 48),Z1535,Z1535⟩,⟨Z2604,(R Z7013 u104 104),Z2604,Z2604⟩,(R (R Z3289 u48 48) u56 56)⟩,⟨⟨(R u71 Z764 71),(R (R Z4753 u8 8) u22 22),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5799 u48 48),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2748 u85 85),Z7699,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3525⟩,⟨⟨Z1137,Z4999,Z1137,Z1137⟩,⟨(R u121 Z2106 121),(R (R Z6455 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2931 121),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1206,Z5085,Z1206,Z1206⟩,⟨(R u44 Z2226 44),(R (R Z6554 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2953 57)⟩,⟨⟨Z287,Z4244,Z287,Z287⟩,⟨(R u27 Z1403 27),(R Z5307 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2425,Z6850,Z2425,Z2425⟩,Z3192⟩,⟨⟨Z618,Z4552,Z618,Z618⟩,⟨(R u27 Z1560 27),(R (R (R Z5490 u22 22) u48 48) u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2649,(R (R Z7359 u34 34) u98 98),Z2649,Z2649⟩,Z3311⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R (R Z4806 u8 8) u22 22) u48 48),(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5871 u56 56),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2804,(R (R Z7754 u34 34) u98 98),Z2804,Z2804⟩,Z3602⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3885,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1240,(R Z5131 u48 48),Z1240,Z1240⟩,⟨(R u101 Z2310 101),Z6590,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u71 Z382 71),Z4308,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u21 Z1467 21),(R Z5359 u56 56),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u57 Z2490 57),(R (R Z6922 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3208⟩,⟨⟨(R u16 Z673 16),(R Z4652 u48 48),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1598 91),(R Z5625 u48 48),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2687,Z7385,Z2687,Z2687⟩,Z3359⟩,⟨⟨Z989,(R (R Z4862 u8 8) u36 36),Z989,Z989⟩,⟨(R u101 Z1899 101),Z6040,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2840,(R Z7773 u104 104),Z2840,Z2840⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4028 u8 8),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5168 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2359,Z6715,Z2359,Z2359⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z498 74),(R Z4384 u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1513,(R Z5408 u56 56),Z1513,Z1513⟩,⟨(R u18 Z2559 18),(R (R Z6997 u34 34) u98 98),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3257⟩,⟨⟨(R u74 Z714 74),(R Z4712 u56 56),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1643,(R (R Z5757 u36 36) u56 56),Z1643,Z1643⟩,⟨(R u37 Z2708 37),(R Z7663 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3473⟩,⟨⟨(R Z1036 u82 82),(R Z4893 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6094,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2894,(R Z7809 u104 104),Z2894,Z2894⟩,Z3754⟩⟩,⟨⟨⟨Z184,Z4128,Z184,Z184⟩,⟨(R u91 Z1383 91),(R Z5201 u48 48),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2394,Z6820,Z2394,Z2394⟩,Z3160⟩,⟨⟨(R u91 Z546 91),(R Z4488 u48 48),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1540,(R Z5463 u22 22),Z1540,Z1540⟩,⟨Z2618,Z7023,Z2618,Z2618⟩,Z3294⟩,⟨⟨(R Z773 u80 80),(R Z4762 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1765,(R Z5813 u56 56),Z1765,Z1765⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7703,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3547⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z5036 u48 48),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u44 Z2118 44),Z6498,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2936 121),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z5092 u22 22) u36 36),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R Z6559 u34 34) u98 98),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z296 u69 69),Z4260,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z1423 91),(R (R Z5317 u22 22) u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,Z6854,Z2430,Z2430⟩,Z3196⟩,⟨⟨Z634,(R Z4568 u36 36),Z634,Z634⟩,⟨(R u27 Z1570 27),(R (R Z5495 u22 22) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7364,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3315⟩,⟨⟨(R u27 Z945 27),(R (R Z4812 u8 8) u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1882 37),Z5966,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2819,(R (R Z7758 u34 34) u98 98),Z2819,Z2819⟩,Z3620⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3980 u8 8),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1244,Z5140,Z1244,Z1244⟩,⟨(R u101 Z2317 101),(R Z6610 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z406,(R Z4324 u22 22),Z406,Z406⟩,⟨(R Z1495 u85 85),(R Z5369 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2523 121),Z6929,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3219⟩,⟨⟨Z680,(R Z4664 u48 48),Z680,Z680⟩,⟨(R u16 Z1616 16),(R Z5688 u48 48),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2691,(R (R Z7643 u34 34) u98 98),Z2691,Z2691⟩,Z3376⟩,⟨⟨(R u18 Z1001 18),(R (R Z4867 u8 8) u36 36),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1940 101),(R (R Z6064 u34 34) u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2850,Z7784,Z2850,Z2850⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4048 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1330 u10 10),(R Z5176 u48 48),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2367,Z6726,Z2367,Z2367⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z502 74),Z4416,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1524 u22 22),(R Z5443 u22 22),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2588 u98 98),(R Z7001 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3262⟩,⟨⟨(R Z721 u80 80),Z4728,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1654,(R Z5774 u36 36),Z1654,Z1654⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z7689 u34 34) u98 98) u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3491⟩,⟨⟨(R u21 Z1057 21),(R Z4930 u48 48),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R Z6254 u34 34) u98 98),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2903,(R Z7814 u104 104),Z2903,Z2903⟩,Z3775⟩⟩,⟨⟨⟨Z188,Z4156,Z188,Z188⟩,⟨(R u91 Z1388 91),(R (R Z5218 u22 22) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2406 u48 48),Z6834,(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3174⟩,⟨⟨(R u91 Z555 91),Z4508,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1544,(R (R (R Z5469 u22 22) u36 36) u56 56),Z1544,Z1544⟩,⟨Z2624,(R (R Z7333 u34 34) u98 98),Z2624,Z2624⟩,Z3299⟩,⟨⟨(R u16 Z789 16),(R (R Z4774 u8 8) u36 36),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1788 u36 36),(R Z5822 u48 48),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2788,(R (R Z7735 u34 34) u98 98),Z2788,Z2788⟩,Z3566⟩,⟨⟨(R u21 Z1149 21),(R Z5053 u56 56),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6533 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2941 121),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1231,(R (R Z5098 u22 22) u56 56),Z1231,Z1231⟩,⟨(R u37 Z2281 37),(R (R Z6563 u34 34) u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u71 Z334 71),(R Z4276 u36 36),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u91 Z1427 91),(R Z5326 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,(R Z6860 u104 104),Z2434,Z2434⟩,Z3200⟩,⟨⟨Z647,(R Z4584 u36 36),Z647,Z647⟩,⟨(R u91 Z1584 91),(R Z5507 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2677,Z7369,Z2677,Z2677⟩,Z3326⟩,⟨⟨(R u91 Z970 91),(R (R Z4842 u8 8) u48 48),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1889 101),Z5994,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2829 u56 56),(R (R Z7762 u34 34) u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4003 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1249,Z5146,Z1249,Z1249⟩,⟨Z2329,Z6660,Z2329,Z2329⟩,Z3089⟩,⟨⟨(R u65 Z450 65),(R Z4348 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1499 u85 85),(R (R Z5378 u36 36) u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2537,Z6979,Z2537,Z2537⟩,Z3234⟩,⟨⟨(R u16 Z687 16),(R Z4680 u56 56),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u16 Z1622 16),Z5695,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2695,(R (R Z7648 u34 34) u98 98),Z2695,Z2695⟩,Z3443⟩,⟨⟨Z1008,(R (R Z4879 u8 8) u56 56),Z1008,Z1008⟩,⟨(R u37 Z1959 37),Z6078,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2856,Z7794,Z2856,Z2856⟩,Z3743⟩⟩,⟨⟨⟨Z172,Z4080,Z172,Z172⟩,⟨(R Z1355 u82 82),Z5182,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2374,Z6730,Z2374,Z2374⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z508 74),(R Z4444 u48 48),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1529,(R Z5449 u22 22),Z1529,Z1529⟩,⟨(R (R Z2592 u82 82) u98 98),Z7007,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3268⟩,⟨⟨(R u16 Z728 16),(R (R Z4744 u8 8) u48 48),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1658 u80 80),(R Z5780 u36 36),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u101 Z2732 101),(R (R Z7694 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3519⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z4983,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),Z6286,(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,⟨(R Z2911 u104 104),Z7837,(R Z2911 u104 104),(R Z2911 u104 104)⟩,Z3786⟩⟩,⟨⟨⟨Z192,(R Z4176 u56 56),Z192,Z192⟩,⟨(R u91 Z1392 91),(R Z5243 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2412,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2412,Z2412⟩,Z3179⟩,⟨⟨(R u16 Z570 16),Z4524,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1548,(R Z5473 u22 22),Z1548,Z1548⟩,⟨Z2632,Z7344,Z2632,Z2632⟩,Z3303⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R Z4789 u8 8) u36 36),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1813,(R (R Z5847 u48 48) u56 56),Z1813,Z1813⟩,⟨Z2794,(R (R Z7739 u34 34) u98 98),Z2794,Z2794⟩,Z3575⟩,⟨⟨(R Z1173 u7 7),(R Z5073 u22 22),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2181,(R (R (R Z6537 u34 34) u98 98) u104 104),Z2181,Z2181⟩,(R u121 Z2945 121),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1194 71),Z5082,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2220 u108 108),(R (R Z6548 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4216 u36 36),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1398 27),(R Z5292 u48 48),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2420,(R (R Z6846 u34 34) u98 98),Z2420,Z2420⟩,Z3186⟩,⟨⟨(R u74 Z593 74),(R Z4540 u56 56),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1553,(R (R Z5481 u22 22) u48 48),Z1553,Z1553⟩,⟨Z2645,(R (R (R Z7354 u34 34) u98 98) u104 104),Z2645,Z2645⟩,Z3308⟩,⟨⟨(R u18 Z899 18),(R (R Z4801 u8 8) u22 22),(R u18 Z899 18),(R u18 Z899 18)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5863 u56 56),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2801,(R (R (R Z7745 u34 34) u98 98) u104 104),Z2801,Z2801⟩,Z3593⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3882,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1237,(R Z5111 u56 56),Z1237,Z1237⟩,⟨(R u37 Z2296 37),Z6578,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z4296,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1447,(R Z5353 u36 36),Z1447,Z1447⟩,⟨(R (R Z2485 u80 80) u104 104),Z6875,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3205⟩,⟨⟨(R Z669 u69 69),(R Z4624 u48 48),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1592 91),(R (R Z5568 u48 48) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2684,(R Z7376 u104 104),Z2684,Z2684⟩,Z3352⟩,⟨⟨(R u91 Z980 91),(R (R Z4855 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1895 101),Z6018,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2836,(R Z7770 u104 104),Z2836,Z2836⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4020 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5159,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2354 u38 38),Z6682,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u74 Z492 74),(R Z4364 u22 22),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1506,(R Z5390 u48 48),Z1506,Z1506⟩,⟨Z2552,(R (R (R Z6993 u34 34) u98 98) u104 104),Z2552,Z2552⟩,Z3246⟩,⟨⟨Z705,Z4700,Z705,Z705⟩,⟨Z1634,(R (R Z5734 u48 48) u56 56),Z1634,Z1634⟩,⟨Z2700,Z7655,Z2700,Z2700⟩,Z3470⟩,⟨⟨Z1033,(R (R Z4888 u8 8) u48 48),Z1033,Z1033⟩,⟨(R u37 Z1972 37),Z6090,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2889,(R Z7805 u104 104),Z2889,Z2889⟩,Z3750⟩⟩,⟨⟨⟨Z180,Z4112,Z180,Z180⟩,⟨(R u91 Z1380 91),Z5190,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2380,Z6775,Z2380,Z2380⟩,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z518 27),Z4468,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1537,(R (R Z5460 u22 22) u56 56),Z1537,Z1537⟩,⟨Z2606,(R Z7014 u104 104),Z2606,Z2606⟩,Z3291⟩,⟨⟨(R u71 Z765 71),(R Z4757 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5807 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2753,Z7700,Z2753,Z2753⟩,Z3539⟩,⟨⟨Z1141,(R (R Z5014 u36 36) u48 48),Z1141,Z1141⟩,⟨(R u121 Z2109 121),(R (R Z6456 u34 34) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2932 121),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5088 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u44 Z2227 44),(R (R Z6556 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2955 57)⟩,⟨⟨Z289,Z4248,Z289,Z289⟩,⟨(R u27 Z1404 27),(R Z5308 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2427,Z6851,Z2427,Z2427⟩,Z3193⟩,⟨⟨Z621,(R Z4556 u36 36),Z621,Z621⟩,⟨(R u27 Z1564 27),(R (R Z5492 u22 22) u48 48),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2651,(R (R Z7360 u34 34) u98 98),Z2651,Z2651⟩,Z3312⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R (R Z4809 u8 8) u22 22) u56 56),(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨(R u37 Z1878 37),Z5953,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2805,(R (R Z7755 u34 34) u98 98),Z2805,Z2805⟩,Z3603⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3891,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1241,Z5132,Z1241,Z1241⟩,⟨(R u101 Z2311 101),Z6594,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u71 Z385 71),Z4312,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1470,Z5360,Z1470,Z1470⟩,⟨(R u57 Z2493 57),Z6923,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3209⟩,⟨⟨(R u16 Z674 16),(R Z4656 u48 48),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1606,(R Z5659 u56 56),Z1606,Z1606⟩,⟨Z2688,Z7387,Z2688,Z2688⟩,Z3372⟩,⟨⟨(R u18 Z990 18),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u101 Z1901 101),(R (R Z6061 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2841,(R Z7774 u104 104),Z2841,Z2841⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4036 u8 8) u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5173 u48 48),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2361,Z6719,Z2361,Z2361⟩,(R u57 Z3110 57)⟩,⟨⟨(R u74 Z499 74),Z4404,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1516,(R Z5412 u56 56),Z1516,Z1516⟩,⟨(R Z2562 u34 34),(R (R Z6998 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3258⟩,⟨⟨(R u74 Z715 74),(R Z4716 u56 56),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1647,(R (R Z5761 u36 36) u48 48),Z1647,Z1647⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7674,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3475⟩,⟨⟨(R Z1037 u82 82),(R (R Z4898 u8 8) u56 56),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1998 101),Z6095,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2896,(R Z7810 u104 104),Z2896,Z2896⟩,Z3756⟩⟩,⟨⟨⟨Z185,(R Z4132 u22 22),Z185,Z185⟩,⟨(R u91 Z1384 91),(R Z5211 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,Z6825,Z2401,Z2401⟩,Z3166⟩,⟨⟨(R u91 Z548 91),Z4496,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1541,(R (R Z5464 u22 22) u36 36),Z1541,Z1541⟩,⟨Z2620,Z7027,Z2620,Z2620⟩,Z3296⟩,⟨⟨(R u16 Z778 16),(R (R Z4764 u8 8) u56 56),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1782,(R Z5817 u48 48),Z1782,Z1782⟩,⟨(R (R Z2778 u22 22) u38 38),Z7704,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3550⟩,⟨⟨(R Z1145 u85 85),(R Z5037 u48 48),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2129 44),Z6510,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2938 121),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z5093 u22 22),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R Z6560 u34 34) u98 98),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z297 u69 69),Z4264,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z1424 91),(R Z5318 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2431,Z6855,Z2431,Z2431⟩,Z3197⟩,⟨⟨(R Z640 u5 5),(R Z4572 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1571 27),(R Z5496 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7365,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3316⟩,⟨⟨(R u27 Z954 27),(R (R Z4816 u8 8) u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1883 37),(R (R Z5989 u34 34) u98 98),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2823,(R (R Z7759 u34 34) u98 98),Z2823,Z2823⟩,Z3642⟩⟩,⟨⟨⟨Z88,(R Z3988 u8 8),Z88,Z88⟩,⟨Z1245,Z5143,Z1245,Z1245⟩,⟨(R u101 Z2320 101),(R Z6612 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3052⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4328 u22 22),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1496,(R Z5374 u36 36),Z1496,Z1496⟩,⟨(R u121 Z2525 121),Z6930,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3225⟩,⟨⟨Z681,(R Z4668 u48 48),Z681,Z681⟩,⟨Z1617,(R (R Z5689 u48 48) u56 56),Z1617,Z1617⟩,⟨Z2692,(R (R (R Z7644 u34 34) u98 98) u104 104),Z2692,Z2692⟩,Z3378⟩,⟨⟨(R u18 Z1002 18),(R (R Z4869 u8 8) u48 48),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u101 Z1941 101),Z6066,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2853,Z7788,Z2853,Z2853⟩,Z3727⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4052,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u74 Z1345 74),(R Z5177 u48 48),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2368,Z6727,Z2368,Z2368⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z504 74),Z4420,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1526 u22 22),(R (R Z5444 u22 22) u36 36),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2589 u82 82),Z7003,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3263⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨(R Z1655 u80 80),(R (R Z5775 u36 36) u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7691 u34 34) u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3495⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R Z4945 u48 48),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R Z6256 u34 34) u98 98),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨(R Z2908 u104 104),(R Z7815 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z3780⟩⟩,⟨⟨⟨Z189,Z4160,Z189,Z189⟩,⟨(R u91 Z1389 91),(R Z5221 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2407 u48 48),Z6835,(R Z2407 u48 48),(R Z2407 u48 48)⟩,Z3175⟩,⟨⟨(R u91 Z557 91),Z4512,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1545,(R (R Z5470 u22 22) u36 36),Z1545,Z1545⟩,⟨Z2626,Z7334,Z2626,Z2626⟩,Z3300⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4777 u8 8) u48 48),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R Z1789 u36 36),(R (R Z5839 u48 48) u56 56),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2790,(R (R Z7736 u34 34) u98 98),Z2790,Z2790⟩,Z3570⟩,⟨⟨(R u21 Z1150 21),(R Z5066 u48 48),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2170,(R (R Z6534 u34 34) u98 98),Z2170,Z2170⟩,(R u121 Z2942 121),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1232,(R Z5099 u22 22),Z1232,Z1232⟩,⟨(R u37 Z2285 37),(R (R Z6564 u34 34) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u71 Z335 71),Z4280,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u91 Z1428 91),Z5328,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2464,(R Z6861 u104 104),Z2464,Z2464⟩,Z3201⟩,⟨⟨Z648,(R Z4588 u36 36),Z648,Z648⟩,⟨(R u91 Z1585 91),(R Z5508 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2678,(R Z7371 u104 104),Z2678,Z2678⟩,Z3331⟩,⟨⟨(R u91 Z971 91),(R (R Z4845 u8 8) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1890 101),Z5996,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2830 u56 56),(R (R Z7763 u34 34) u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4004 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1250,(R (R Z5150 u36 36) u48 48),Z1250,Z1250⟩,⟨Z2348,Z6662,Z2348,Z2348⟩,Z3096⟩,⟨⟨(R u74 Z486 74),(R Z4352 u22 22),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1500,(R Z5379 u36 36),Z1500,Z1500⟩,⟨Z2541,(R (R Z6982 u34 34) u98 98),Z2541,Z2541⟩,Z3236⟩,⟨⟨Z691,Z4684,Z691,Z691⟩,⟨(R u16 Z1623 16),Z5699,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2696,(R (R Z7649 u34 34) u98 98),Z2696,Z2696⟩,Z3446⟩,⟨⟨Z1021,(R (R Z4883 u8 8) u48 48),Z1021,Z1021⟩,⟨(R u37 Z1960 37),Z6082,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2857,Z7795,Z2857,Z2857⟩,Z3745⟩⟩,⟨⟨⟨Z174,(R Z4084 u36 36),Z174,Z174⟩,⟨(R u27 Z1371 27),Z5184,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2376,Z6768,Z2376,Z2376⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z509 74),Z4452,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1531,(R (R Z5450 u22 22) u56 56),Z1531,Z1531⟩,⟨(R (R Z2593 u82 82) u98 98),Z7008,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3271⟩,⟨⟨(R u16 Z731 16),(R Z4745 u8 8),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1659,(R (R Z5783 u36 36) u56 56),Z1659,Z1659⟩,⟨(R u101 Z2734 101),(R (R Z7695 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3521⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R Z4992 u36 36),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),Z6288,(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,(R u57 Z2923 57),Z3789⟩⟩,⟨⟨⟨Z193,Z4180,Z193,Z193⟩,⟨(R u91 Z1393 91),(R Z5251 u48 48),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2414,(R (R Z6842 u34 34) u98 98),Z2414,Z2414⟩,Z3180⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z4527 u48 48),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1549,(R (R Z5474 u22 22) u48 48),Z1549,Z1549⟩,⟨Z2639,Z7347,Z2639,Z2639⟩,Z3304⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R Z4792 u8 8) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨Z1814,(R (R Z5848 u48 48) u56 56),Z1814,Z1814⟩,⟨Z2795,(R (R Z7740 u34 34) u98 98),Z2795,Z2795⟩,Z3577⟩,⟨⟨(R u71 Z1180 71),Z5076,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2207,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2207,Z2207⟩,Z2946,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1196 u85 85),Z5083,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2221 u108 108),(R (R Z6550 u34 34) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z4228 u48 48),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u27 Z1399 27),(R Z5293 u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2421,(R (R Z6847 u34 34) u98 98),Z2421,Z2421⟩,Z3187⟩,⟨⟨(R u74 Z605 74),Z4544,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1554 27),(R (R Z5484 u22 22) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2646,(R (R Z7356 u34 34) u98 98),Z2646,Z2646⟩,Z3309⟩,⟨⟨(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R Z4802 u8 8) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5864 u56 56),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2802,(R (R (R Z7746 u34 34) u98 98) u104 104),Z2802,Z2802⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨Z1238,Z5127,Z1238,Z1238⟩,⟨(R u101 Z2304 101),Z6582,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R Z4300 u56 56),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u21 Z1455 21),(R Z5356 u48 48),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6920,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3206⟩,⟨⟨(R Z670 u69 69),Z4632,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1596 91),(R Z5591 u48 48),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2685,Z7383,Z2685,Z2685⟩,Z3353⟩,⟨⟨(R u91 Z982 91),(R Z4857 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1896 101),Z6022,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2837,(R Z7771 u104 104),Z2837,Z2837⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4023 u8 8) u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5161 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2355 u38 38) u48 48),Z6684,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u74 Z496 74),(R Z4368 u22 22),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1507,(R Z5400 u48 48),Z1507,Z1507⟩,⟨(R u18 Z2554 18),(R (R Z6995 u34 34) u98 98),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3247⟩,⟨⟨Z706,Z4704,Z706,Z706⟩,⟨Z1636,(R Z5748 u56 56),Z1636,Z1636⟩,⟨(R u37 Z2703 37),Z7656,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3471⟩,⟨⟨Z1034,(R (R Z4890 u8 8) u56 56),Z1034,Z1034⟩,⟨(R u101 Z1995 101),Z6091,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2890,(R Z7806 u104 104),Z2890,Z2890⟩,Z3752⟩⟩,⟨⟨⟨Z181,Z4116,Z181,Z181⟩,⟨(R u91 Z1381 91),(R Z5193 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2381,Z6776,Z2381,Z2381⟩,Z3155⟩,⟨⟨(R u27 Z531 27),Z4472,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1538,(R Z5461 u22 22),Z1538,Z1538⟩,⟨Z2613,(R Z7015 u104 104),Z2613,Z2613⟩,Z3292⟩,⟨⟨(R u71 Z768 71),(R (R Z4758 u8 8) u36 36),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5811 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7701,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3545⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z5022 u48 48),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2112,(R (R Z6493 u34 34) u98 98),Z2112,Z2112⟩,(R u121 Z2933 121),Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3862,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z5090 u22 22),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u44 Z2233 44),(R (R Z6557 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z294 u69 69),Z4252,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z1421 91),(R Z5309 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2428,Z6852,Z2428,Z2428⟩,Z3194⟩,⟨⟨Z622,(R Z4560 u36 36),Z622,Z622⟩,⟨(R u27 Z1565 27),(R (R Z5493 u22 22) u48 48),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2656,(R (R Z7361 u34 34) u98 98),Z2656,Z2656⟩,Z3313⟩,⟨⟨Z936,(R (R Z4810 u8 8) u22 22),Z936,Z936⟩,⟨(R u37 Z1879 37),Z5954,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,(R (R Z7756 u34 34) u98 98),Z2806,Z2806⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3976 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1242,(R Z5134 u56 56),Z1242,Z1242⟩,⟨(R u101 Z2313 101),Z6598,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z391,(R Z4316 u22 22),Z391,Z391⟩,⟨Z1483,(R Z5363 u36 36),Z1483,Z1483⟩,⟨(R Z2511 u17 17),(R Z6924 u104 104),(R Z2511 u17 17),(R Z2511 u17 17)⟩,Z3210⟩,⟨⟨(R u16 Z675 16),(R (R Z4659 u48 48) u56 56),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1608,(R Z5676 u56 56),Z1608,Z1608⟩,⟨Z2689,Z7392,Z2689,Z2689⟩,Z3373⟩,⟨⟨(R u18 Z992 18),(R (R Z4865 u8 8) u36 36),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6062 u34 34) u98 98),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2845,(R Z7775 u104 104),Z2845,Z2845⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4040 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5174 u48 48) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2365,(R (R Z6721 u34 34) u98 98),Z2365,Z2365⟩,(R u57 Z3111 57)⟩,⟨⟨(R u74 Z500 74),(R Z4408 u56 56),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1519,(R Z5413 u56 56),Z1519,Z1519⟩,⟨Z2568,(R (R Z6999 u34 34) u98 98),Z2568,Z2568⟩,Z3259⟩,⟨⟨(R u74 Z716 74),(R Z4720 u56 56),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1650,(R (R Z5771 u36 36) u48 48),Z1650,Z1650⟩,⟨(R u37 Z2712 37),Z7678,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3488⟩,⟨⟨(R Z1038 u82 82),(R (R Z4900 u8 8) u56 56),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6098,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2898,(R Z7811 u104 104),Z2898,Z2898⟩,Z3763⟩⟩,⟨⟨⟨Z186,Z4140,Z186,Z186⟩,⟨(R u91 Z1385 91),(R Z5213 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2403 u48 48),(R (R Z6829 u34 34) u98 98),(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3172⟩,⟨⟨(R u91 Z550 91),(R Z4500 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1542,(R (R Z5465 u22 22) u36 36),Z1542,Z1542⟩,⟨Z2621,Z7028,Z2621,Z2621⟩,Z3297⟩,⟨⟨(R u16 Z780 16),(R Z4765 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1786 u36 36),(R (R Z5819 u48 48) u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7719,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3563⟩,⟨⟨(R Z1147 u82 82),(R Z5039 u48 48),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u74 Z2150 74),Z6522,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2939 121),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1229,(R (R Z5095 u22 22) u48 48),Z1229,Z1229⟩,⟨Z2276,(R (R Z6561 u34 34) u98 98),Z2276,Z2276⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z298 u69 69),Z4268,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1425 91),(R Z5321 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2432,(R Z6857 u104 104),Z2432,Z2432⟩,Z3198⟩,⟨⟨(R Z642 u5 5),(R (R Z4576 u36 36) u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1572 27),(R (R Z5505 u22 22) u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2675,Z7366,Z2675,Z2675⟩,Z3317⟩,⟨⟨(R u91 Z964 91),(R (R Z4822 u8 8) u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1885 37),(R (R Z5990 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2824,(R (R Z7760 u34 34) u98 98),Z2824,Z2824⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3992 u8 8) u22 22),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1246,(R Z5144 u56 56),Z1246,Z1246⟩,⟨(R u101 Z2322 101),(R Z6618 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4332 u22 22) u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1497 u85 85),(R Z5376 u36 36),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u121 Z2529 121),(R (R Z6972 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3232⟩,⟨⟨(R u16 Z685 16),(R Z4672 u48 48),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u16 Z1620 16),(R Z5690 u48 48),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2693,(R (R Z7646 u34 34) u98 98),Z2693,Z2693⟩,Z3380⟩,⟨⟨(R u18 Z1003 18),(R (R Z4872 u8 8) u56 56),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6068,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2854,Z7789,Z2854,Z2854⟩,Z3729⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4060,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u74 Z1349 74),Z5178,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2370,Z6728,Z2370,Z2370⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z506 74),Z4428,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1527,(R Z5445 u22 22),Z1527,Z1527⟩,⟨(R (R Z2590 u82 82) u98 98),Z7004,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3264⟩,⟨⟨(R u16 Z725 16),(R Z4735 u8 8),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R Z1656 u80 80),(R Z5776 u36 36),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7692 u34 34) u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3496⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R Z4975 u56 56),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6258,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2909 u104 104),(R Z7816 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3783⟩⟩,⟨⟨⟨Z190,(R Z4164 u48 48),Z190,Z190⟩,⟨(R u91 Z1390 91),(R Z5228 u48 48),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2409,Z6836,Z2409,Z2409⟩,Z3177⟩,⟨⟨(R u91 Z558 91),(R Z4516 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1546,(R (R Z5471 u22 22) u36 36),Z1546,Z1546⟩,⟨Z2627,Z7339,Z2627,Z2627⟩,Z3301⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R Z4784 u8 8) u22 22),(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨Z1799,(R Z5840 u48 48),Z1799,Z1799⟩,⟨Z2791,(R (R Z7737 u34 34) u98 98),Z2791,Z2791⟩,Z3572⟩,⟨⟨(R u21 Z1152 21),Z5067,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2175 44),(R (R Z6535 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2943 121),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1234,(R Z5100 u22 22),Z1234,Z1234⟩,⟨(R u37 Z2287 37),(R (R Z6566 u34 34) u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z4284,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1429 91),(R Z5342 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6870,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3202⟩,⟨⟨(R Z665 u69 69),(R Z4596 u48 48),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1586 91),(R Z5525 u48 48),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2679,(R Z7372 u104 104),Z2679,Z2679⟩,Z3339⟩,⟨⟨(R u91 Z973 91),(R Z4847 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1891 101),(R Z5998 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2831 u56 56),(R (R Z7764 u34 34) u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4008 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1251,(R Z5151 u36 36),Z1251,Z1251⟩,⟨(R (R Z2350 u38 38) u48 48),Z6664,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u74 Z488 74),(R (R Z4355 u22 22) u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1501,(R Z5380 u36 36),Z1501,Z1501⟩,⟨Z2542,Z6986,Z2542,Z2542⟩,Z3239⟩,⟨⟨(R u74 Z702 74),Z4688,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u16 Z1625 16),(R Z5703 u56 56),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2697,(R (R Z7650 u34 34) u98 98),Z2697,Z2697⟩,Z3447⟩,⟨⟨Z1022,(R (R (R Z4885 u8 8) u48 48) u56 56),Z1022,Z1022⟩,⟨(R u37 Z1961 37),Z6085,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2858,Z7796,Z2858,Z2858⟩,Z3746⟩⟩,⟨⟨⟨Z175,(R Z4096 u48 48),Z175,Z175⟩,⟨(R u27 Z1377 27),(R Z5187 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2377,(R (R Z6769 u34 34) u98 98),Z2377,Z2377⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z510 74),(R Z4456 u56 56),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1533,(R Z5453 u22 22),Z1533,Z1533⟩,⟨Z2594,(R Z7010 u104 104),Z2594,Z2594⟩,Z3277⟩,⟨⟨(R Z750 u7 7),(R (R Z4747 u8 8) u56 56),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5784 u36 36) u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2738 101),(R (R Z7696 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3522⟩,⟨⟨Z1135,(R Z4995 u48 48),Z1135,Z1135⟩,⟨(R u121 Z2093 121),(R (R Z6453 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2929 57),Z3792⟩⟩,⟨⟨⟨Z247,Z4184,Z247,Z247⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨Z2415,(R (R Z6843 u34 34) u98 98),Z2415,Z2415⟩,Z3181⟩,⟨⟨(R u16 Z582 16),(R Z4528 u48 48),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1550,(R Z5475 u22 22),Z1550,Z1550⟩,⟨Z2641,Z7349,Z2641,Z2641⟩,Z3305⟩,⟨⟨(R u65 Z872 65),(R Z4793 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1817,(R (R Z5849 u48 48) u56 56),Z1817,Z1817⟩,⟨Z2797,(R (R (R Z7742 u34 34) u98 98) u104 104),Z2797,Z2797⟩,Z3579⟩,⟨⟨(R u71 Z1182 71),Z5077,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2214,(R (R (R Z6539 u34 34) u98 98) u104 104),Z2214,Z2214⟩,(R u57 Z2947 57),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1201,(R Z5084 u56 56),Z1201,Z1201⟩,⟨Z2222,(R (R Z6552 u34 34) u98 98),Z2222,Z2222⟩,(R u57 Z2952 57)⟩,⟨⟨Z285,Z4236,Z285,Z285⟩,⟨(R u27 Z1401 27),(R (R Z5294 u48 48) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2424,(R Z6848 u104 104),Z2424,Z2424⟩,Z3188⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4548,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1558 27),(R Z5485 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2647,(R (R Z7358 u34 34) u98 98),Z2647,Z2647⟩,Z3310⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R (R Z4803 u8 8) u22 22) u36 36),(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5869 u56 56),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2803,(R (R (R Z7747 u34 34) u98 98) u104 104),Z2803,Z2803⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1239,(R Z5128 u36 36),Z1239,Z1239⟩,⟨(R u101 Z2307 101),Z6584,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u71 Z380 71),Z4304,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u21 Z1461 21),Z5358,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6921,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3207⟩,⟨⟨Z671,(R Z4636 u56 56),Z671,Z671⟩,⟨(R u91 Z1597 91),Z5595,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2686,Z7384,Z2686,Z2686⟩,Z3355⟩,⟨⟨Z985,(R (R (R Z4861 u8 8) u36 36) u48 48),Z985,Z985⟩,⟨(R u101 Z1898 101),Z6038,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2839,(R Z7772 u104 104),Z2839,Z2839⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4024 u8 8) u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5165 u48 48),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2356,Z6702,Z2356,Z2356⟩,Z3105⟩,⟨⟨(R u74 Z497 74),Z4380,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1510,(R Z5404 u56 56),Z1510,Z1510⟩,⟨(R u18 Z2556 18),(R (R Z6996 u34 34) u98 98),(R u18 Z2556 18),(R u18 Z2556 18)⟩,Z3251⟩,⟨⟨Z707,Z4708,Z707,Z707⟩,⟨Z1641,(R (R Z5754 u36 36) u48 48),Z1641,Z1641⟩,⟨(R u37 Z2706 37),(R Z7662 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3472⟩,⟨⟨Z1035,(R Z4892 u8 8),Z1035,Z1035⟩,⟨(R u101 Z1996 101),Z6093,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2892,(R Z7807 u104 104),Z2892,Z2892⟩,Z3753⟩⟩,⟨⟨⟨Z183,Z4120,Z183,Z183⟩,⟨(R u91 Z1382 91),Z5196,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,(R (R Z6819 u34 34) u98 98),Z2382,Z2382⟩,Z3158⟩,⟨⟨(R u91 Z544 91),Z4484,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1539,(R Z5462 u22 22),Z1539,Z1539⟩,⟨Z2616,Z7022,Z2616,Z2616⟩,Z3293⟩,⟨⟨(R u71 Z770 71),(R (R Z4761 u8 8) u48 48),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5812 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7702,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3546⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z5029 u48 48),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2117,(R (R Z6494 u34 34) u98 98),Z2117,Z2117⟩,(R u121 Z2934 121),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z5091 u22 22),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u44 Z2239 44),(R (R Z6558 u34 34) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z295 u69 69),(R Z4256 u22 22),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1422 91),(R Z5315 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,Z6853,Z2429,Z2429⟩,Z3195⟩,⟨⟨Z628,(R (R Z4564 u36 36) u48 48),Z628,Z628⟩,⟨(R u27 Z1566 27),(R Z5494 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2662,(R Z7362 u104 104),Z2662,Z2662⟩,Z3314⟩,⟨⟨(R u27 Z941 27),(R (R Z4811 u8 8) u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z5955,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2817,(R (R Z7757 u34 34) u98 98),Z2817,Z2817⟩,Z3616⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3979 u8 8),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1243,Z5139,Z1243,Z1243⟩,⟨(R u101 Z2316 101),Z6600,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4320 u22 22),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R Z1494 u85 85),(R Z5366 u48 48),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2516 121),Z6926,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3211⟩,⟨⟨Z679,(R (R Z4660 u48 48) u56 56),Z679,Z679⟩,⟨(R u16 Z1614 16),(R Z5680 u48 48),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2690,(R (R Z7633 u34 34) u98 98),Z2690,Z2690⟩,Z3375⟩,⟨⟨(R u18 Z1000 18),(R (R Z4866 u8 8) u36 36),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1939 101),(R (R Z6063 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2847,Z7782,Z2847,Z2847⟩,Z3694⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4044 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1307,(R Z5175 u48 48),Z1307,Z1307⟩,⟨Z2366,Z6722,Z2366,Z2366⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z501 74),Z4412,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1522 u22 22),(R (R Z5427 u22 22) u56 56),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2578,(R (R Z7000 u34 34) u98 98),Z2578,Z2578⟩,Z3260⟩,⟨⟨Z717,Z4724,Z717,Z717⟩,⟨(R Z1653 u80 80),(R (R Z5772 u36 36) u48 48),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u37 Z2714 37),(R (R Z7688 u34 34) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3489⟩,⟨⟨(R Z1041 u82 82),(R Z4917 u56 56),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6250,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2900,(R Z7812 u104 104),Z2900,Z2900⟩,Z3773⟩⟩,⟨⟨⟨Z187,Z4148,Z187,Z187⟩,⟨(R u91 Z1387 91),(R (R Z5215 u22 22) u48 48),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2404 u48 48),Z6830,(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3173⟩,⟨⟨(R u91 Z554 91),Z4504,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1543,(R (R Z5468 u22 22) u36 36),Z1543,Z1543⟩,⟨Z2623,Z7034,Z2623,Z2623⟩,Z3298⟩,⟨⟨(R u16 Z783 16),(R (R Z4769 u8 8) u22 22),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1787 u36 36),(R Z5820 u48 48),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2781,(R (R (R Z7733 u34 34) u98 98) u104 104),Z2781,Z2781⟩,Z3564⟩,⟨⟨Z1148,(R Z5047 u56 56),Z1148,Z1148⟩,⟨(R u74 Z2162 74),Z6526,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2940 121),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1230,(R Z5096 u22 22),Z1230,Z1230⟩,⟨(R u37 Z2278 37),(R (R Z6562 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u71 Z331 71),Z4272,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1426 91),(R (R Z5323 u22 22) u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2433,(R Z6858 u104 104),Z2433,Z2433⟩,Z3199⟩,⟨⟨(R Z643 u5 5),(R Z4580 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1580 91),(R Z5506 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2676,Z7367,Z2676,Z2676⟩,Z3321⟩,⟨⟨(R u91 Z967 91),(R Z4838 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z5991 u34 34) u98 98),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2827 u56 56),(R (R Z7761 u34 34) u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4000 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1247,Z5145,Z1247,Z1247⟩,⟨Z2325,(R Z6620 u104 104),Z2325,Z2325⟩,Z3074⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4344 u22 22) u48 48),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1498 u85 85),(R Z5377 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2532 121),Z6978,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3233⟩,⟨⟨(R u16 Z686 16),Z4676,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1621,(R Z5691 u48 48),Z1621,Z1621⟩,⟨Z2694,(R (R Z7647 u34 34) u98 98),Z2694,Z2694⟩,Z3441⟩,⟨⟨(R u18 Z1005 18),(R (R Z4876 u8 8) u48 48),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1958,(R Z6070 u104 104),Z1958,Z1958⟩,⟨Z2855,Z7791,Z2855,Z2855⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4076,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u74 Z1352 74),Z5180,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2371,Z6729,Z2371,Z2371⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z507 74),(R Z4432 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1528,(R Z5446 u22 22),Z1528,Z1528⟩,⟨(R (R Z2591 u82 82) u98 98),Z7006,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3265⟩,⟨⟨(R u16 Z727 16),(R (R Z4741 u8 8) u36 36),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R Z1657 u80 80),(R (R Z5779 u36 36) u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u101 Z2729 101),(R (R Z7693 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3517⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4979,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),Z6282,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R Z2910 u104 104),(R Z7817 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩,Z3784⟩⟩,⟨⟨⟨Z191,Z4168,Z191,Z191⟩,⟨(R u91 Z1391 91),(R Z5240 u48 48),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2411,(R (R Z6839 u34 34) u98 98),Z2411,Z2411⟩,Z3178⟩,⟨⟨Z565,Z4520,Z565,Z565⟩,⟨Z1547,(R (R Z5472 u22 22) u36 36),Z1547,Z1547⟩,⟨Z2630,(R (R Z7343 u34 34) u98 98),Z2630,Z2630⟩,Z3302⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),(R Z4787 u8 8),(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨Z1811,(R (R Z5843 u48 48) u56 56),Z1811,Z1811⟩,⟨Z2792,(R (R Z7738 u34 34) u98 98),Z2792,Z2792⟩,Z3574⟩,⟨⟨(R u21 Z1163 21),(R Z5069 u56 56),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u44 Z2179 44),(R (R Z6536 u34 34) u98 98),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2944 121),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R Z5101 u22 22),Z1235,Z1235⟩,⟨(R u37 Z2291 37),(R (R Z6568 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4288 u48 48),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u91 Z1430 91),(R Z5348 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6871,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3203⟩,⟨⟨(R Z666 u69 69),Z4604,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1590 91),Z5527,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2680,(R Z7374 u104 104),Z2680,Z2680⟩,Z3341⟩,⟨⟨(R u91 Z977 91),(R (R Z4849 u8 8) u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1892 101),(R Z6000 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2833,(R (R Z7766 u34 34) u98 98),Z2833,Z2833⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4012 u8 8) u36 36),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1252,(R Z5152 u36 36),Z1252,Z1252⟩,⟨(R (R Z2351 u38 38) u48 48),Z6666,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3100⟩,⟨⟨(R u74 Z489 74),(R (R Z4356 u22 22) u56 56),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1503,(R Z5383 u48 48),Z1503,Z1503⟩,⟨(R u18 Z2545 18),Z6990,(R u18 Z2545 18),(R u18 Z2545 18)⟩,Z3240⟩,⟨⟨(R u74 Z703 74),Z4692,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u16 Z1626 16),Z5705,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2698,(R (R Z7651 u34 34) u98 98),Z2698,Z2698⟩,Z3465⟩,⟨⟨Z1025,(R (R Z4886 u8 8) u48 48),Z1025,Z1025⟩,⟨(R u37 Z1969 37),Z6087,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2886,(R Z7803 u104 104),Z2886,Z2886⟩,Z3747⟩⟩,⟨⟨⟨Z176,Z4104,Z176,Z176⟩,⟨(R u91 Z1378 91),(R Z5188 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2378,Z6770,Z2378,Z2378⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z511 74),Z4460,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1534,(R (R Z5454 u22 22) u36 36),Z1534,Z1534⟩,⟨Z2600,(R Z7011 u104 104),Z2600,Z2600⟩,(R (R Z3288 u48 48) u56 56)⟩,⟨⟨(R u71 Z761 71),(R Z4752 u8 8),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5789 u48 48),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2740 101),(R Z7697 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3524⟩,⟨⟨Z1136,(R Z4998 u56 56),Z1136,Z1136⟩,⟨(R u121 Z2102 121),(R (R Z6454 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2930 121),Z3795⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4188,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1395 27),Z5255,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2416,(R (R Z6844 u34 34) u98 98),Z2416,Z2416⟩,Z3183⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4532,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1551,(R Z5478 u22 22),Z1551,Z1551⟩,⟨Z2642,Z7351,Z2642,Z2642⟩,Z3306⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R (R Z4795 u8 8) u56 56),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1854,(R Z5853 u56 56),Z1854,Z1854⟩,⟨Z2798,(R (R (R Z7743 u34 34) u98 98) u104 104),Z2798,Z2798⟩,Z3589⟩,⟨⟨(R u71 Z1184 71),(R Z5078 u36 36),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2217 u108 108),(R (R (R Z6540 u34 34) u98 98) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2948 57),Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27738 ok27738)
