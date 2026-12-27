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
private def s31608 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211609) (lf 155655) (lf 155655)) (node (lf 7449485359) (lf 136354475409528) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 1144037463540351040) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 9445624753240890982408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 774704907479523460) (lf 116561319952468) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1515671) (lf 963864888726962204) (lf 1515671) (lf 1515671)) (node (lf 139103053717709) (lf 1112518859460280328) (lf 139103053717709) (lf 139103053717709)) (node (lf 16980598971) (lf 9445723834631716569100) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893321) (lf 131954483036212) (lf 10268893321) (lf 10268893321)) (node (lf 103916399665325) (lf 837764099965665320) (lf 103916399665325) (lf 103916399665325)) (node (lf 134156258181349) (lf 135801497845808) (lf 134156258181349) (lf 134156258181349)) (node (lf 1729453183866961984) (lf 1044931877553176624) (lf 1729453183866961984) (lf 1729453183866961984))) (node (node (lf 158333969612824) (lf 109961632940060) (lf 158333969612824) (lf 158333969612824)) (node (lf 1728707) (lf 109964049088576) (lf 1728707) (lf 1728707)) (node (lf 200119438647402) (lf 1044956066809086003) (lf 200119438647402) (lf 200119438647402)) (node (lf 3227941) (lf 1044956066809086032) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 167130062790702) (lf 123156846280728) (lf 167130062790702) (lf 167130062790702)) (node (lf 6376054807) (lf 1117019164847833190) (lf 6376054807) (lf 6376054807)) (node (lf 2007157) (lf 8781695088973470040072) (lf 2007157) (lf 2007157))) (node (node (lf 113261375897734) (lf 1026927927625547800) (lf 113261375897734) (lf 113261375897734)) (node (lf 8120639541) (lf 8412553052910864777244) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862875) (lf 76971183071244) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792889672658288700) (lf 8560081968405024210970) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 837756402579759250) (lf 1135014321366990912) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9298023808194401697964) (lf 900818892795314216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076843046387410583718) (lf 990895284127760444) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141303956250849) (lf 8781713125362212110384) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15503532199) (lf 1026913083681701928) (lf 15503532199) (lf 15503532199)) (node (lf 15570903238) (lf 1117009267364134996) (lf 15570903238) (lf 15570903238)) (node (lf 139104127393965) (lf 1153057309863182440) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375413) (lf 8781650099156684619868) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 132504104607913) (lf 9298023787849274884120) (lf 132504104607913) (lf 132504104607913)) (node (lf 1794139) (lf 138554573062268) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 792710505600253964) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295474323) (lf 109964250300446) (lf 14295474323) (lf 14295474323)) (node (lf 9150449853405299277976) (lf 8486529180390187106332) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161129118) (lf 1112518859728715788) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664395965) (lf 8781541976481743814682) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10478164998020038606860) (lf 1026938375871692886) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 123158725460008) (lf 12953575599) (lf 12953575599)) (node (lf 136904835915945) (lf 999907976914124870) (lf 136904835915945) (lf 136904835915945)) (node (lf 3383707) (lf 8191345264005464424508) (lf 3383707) (lf 3383707))) (node (node (lf 57727649128457) (lf 864786795630952494) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925327) (lf 131956429144110) (lf 1925327) (lf 1925327)) (node (lf 140203907735783) (lf 6493947543058389352456) (lf 140203907735783) (lf 140203907735783)) (lf 3277117))) (node (node (node (lf 110511187435657) (lf 3441021) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466515) (lf 1080950782456741916) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 1112466082901360648) (lf 14698569883) (lf 14698569883)) (node (lf 141303956185273) (lf 8117459182130410602508) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838675991) (lf 13423370412) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 1008901984646184990) (lf 68723839311931) (lf 68723839311931)) (node (lf 8634112179769926238370) (lf 990890334647713818) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358887647) (lf 7305757426680649449520) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6375596055) (lf 136355549569144) (lf 6375596055) (lf 6375596055)) (node (lf 8657575993) (lf 109962841129006) (lf 8657575993) (lf 8657575993)) (node (lf 9150666052579047833768) (lf 135804584968272) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522835) (lf 1062958370958999622) (lf 3522835) (lf 3522835))) (node (node (lf 19999309870) (lf 109964048859200) (lf 19999309870) (lf 19999309870)) (node (lf 14966972615) (lf 1080980471284400186) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107185) (lf 8781442887394336833544) (lf 132507192107185) (lf 132507192107185)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 131956697333860) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 123159531028564) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 1062924286098538504) (lf 2007251) (lf 2007251))) (node (node (lf 918828892453707908) (lf 16107724944) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466519) (lf 1116987276057837596) (lf 1466519) (lf 1466519)) (node (lf 8265136760400524181660) (lf 1153019920025387016) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16846250171) (lf 9445732841830971326476) (lf 16846250171) (lf 16846250171))) (node (node (lf 32437673631771) (lf 109964250529850) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100906021021) (lf 123156846411816) (lf 139100906021021) (lf 139100906021021)) (node (lf 108203214782563847118798886) (lf 999897535378866224) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002305) (lf 8191345257408394657840) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6778429481) (lf 131951865495580) (lf 6778429481) (lf 6778429481)) (node (lf 2654308) (lf 116561655726164) (lf 2654308) (lf 2654308)) (node (lf 139104127639781) (lf 1071977664975962163) (lf 139104127639781) (lf 139104127639781)) (node (lf 3195179) (lf 1044957166320730192) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764917767) (lf 3539303) (lf 4764917767) (lf 4764917767)) (node (lf 97318524526737) (lf 7084360455804573614104) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609976533143) (lf 1117015867118256212) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 6493947545257412608012) (lf 8121131061) (lf 8121131061))) (node (node (lf 97316510998665) (lf 1144021517937393688) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 9298023790048298139676) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862863) (lf 990890333708189708) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224768221) (lf 7305757414586021543962) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 981886983952621714) (lf 15034024131) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9298023808193998979228) (lf 900822191330246696) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66527500755045) (lf 1062952878165819452) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770506747171700960) (lf 8117459208518689669180) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 15503581351) (lf 95669055520814) (lf 15503581351) (lf 15503581351)) (node (lf 127556839325832) (lf 1117010366875762774) (lf 127556839325832) (lf 127556839325832)) (node (lf 9298240007368015970476) (lf 1112519965682810988) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3522869) (lf 8781713149551467921500) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1188972293469052934) (lf 3539315) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 8855301943827497320616) (lf 131954818351128) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8255168603) (lf 1144052858850623612) (lf 8255168603) (lf 8255168603)) (node (lf 991351) (lf 8707655913298387664908) (lf 991351) (lf 991351))) (node (node (lf 12147957893) (lf 1144021518340046878) (lf 12147957893) (lf 12147957893)) (node (lf 8254873627) (lf 1117024659453181980) (lf 8254873627) (lf 8254873627)) (node (lf 15101313244) (lf 1112519959240359948) (lf 15101313244) (lf 15101313244)) (node (lf 9445872513900345000124) (lf 1062934181703188506) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386186381) (lf 1144031966183538774) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325087) (lf 1117002670025932840) (lf 12819325087) (lf 12819325087)) (node (lf 132506789388457) (lf 1112518863621029958) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227913) (lf 9445723861019995635772) (lf 3227913) (lf 3227913))) (node (node (lf 101716705222793) (lf 954862086713409588) (lf 101716705222793) (lf 101716705222793)) (node (lf 1053962173398220994) (lf 1080966177230372916) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507191861423) (lf 8117261021547782684680) (lf 132507191861423) (lf 132507191861423)) (lf 3408193))) (node (node (node (lf 7379382255801213173892) (lf 3408255) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12685090997) (lf 900812294920142876) (lf 12685090997) (lf 12685090997)) (node (lf 68725718556701) (lf 1112485874110955528) (lf 68725718556701) (lf 68725718556701)) (node (lf 1121531563521933496) (lf 8781541968785162420236) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10268893319) (lf 136352529481848) (lf 10268893319) (lf 10268893319)) (node (lf 35738221977629) (lf 1008908581716049950) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315726437) (lf 1071941381091909658) (lf 7315726437) (lf 7315726437)) (node (lf 140203773386943) (lf 8560136023695180660784) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966579355) (lf 1144050657881211000) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744829) (lf 123157383315508) (lf 141300197744829) (lf 141300197744829)) (node (lf 893035) (lf 129749620490291) (lf 893035) (lf 893035)) (node (lf 3277083) (lf 8560280150977884684358) (lf 3277083) (lf 3277083))) (node (node (lf 103915728511117) (lf 1135012668878323776) (lf 103915728511117) (lf 103915728511117)) (node (lf 1827023) (lf 1117015865373425722) (lf 1827023) (lf 1827023)) (node (lf 141303419347177) (lf 8117414143935113560072) (lf 141303419347177) (lf 141303419347177)) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3293533) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 138554572406908) (lf 16040452263) (lf 16040452263)) (node (lf 6241820755) (lf 136354475868280) (lf 6241820755) (lf 6241820755)) (node (lf 2023603) (lf 8560280116893024223240) (lf 2023603) (lf 2023603))) (node (node (lf 11745353873) (lf 878287699444989976) (lf 11745353873) (lf 11745353873)) (node (lf 1368215) (lf 7084333436405832597532) (lf 1368215) (lf 1368215)) (node (lf 9298167940976408625308) (lf 1112473779751305228) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 68727732019293) (lf 8781713105571002810380) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 50031738740763) (lf 109964250579008) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115557073053) (lf 1144008874627416104) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108608643239) (lf 1112518862144634928) (lf 128108608643239) (lf 128108608643239)) (node (lf 141304358904001) (lf 9445723854422925869104) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 19596607540) (lf 963857191340261406) (lf 19596607540) (lf 19596607540)) (node (lf 1468220762757849094) (lf 126457260376166) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 132507057823949) (lf 1112516666208354398) (lf 132507057823949) (lf 132507057823949)) (node (lf 3326251) (lf 1062977062656868432) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 132504104607919) (lf 1080962876816392216) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553853078) (lf 1144046260975550548) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852564565) (lf 8117261023746805940236) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237139) (lf 954870333855924252) (lf 1237139) (lf 1237139)) (node (lf 12416622745) (lf 1117002669220626460) (lf 12416622745) (lf 12416622745)) (node (lf 122610245099679) (lf 1112511163147206668) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067049149) (lf 8707709964190497603610) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6241361947) (lf 136352865214584) (lf 6241361947) (lf 6241361947)) (node (lf 4362592287) (lf 1080966176425066536) (lf 4362592287) (lf 4362592287)) (node (lf 1621353597059760168) (lf 1153024867290284083) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 9482770504547611443392) (lf 8781541995173441486908) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 3288670247) (lf 13423181968) (lf 3288670247) (lf 3288670247)) (node (lf 876635) (lf 139653010522238) (lf 876635) (lf 876635)) (node (lf 69826438291503) (lf 7305541231908302716936) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473719) (lf 8781713150650979549278) (lf 3473719) (lf 3473719)))) (node (node (node (lf 92919001325703) (lf 3424633) (lf 92919001325703) (lf 92919001325703)) (node (lf 8855301943827363070096) (lf 1035951069798907928) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 104576584825608357357961242) (lf 1135039062928752742) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2040055) (lf 846753701128798220) (lf 2040055) (lf 2040055))) (node (node (lf 810733705035399300) (lf 963877533915988008) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 855787295844221082) (lf 774711505487986718) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17181712604) (lf 806241100657721370) (lf 17181712604) (lf 17181712604)) (node (lf 2089087) (lf 8560280126788628873242) (lf 2089087) (lf 2089087))) (node (node (lf 14832345229) (lf 138553499082876) (lf 14832345229) (lf 14832345229)) (node (lf 17114325151) (lf 1008923975550156840) (lf 17114325151) (lf 17114325151)) (node (lf 136905372803273) (lf 1153030368271532102) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178765) (lf 9445732868219250393148) (lf 3178765) (lf 3178765))) (node (node (lf 828759099802173576) (lf 1116991673299042356) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 129757137707148) (lf 954873084245606452) (lf 129757137707148) (lf 129757137707148)) (node (lf 9372026984762366017742) (lf 8781343808202534502408) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3178821))) (node (node (node (lf 17985404941) (lf 107212853870620) (lf 17985404941) (lf 17985404941)) (node (lf 516153) (lf 1080956280014962716) (lf 516153) (lf 516153)) (node (lf 1567320846287667228) (lf 74772159815688) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 8389615723) (lf 1044912086343876620) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671546503) (lf 109964250431534) (lf 10671546503) (lf 10671546503)) (node (lf 11658630518499585720348) (lf 1080980469405351966) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 958565) (lf 846775148047990832) (lf 958565) (lf 958565)) (node (lf 9445881518900173848766) (lf 8117459201921619902512) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2080612377) (lf 864774701003046936) (lf 2080612377) (lf 2080612377)) (node (lf 141300197695665) (lf 109963646435386) (lf 141300197695665) (lf 141300197695665)) (node (lf 1007723) (lf 130849266335795) (lf 1007723) (lf 1007723)) (node (lf 3522845) (lf 8560289158177139441734) (lf 3522845) (lf 3522845))) (node (node (lf 103365905588364) (lf 138551888052348) (lf 103365905588364) (lf 103365905588364)) (node (lf 22549241934) (lf 1135039059975962682) (lf 22549241934) (lf 22549241934)) (node (lf 1153054011731837160) (lf 8781496930589865377800) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3178833)))) (node (node (node (node (lf 873787397950718084) (lf 3244383) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 35737416622121) (lf 6641539518842936737816) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443482325) (lf 131956697792612) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 8560289124092278980616) (lf 1859795) (lf 1859795))) (node (node (lf 95668115996806) (lf 878304192119652376) (lf 95668115996806) (lf 95668115996806)) (node (lf 1515577) (lf 1080962877084827676) (lf 1515577) (lf 1515577)) (node (lf 12913148743045081579550) (lf 891789696731340812) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 68727329366109) (lf 7305703371390492999706) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10404369013426501156891) (lf 1026927930309902400) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100905971885) (lf 9150368779262130241576) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143526599) (lf 891816092325429308) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751809) (lf 9445732861622180626480) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 6912598055) (lf 837761899331797032) (lf 6912598055) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 139651399909502) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507057627309) (lf 1062977067421630568) (lf 132507057627309) (lf 132507057627309)) (node (lf 3457327) (lf 1153051255569743952) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1368199) (lf 3211631) (lf 1368199) (lf 1368199)) (node (lf 106114751766673) (lf 900822190256504856) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120885273) (lf 9150621006130030886998) (lf 8120885273) (lf 8120885273)) (node (lf 16712114357) (lf 8781343810401557757964) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161240211) (lf 1144021518205829148) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 131956428996636) (lf 16711688377) (lf 16711688377)) (node (lf 140202699514015) (lf 1112516660705427468) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304224653501) (lf 8117459189826991996954) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4093878285) (lf 131955624009812) (lf 4093878285) (lf 4093878285)) (node (lf 8523341883) (lf 1080969474959999016) (lf 8523341883) (lf 8523341883)) (node (lf 136905372803303) (lf 135802974240838) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227907) (lf 1044938474622943292) (lf 3227907) (lf 3227907))) (node (node (lf 7046832169) (lf 136350985748600) (lf 7046832169) (lf 7046832169)) (node (lf 1794253) (lf 1008908582789791790) (lf 1794253) (lf 1794253)) (node (lf 13503584176538181550126) (lf 8559919828922833928200) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3440955))) (node (node (node (lf 110510650499205) (lf 3219847) (lf 110510650499205) (lf 110510650499205)) (node (lf 417811) (lf 1144037460855996440) (lf 417811) (lf 417811)) (node (lf 14832853147) (lf 98415686901772) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 8707709956493916209164) (lf 2039929) (lf 2039929))) (node (node (lf 954862087519223940) (lf 1135014319756378152) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1126004372998078618) (lf 954857689606422558) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369789603) (lf 891811142845382682) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634747966) (lf 8707863086577828479002) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1302559) (lf 1117018065000661092) (lf 1302559) (lf 1302559)) (node (lf 4362575921) (lf 1080990365681238056) (lf 4362575921) (lf 4362575921)) (node (lf 9150666052579048063176) (lf 120954265763920) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293453) (lf 9445804925813288452156) (lf 3293453) (lf 3293453))) (node (node (lf 8560118009301034123400) (lf 109963646206010) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449747535) (lf 900825491073138746) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762097385646) (lf 8117360100739585015816) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3293509))) (node (node (node (lf 95117487743109) (lf 107214464483380) (lf 95117487743109) (lf 95117487743109)) (node (lf 93696104730989123072213014) (lf 837764099160358940) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 999897532694511624) (lf 139103322218709) (lf 139103322218709)) (node (lf 8255135803) (lf 8191345237617185357836) (lf 8255135803) (lf 8255135803))) (node (node (lf 1253401) (lf 878307492533633076) (lf 1253401) (lf 1253401)) (node (lf 106115557187765) (lf 1117024659587399710) (lf 106115557187765) (lf 106115557187765)) (node (lf 1099008067021611234) (lf 1112497971423395888) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023841345) (lf 8781541988576371720240) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1297071879068287000) (lf 1134990678645768216) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1153027620231151792) (lf 1035930180420157498) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040943843) (lf 140749501890640) (lf 16040943843) (lf 16040943843)) (node (lf 3277089) (lf 8781713137456840015942) (lf 3277089) (lf 3277089))) (node (node (lf 129754989961356) (lf 131955757809750) (lf 129754989961356) (lf 129754989961356)) (node (lf 5839167571) (lf 1008923977160769600) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011597586608) (lf 8191246156226359771144) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3293521))))) (node (node (node (node (node (lf 17314234374) (lf 3227993) (lf 17314234374) (lf 17314234374)) (node (lf 7449468967) (lf 138553498665084) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1117024661869101120) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 990866690986868744) (lf 2023669) (lf 2023669))) (node (node (lf 918820095555379332) (lf 117660831580246) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 2023609) (lf 123156846313500) (lf 2023609) (lf 2023609)) (node (lf 121510330736797) (lf 1071931485487259656) (lf 121510330736797) (lf 121510330736797)) (node (lf 17114816747) (lf 8560289126291302236172) (lf 17114816747) (lf 17114816747))) (node (node (lf 12416393353) (lf 1116999922052169780) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021045) (lf 864785697729937448) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 990888681219186736) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 1062946276331094064) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 158333969596440) (lf 963856091828633628) (lf 158333969596440) (lf 158333969596440)) (node (lf 1859779) (lf 963875884916981824) (lf 1859779) (lf 1859779)) (node (lf 1639378441399517284) (lf 1112516666074136668) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309861) (lf 1062970465587003472) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3359079) (lf 1543577607) (lf 1543577607)) (node (lf 167130062790696) (lf 6641611576436974796824) (lf 167130062790696) (lf 167130062790696)) (node (lf 52232641372183) (lf 136355549610104) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389599349) (lf 8781713103371979554824) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731940489) (lf 131954482806808) (lf 9731940489) (lf 9731940489)) (node (lf 4362543145) (lf 1080966175619760156) (lf 4362543145) (lf 4362543145)) (node (lf 123710025195679) (lf 98415686582284) (lf 123710025195679) (lf 123710025195679)) (node (lf 114852565098911132447113276) (lf 8707655920994969059354) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 981871590655615122) (lf 1144021520621748288) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9298023808194401697948) (lf 1008905283852206120) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076870068535266164902) (lf 999902477677985843) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956250817) (lf 9445795912016963928112) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 11745419427) (lf 1035920282936459304) (lf 11745419427) (lf 11745419427)) (node (lf 13490503816) (lf 1144030865128407124) (lf 13490503816) (lf 13490503816)) (node (lf 9298240007368016167116) (lf 1071986461069115443) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391797) (lf 8707908158857985982556) (lf 3391797) (lf 3391797)))) (node (node (node (lf 22541666164743) (lf 3391859) (lf 22541666164743) (lf 22541666164743)) (node (lf 132503030800529) (lf 9371810764144247308312) (lf 132503030800529) (lf 132503030800529)) (node (lf 6376104027) (lf 139654084690046) (lf 6376104027) (lf 6376104027)) (node (lf 16443547829) (lf 8117360102938608271372) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537345157) (lf 963877533244899358) (lf 10537345157) (lf 10537345157)) (node (lf 1531963) (lf 9150611967044938924060) (lf 1531963) (lf 1531963)) (node (lf 9371954918370892693662) (lf 1071933684510515212) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104127525053) (lf 990876586591518746) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537361549) (lf 131955758227542) (lf 10537361549) (lf 10537361549)) (node (lf 12953575583) (lf 1026930677478359080) (lf 12953575583) (lf 12953575583)) (node (lf 128108608430249) (lf 1112511167039520838) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424519) (lf 8560280145480326545468) (lf 3424519) (lf 3424519))) (node (node (lf 97318121824393) (lf 131953073455150) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794243) (lf 1080989266572247086) (lf 1794243) (lf 1794243)) (node (lf 132507192058031) (lf 6936669400828223897608) (lf 132507192058031) (lf 132507192058031)) (lf 3309885))) (node (node (node (lf 110512261177481) (lf 3539325) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 774711505353768988) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 693629112828510216) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284712) (lf 8191246158425383026700) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5838659603) (lf 15033983148) (lf 5838659603) (lf 5838659603)) (node (lf 33539064504349) (lf 900818892124225566) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 999883785980239898) (lf 1876069) (lf 1876069)) (node (lf 141304358887615) (lf 846773492338098224) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375858207) (lf 138554572824700) (lf 6375858207) (lf 6375858207)) (node (lf 8657575985) (lf 131953073684526) (lf 8657575985) (lf 8657575985)) (node (lf 9150666052578913616040) (lf 127550328799283) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162395) (lf 1071965570347958342) (lf 3162395) (lf 3162395))) (node (node (lf 163834346553390) (lf 123158188392512) (lf 163834346553390) (lf 163834346553390)) (node (lf 16040714439) (lf 1008923976758116410) (lf 16040714439) (lf 16040714439)) (node (lf 141303419363561) (lf 9445525674049088651272) (lf 141303419363561) (lf 141303419363561)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3195229) (lf 1597573) (lf 1597573)) (node (lf 12819243183) (lf 1117018061578109028) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 131955624050772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 1071931485487497224) (lf 2007219) (lf 2007219))) (node (node (lf 10671497351) (lf 136352529252472) (lf 10671497351) (lf 10671497351)) (node (lf 1564839) (lf 1135001674567352348) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344028) (lf 1153057303420731400) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846119099) (lf 8707908114877520871436) (lf 16846119099) (lf 16846119099))) (node (node (lf 32437539397651) (lf 963877535123947578) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115557138605) (lf 1035922483570327592) (lf 106115557138605) (lf 106115557138605)) (node (lf 108203214755541699262988326) (lf 1062946276330856496) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969585) (lf 8560280138883256778800) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 19596214312) (lf 1116978479159509020) (lf 19596214312) (lf 19596214312)) (node (lf 21744091220) (lf 117661167353942) (lf 21744091220) (lf 21744091220)) (node (lf 130307900350637) (lf 1071977669606621276) (lf 130307900350637) (lf 130307900350637)) (node (lf 3244331) (lf 1062971565098647632) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 132503030849709) (lf 7822230218754297856024) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951430) (lf 1080990368634028116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566565) (lf 6936669403027247153164) (lf 8389566565) (lf 8389566565))) (node (node (lf 96766755176584) (lf 107213927710748) (lf 96766755176584) (lf 96766755176584)) (node (lf 8120639513) (lf 123158725361692) (lf 8120639513) (lf 8120639513)) (node (lf 123710025097375) (lf 990868891822161932) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304224768189) (lf 846761397710192666) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1286173) (lf 125357748936804) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1008908582387138600) (lf 1564735) (lf 1564735)) (node (lf 57731273498665) (lf 1112518862949941308) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506747171700928) (lf 8191246184813662093372) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 15503515783) (lf 98967590404148) (lf 15503515783) (lf 15503515783)) (node (lf 15570903176) (lf 125359359361124) (lf 15570903176) (lf 15570903176)) (node (lf 9298226494919463764140) (lf 5682227753418909384712) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3359031) (lf 9445804943405474496604) (lf 3359031) (lf 3359031)))) (node (node (node (lf 145138219417609) (lf 3252619) (lf 145138219417609) (lf 145138219417609)) (node (lf 8855234388183685070992) (lf 1008922874964770840) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6376087579) (lf 1080990369707769956) (lf 6376087579) (lf 6376087579)) (node (lf 1040503) (lf 8781442889593360089100) (lf 1040503) (lf 1040503))) (node (node (lf 14295441541) (lf 107213927809064) (lf 14295441541) (lf 14295441541)) (node (lf 94905178124558541550665754) (lf 1135039057962696732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668572) (lf 1153019920293822476) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513899808129212) (lf 1071941381092147226) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572230797) (lf 125359359549540) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325179) (lf 1135017068535447592) (lf 17114325179) (lf 17114325179)) (node (lf 136904835899593) (lf 1071965570347876403) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260681) (lf 8560289152679581302844) (lf 3260681) (lf 3260681))) (node (node (lf 128105521225897) (lf 123157383086132) (lf 128105521225897) (lf 128105521225897)) (node (lf 15906611405) (lf 9150422829054728552500) (lf 15906611405) (lf 15906611405)) (node (lf 131407411994799) (lf 8191047997842755108872) (lf 131407411994799) (lf 131407411994799)) (lf 3440961))) (node (node (node (lf 7379454313395251101828) (lf 3441023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16443187381) (lf 1008898685977034780) (lf 16443187381) (lf 16443187381)) (node (lf 1567320846287716436) (lf 846775145363636232) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1153058410315186360) (lf 9445624755439914237964) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429659287) (lf 138551552737404) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311925) (lf 8486340030305348829214) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315726437) (lf 1071955127940530202) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099734106334) (lf 8781496952580097933360) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14966579351) (lf 1144052856904466556) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744817) (lf 131953476337716) (lf 141300197744817) (lf 141300197744817)) (node (lf 8255299691) (lf 129754385449040) (lf 8255299691) (lf 8255299691)) (node (lf 3293467) (lf 8707854103567829532742) (lf 3293467) (lf 3293467))) (node (node (lf 130304812916909) (lf 15034024080) (lf 130304812916909) (lf 130304812916909)) (node (lf 1958095) (lf 1135030263882940474) (lf 1958095) (lf 1958095)) (node (lf 132507057856689) (lf 8191201120230085984264) (lf 132507057856689) (lf 132507057856689)) (lf 3260747)))) (node (node (node (node (lf 1335443) (lf 3342685) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 139654084034686) (lf 16040583343) (lf 16040583343)) (node (lf 761941) (lf 138553499123836) (lf 761941) (lf 761941)) (node (lf 2056419) (lf 8707854069482969071624) (lf 2056419) (lf 2056419))) (node (node (lf 13892837521) (lf 878294296514854936) (lf 13892837521) (lf 13892837521)) (node (lf 2023591) (lf 1008901984511967260) (lf 2023591) (lf 2023591)) (node (lf 1826911) (lf 806241099718197260) (lf 1826911) (lf 1826911)) (node (lf 70926889492573) (lf 9445795892225754628108) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 50031738707987) (lf 954870336271843392) (lf 50031738707987) (lf 50031738707987)) (node (lf 139101174472877) (lf 6862972514117985091624) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407277777095) (lf 1112519961656279088) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358772929) (lf 8560289146082511536176) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1368103) (lf 123155906691102) (lf 1368103) (lf 1368103)) (node (lf 1468229558850871302) (lf 16107765932) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 132507057823917) (lf 1071978764487606323) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359023) (lf 1071984262045827152) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849681) (lf 9150395792063801491480) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076798001593970114710) (lf 1026943874704900182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 8191048000041778364428) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269907) (lf 963877533110681628) (lf 1269907) (lf 1269907)) (node (lf 16711622837) (lf 8412670146501176623132) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612319) (lf 1044912086343639052) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224719085) (lf 8781496940485470027802) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537051025421) (lf 138551888470140) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523358271) (lf 9150422822457658785832) (lf 8523358271) (lf 8523358271)) (node (lf 136904835916005) (lf 1153024867290767420) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482761497348356702400) (lf 9445624781828193304636) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 2751782921) (lf 15033794704) (lf 2751782921) (lf 2751782921)) (node (lf 181426532859982) (lf 139654084264062) (lf 181426532859982) (lf 181426532859982)) (node (lf 13503584176538450182222) (lf 630578719991365640) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3522871) (lf 8781713156148537688168) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466419) (lf 131956428963864) (lf 1466419) (lf 1466419)) (node (lf 14967087323) (lf 1135043461646352504) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 8117414146134136815628) (lf 2089207) (lf 2089207))) (node (node (lf 954848893111255172) (lf 123158389915688) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1126004373065261234) (lf 6862945487022662680606) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6913040483) (lf 846761396367941658) (lf 6913040483) (lf 6913040483)) (node (lf 70927023726687) (lf 8707854079378573721626) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14832607389) (lf 139653010710654) (lf 14832607389) (lf 14832607389)) (node (lf 1581121) (lf 131956429094952) (lf 1581121) (lf 1581121)) (node (lf 136905372803241) (lf 1153057307581481030) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195149) (lf 8707908141265799938108) (lf 3195149) (lf 3195149))) (node (node (lf 1044936280432255142) (lf 1135006071808557108) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1695823) (lf 1008923976355463220) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017710) (lf 6936768480020026228744) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3195205))) (node (node (node (lf 2195469) (lf 107212988088350) (lf 2195469) (lf 2195469)) (node (lf 516147) (lf 9150341751067296202780) (lf 516147) (lf 516147)) (node (lf 123709890978005) (lf 98415418146824) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615675) (lf 1062926485121794060) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429708439) (lf 131954482987054) (lf 14429708439) (lf 14429708439)) (node (lf 11658900736126696767516) (lf 1026943870946803742) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 130307766132963) (lf 846773494955343920) (lf 130307766132963) (lf 130307766132963)) (node (lf 9408965512754617893054) (lf 8191246178216592326704) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4362330141) (lf 123155504037912) (lf 4362330141) (lf 4362330141)) (node (lf 869299194305118384) (lf 954865387127341114) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040960235) (lf 130853897093200) (lf 16040960235) (lf 16040960235)) (node (lf 3178785) (lf 8707863110767084290118) (lf 3178785) (lf 3178785))) (node (node (lf 129754989985965) (lf 139651399680126) (lf 129754989985965) (lf 129754989985965)) (node (lf 22549241934) (lf 9298276008120105762874) (lf 22549241934) (lf 22549241934)) (node (lf 1085498367919587504) (lf 9445579717244617195528) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3211601)))) (node (node (node (node (lf 9463472261) (lf 3277151) (lf 9463472261) (lf 9463472261)) (node (lf 1369129474381430824) (lf 1008893188150378520) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 134155184283858) (lf 1117018065336205412) (lf 134155184283858) (lf 134155184283858)) (node (lf 1859763) (lf 8707863076682223829000) (lf 1859763) (lf 1859763))) (node (node (lf 113260302041222) (lf 878307490654584856) (lf 113260302041222) (lf 113260302041222)) (node (lf 4362543157) (lf 7084387479601361141788) (lf 4362543157) (lf 4362543157)) (node (lf 12913288357382577569822) (lf 891811141905858572) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 68726792364093) (lf 792718202181648410) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10404369013426366930962) (lf 1035935129564659776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100905971869) (lf 9297942731852075089960) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143297191) (lf 103366106153020) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224686305) (lf 8707908134668730171440) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11342766243) (lf 864783497096069160) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 963886880033259604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127590605) (lf 1112518865902731368) (lf 139104127590605) (lf 139104127590605)) (node (lf 3178801) (lf 1153052355081388112) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 132504104607917) (lf 1008908581313396760) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120868889) (lf 1117018066946818148) (lf 8120868889) (lf 8120868889)) (node (lf 16980549861) (lf 9445426597056309575692) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537345171) (lf 107213927727134) (lf 10537345171) (lf 10537345171)) (node (lf 12416524441) (lf 1117015863360159772) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194702) (lf 1062926485121556492) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224522429) (lf 8191246166121964421146) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6241361933) (lf 1117009268907638868) (lf 6241361933) (lf 6241361933)) (node (lf 4228243487) (lf 9150449844055423057960) (lf 4228243487) (lf 4228243487)) (node (lf 132506789404873) (lf 990900781685899334) (lf 132506789404873) (lf 132506789404873)) (node (lf 3252619) (lf 1062952873400860732) (lf 3252619) (lf 3252619))) (node (node (lf 3825541129) (lf 138550009004156) (lf 3825541129) (lf 3825541129)) (node (lf 1925325) (lf 8486340039101441851438) (lf 1925325) (lf 1925325)) (node (lf 132507192090855) (lf 8707493781512778776584) (lf 132507192090855) (lf 132507192090855)) (lf 3522875))) (node (node (node (lf 92919001325701) (lf 3375485) (lf 92919001325701) (lf 92919001325701)) (node (lf 1482931) (lf 1117024659184746520) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 135804450734131) (lf 14967070931) (lf 14967070931)) (node (lf 8658034793) (lf 8781496932788888633356) (lf 8658034793) (lf 8658034793))) (node (node (lf 954862087519273092) (lf 107214464712756) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1548349) (lf 123156846329886) (lf 1548349) (lf 1548349)) (node (lf 15772475619) (lf 84667764465690) (lf 15772475619) (lf 15772475619)) (node (lf 115457138711704186634616894) (lf 8781650062872800903194) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 2080595991) (lf 1135032463510175844) (lf 2080595991) (lf 2080595991)) (node (lf 70922862567473) (lf 1117024660258488360) (lf 70922862567473) (lf 70922862567473)) (node (lf 9150666052579048063144) (lf 135804450734160) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326221) (lf 990900775847329862) (lf 3326221) (lf 3326221))) (node (node (lf 1044936280432255112) (lf 123157785739322) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 6375989319) (lf 1008911882130030650) (lf 6375989319) (lf 6375989319)) (node (lf 9372022478413690945710) (lf 8191147077034557440008) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3342661))) (node (node (node (lf 95118293082253) (lf 107214867136570) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515699) (lf 864785696924631068) (lf 1515699) (lf 1515699)) (node (lf 123709890928797) (lf 1044933528968298504) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114833147) (lf 8560280119092047478796) (lf 17114833147) (lf 17114833147))) (node (node (lf 1677910025) (lf 109964250480692) (lf 1677910025) (lf 1677910025)) (node (lf 106115557187757) (lf 1135039058096914462) (lf 106115557187757) (lf 106115557187757)) (node (lf 129757943210210) (lf 96762392371248) (lf 129757943210210) (lf 129757943210210)) (node (lf 70927023808577) (lf 9445624775231123537968) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 158331687895064) (lf 1143997877900525592) (lf 158331687895064) (lf 158331687895064)) (node (lf 1153027620231119024) (lf 131953878990906) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16846282987) (lf 140754065293392) (lf 16846282987) (lf 16846282987)) (node (lf 3326241) (lf 9445795924111591833670) (lf 3326241) (lf 3326241))) (node (node (lf 1062952877965025420) (lf 125359359131748) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6107603027) (lf 131956429291584) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 8560181037701221892104) (lf 958515) (lf 958515)) (lf 3342673))))) (node (node (node (node (node (lf 1106053) (lf 3277145) (lf 1106053) (lf 1106053)) (node (lf 7449600047) (lf 139653010292862) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 1135039060378615872) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 999873890375827464) (lf 2056437) (lf 2056437))) (node (node (lf 918828891648401540) (lf 15033983120) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564851) (lf 1026915283510263836) (lf 1564851) (lf 1564851)) (node (lf 139103053717661) (lf 1071955126732570632) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816731) (lf 8707863078881247084556) (lf 17114816731) (lf 17114816731))) (node (node (lf 101165338640520) (lf 1135014320561684532) (lf 101165338640520) (lf 101165338640520)) (node (lf 103916399599773) (lf 109962706878504) (lf 103916399599773) (lf 103916399599773)) (node (lf 61029942616135) (lf 990890336124108848) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002353) (lf 1071953475720052784) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15235080355) (lf 123155772473372) (lf 15235080355) (lf 15235080355)) (node (lf 21744091220) (lf 123158188621888) (lf 21744091220) (lf 21744091220)) (node (lf 139104396091627) (lf 1062970470351863900) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326245) (lf 1071977664975962192) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3408231) (lf 2617319431) (lf 2617319431)) (node (lf 97318524526761) (lf 1008901984243531800) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038389123694614) (lf 138554572865660) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131109) (lf 9445795890026731372552) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456909) (lf 1116999920173121560) (lf 11879456909) (lf 11879456909)) (node (lf 4362543129) (lf 1008911880116764700) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862871) (lf 76973800554508) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792886373586534460) (lf 8781442897289941483546) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 981886983952629915) (lf 116561655914580) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9298023808194401632412) (lf 1080962877890134056) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870067985174806694) (lf 999902483382517820) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303956119745) (lf 9445804919216218685488) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 15503515811) (lf 131952670801960) (lf 15503515811) (lf 15503515811)) (node (lf 127556839325832) (lf 123159665016918) (lf 127556839325832) (lf 127556839325832)) (node (lf 9298240007368016167084) (lf 1071986465699643500) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424565) (lf 8781695135152958406748) (lf 3424565) (lf 3424565)))) (node (node (node (lf 145137145552902) (lf 3424627) (lf 145137145552902) (lf 145137145552902)) (node (lf 132504104607889) (lf 123158725328920) (lf 132504104607889) (lf 132504104607889)) (node (lf 8255152219) (lf 1135043460572610680) (lf 8255152219) (lf 8255152219)) (node (lf 16443416757) (lf 8191147079233580695564) (lf 16443416757) (lf 16443416757))) (node (node (lf 12147990681) (lf 123158389833758) (lf 12147990681) (lf 12147990681)) (node (lf 4094124059) (lf 9371972895929856196636) (lf 4094124059) (lf 4094124059)) (node (lf 9371950412022486253726) (lf 1071955127001006092) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513900345131228) (lf 999883785980477466) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12684861595) (lf 1117010368419266646) (lf 12684861595) (lf 12684861595)) (node (lf 17114341567) (lf 1035937876733116456) (lf 17114341567) (lf 17114341567)) (node (lf 136905372803301) (lf 1112516664597741638) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178761) (lf 8707854098070271393852) (lf 3178761) (lf 3178761))) (node (node (lf 128104984289447) (lf 837768496401563700) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925315) (lf 7896044232040197341236) (lf 1925315) (lf 1925315)) (node (lf 140203907735759) (lf 7305604282303086018568) (lf 140203907735759) (lf 140203907735759)) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094107701) (lf 6862945485923151052828) (lf 4094107701) (lf 4094107701)) (node (lf 9224371956933029675162) (lf 806229004821676040) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 8560181039900245147660) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838725143) (lf 125357413204068) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860085) (lf 1008905283181117470) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258211) (lf 1044919782925033498) (lf 7047258211) (lf 7047258211)) (node (lf 140204578824415) (lf 8117414165925346115632) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10671579287) (lf 139654084452478) (lf 10671579287) (lf 10671579287)) (node (lf 96718788228421268288241712) (lf 837768498280611892) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925227) (lf 127555362160720) (lf 1925227) (lf 1925227)) (node (lf 3195163) (lf 1153030364848586822) (lf 3195163) (lf 3195163))) (node (node (lf 19999309882) (lf 1026926277821235264) (lf 19999309882) (lf 19999309882)) (node (lf 1695943) (lf 1035951072080609338) (lf 1695943) (lf 1695943)) (node (lf 132507192074417) (lf 7305757404690416893960) (lf 132507192074417) (lf 132507192074417)) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 1204359) (lf 1204359)) (node (lf 131404458762415) (lf 1135032460087623780) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 123159665246294) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 1152996279988125704) (lf 2056439) (lf 2056439))) (node (node (lf 11745239175) (lf 138551552508028) (lf 11745239175) (lf 11745239175)) (node (lf 1564823) (lf 1144008873822109724) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811278492) (lf 806229005090111500) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9372081034554964132026) (lf 8781695091172493295628) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50031738724379) (lf 123158390063162) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557138589) (lf 131952939434024) (lf 106115557138589) (lf 106115557138589)) (node (lf 131407277777123) (lf 1062947930162167856) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969537) (lf 8707854091473201627184) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 19596607528) (lf 94568604368926) (lf 19596607528) (lf 19596607528)) (node (lf 1630279) (lf 15034024108) (lf 1630279) (lf 1630279)) (node (lf 139104127639725) (lf 1153042459476590643) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260715) (lf 1071978764487606352) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9666409167489918369799) (lf 3178861) (lf 9666409167489918369799) (lf 9666409167489918369799)) (node (lf 132503030849705) (lf 7896017195049270280216) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108007568553951382) (lf 1117024663211278420) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566549) (lf 7305604284502109274124) (lf 8389566549) (lf 8389566549))) (node (node (lf 1204243) (lf 878307490923020316) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 1026930676673052700) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862815) (lf 1112510063635562508) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180253) (lf 8117414153830718210074) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1946378253) (lf 126457260564582) (lf 1946378253) (lf 1946378253)) (node (lf 4362592315) (lf 8412553059507934543912) (lf 4362592315) (lf 4362592315)) (node (lf 66527500754985) (lf 1071960072789655603) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482770506747171569856) (lf 8560181066288524214332) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8486285992611741450374) (lf 102266125287482) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745551) (lf 16107962540) (lf 745551) (lf 745551)) (node (lf 9298240007367613317292) (lf 6493884492663606050824) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3408183) (lf 8707908159957497610334) (lf 3408183) (lf 3408183)))) (node (node (node (lf 84122371432583) (lf 3375481) (lf 84122371432583) (lf 84122371432583)) (node (lf 8855301943827497320592) (lf 1008923974476415000) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107586587) (lf 1117024664285020260) (lf 6107586587) (lf 6107586587)) (node (lf 974951) (lf 9445525676248111906828) (lf 974951) (lf 974951))) (node (node (lf 14295670937) (lf 878307491728326696) (lf 14295670937) (lf 14295670937)) (node (lf 105016045559963) (lf 1144046257217454108) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589668572) (lf 1153057303689166860) (lf 140752589668572) (lf 140752589668572)) (node (lf 9335178535360133824700) (lf 1153006175592775706) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719730843) (lf 16107962563) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819226783) (lf 1008922876038512680) (lf 12819226783) (lf 12819226783)) (node (lf 136904835899561) (lf 1071965574978715718) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293449) (lf 8707863105269526151228) (lf 3293449) (lf 3293449))) (node (node (lf 128104984289417) (lf 1035926880006225972) (lf 128104984289417) (lf 128104984289417)) (node (lf 14832738445) (lf 1008911881727377460) (lf 14832738445) (lf 14832738445)) (node (lf 140203773485231) (lf 8559982879317617229832) (lf 140203773485231) (lf 140203773485231)) (lf 3522881))) (node (node (node (lf 7379454317793297612932) (lf 3309953) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16443220149) (lf 8412471988117571960860) (lf 16443220149) (lf 16443220149)) (node (lf 1567303803656110108) (lf 891811141637423112) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2056315) (lf 990868890010124300) (lf 2056315) (lf 2056315))) (node (node (lf 10671546515) (lf 139651064365182) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311901) (lf 9150422816960100646942) (lf 68723839311901) (lf 68723839311901)) (node (lf 860261) (lf 1112519960179884058) (lf 860261) (lf 860261)) (node (lf 9445881521099734106302) (lf 9445579739234849751088) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966841503) (lf 756688309945958424) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 1135006073687605300) (lf 106115557171377) (lf 106115557171377)) (node (lf 909419) (lf 129750358917200) (lf 909419) (lf 909419)) (node (lf 3326235) (lf 8781641079862801956934) (lf 3326235) (lf 3326235))) (node (node (lf 130304007577741) (lf 125357748519012) (lf 130304007577741) (lf 130304007577741)) (node (lf 22549241934) (lf 9150611983537613340730) (lf 22549241934) (lf 22549241934)) (node (lf 141303419347121) (lf 8560136001704948105224) (lf 141303419347121) (lf 141303419347121)) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3162463) (lf 1597587) (lf 1597587)) (node (lf 1071961176731410598) (lf 7084252369413516525592) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 958549) (lf 139653010751614) (lf 958549) (lf 958549)) (node (lf 2056403) (lf 8781641045777941495816) (lf 2056403) (lf 2056403))) (node (node (lf 11745353863) (lf 107213927677976) (lf 11745353863) (lf 11745353863)) (node (lf 2023575) (lf 1080959578549895196) (lf 2023575) (lf 2023575)) (node (lf 69825364418591) (lf 1112485874379390988) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492541) (lf 9445804899425009385484) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10404224882845128286226) (lf 963877535526600768) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139101174472861) (lf 8412499016312405999656) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407277777063) (lf 1153019922709741616) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224751857) (lf 8707863098672456384560) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 3154452519) (lf 94569275457576) (lf 3154452519) (lf 3154452519)) (node (lf 127008023060679) (lf 136352865026168) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091597) (lf 1071978769118249054) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408175) (lf 1153049056546455632) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 106114751766697) (lf 9371756720948718764056) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120885333) (lf 131956429471830) (lf 8120885333) (lf 8120885333)) (node (lf 16712114405) (lf 8559982881516640485388) (lf 16712114405) (lf 16712114405))) (node (node (lf 1728659) (lf 1116999920441557020) (lf 1728659) (lf 1728659)) (node (lf 12953526441) (lf 1008923974744850460) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579599) (lf 1044933529236733964) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304224719037) (lf 9445579727140221845530) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237069837) (lf 139651400097918) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341807) (lf 900825489865179176) (lf 4228341807) (lf 4228341807)) (node (lf 128108608659657) (lf 108857020432435) (lf 128108608659657) (lf 128108608659657)) (node (lf 3162371) (lf 990895278289190972) (lf 3162371) (lf 3162371))) (node (node (lf 3825606697) (lf 125355869470820) (lf 3825606697) (lf 3825606697)) (node (lf 1695949) (lf 6862999539014284247086) (lf 1695949) (lf 1695949)) (node (lf 13503516619794991923246) (lf 8117197971152999383048) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359035) (lf 9445795942803289505896) (lf 3359035) (lf 3359035)))) (node (node (node (lf 84122371432581) (lf 3539321) (lf 84122371432581) (lf 84122371432581)) (node (lf 434227) (lf 1117015863091724312) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 1144050660901109880) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 8191201122429109239820) (lf 2023655) (lf 2023655))) (node (node (lf 954862087519273106) (lf 131954482937896) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 9224227824150620029082) (lf 7084306415907579953182) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181475939) (lf 846775146571595802) (lf 7181475939) (lf 7181475939)) (node (lf 70927023726655) (lf 8781641055673546145818) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 121508719730829) (lf 1035953271707844708) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592317) (lf 1117015864165466152) (lf 4362592317) (lf 4362592317)) (node (lf 132506789159081) (lf 120952453726259) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244301) (lf 8781713131959281877052) (lf 3244301) (lf 3244301))) (node (node (lf 1044931881915957384) (lf 1144013271063314484) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465223) (lf 131956429193268) (lf 5436465223) (lf 5436465223)) (node (lf 8855513644349823500462) (lf 7305703361494888349704) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3227973))) (node (node (node (lf 17985404941) (lf 107213659177000) (lf 17985404941) (lf 17985404941)) (node (lf 417831) (lf 783720903631814684) (lf 417831) (lf 417831)) (node (lf 121510733455517) (lf 135798813491208) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523833451) (lf 1071933684510752780) (lf 8523833451) (lf 8523833451))) (node (node (lf 14429642887) (lf 1116999921649516590) (lf 14429642887) (lf 14429642887)) (node (lf 11658900734477227950108) (lf 1035951070201561118) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 134706081112293) (lf 891809487940640816) (lf 134706081112293) (lf 134706081112293)) (node (lf 2105473) (lf 8560181059691454447664) (lf 2105473) (lf 2105473))) (node (node (lf 4362330137) (lf 131951597060120) (lf 4362330137) (lf 4362330137)) (node (lf 9445602264933595545776) (lf 963872586382098490) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906726115) (lf 135805658841168) (lf 15906726115) (lf 15906726115)) (node (lf 3211553) (lf 8781650087062056714310) (lf 3211553) (lf 3211553))) (node (node (lf 129754184654988) (lf 123159530569812) (lf 129754184654988) (lf 129754184654988)) (node (lf 22549241934) (lf 123158725656640) (lf 22549241934) (lf 22549241934)) (node (lf 1153054011731837104) (lf 891787498379329544) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3244369)))) (node (node (node (node (lf 1122437) (lf 3293535) (lf 1122437) (lf 1122437)) (node (lf 1369129474381430824) (lf 1008898685708599320) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1761367) (lf 1135032463845720164) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 8781650052977196253192) (lf 1728691) (lf 1728691))) (node (node (lf 113261375783046) (lf 109964250251288) (lf 113261375783046) (lf 113261375783046)) (node (lf 3825639465) (lf 900822190524940316) (lf 3825639465) (lf 3825639465)) (node (lf 12913288357382309134366) (lf 891789700019830796) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 114852675792889672658419804) (lf 8117360110635189665818) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 102815008792731) (lf 131954483134528) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100905906333) (lf 9371729708147047514152) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870068535266394310) (lf 135802303152188) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224686273) (lf 8781695110963702595632) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 11745435815) (lf 109962438246440) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 123159530799188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590573) (lf 1071984262045827123) (lf 139104127590573) (lf 139104127590573)) (node (lf 3211569) (lf 8560289170271767347292) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355901063) (lf 3309935) (lf 13355901063) (lf 13355901063)) (node (lf 132503030833297) (lf 9150422813661565763608) (lf 132503030833297) (lf 132503030833297)) (node (lf 189121772027928) (lf 131956832206950) (lf 189121772027928) (lf 189121772027928)) (node (lf 16980549845) (lf 6936768482219049484300) (lf 16980549845) (lf 16980549845))) (node (node (lf 12147957907) (lf 878300893987373086) (lf 12147957907) (lf 12147957907)) (node (lf 16711622825) (lf 1135030261869674524) (lf 16711622825) (lf 16711622825)) (node (lf 8265145767599913156766) (lf 1062947927746248716) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664527069) (lf 8560181047596826542106) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6241624093) (lf 1135023667417153620) (lf 6241624093) (lf 6241624093)) (node (lf 8523341871) (lf 9298023796645367906344) (lf 8523341871) (lf 8523341871)) (node (lf 132506789404841) (lf 1112510067527876678) (lf 132506789404841) (lf 132506789404841)) (node (lf 3318163) (lf 1071960072789819452) (lf 3318163) (lf 3318163))) (node (node (lf 7046766601) (lf 139649520631934) (lf 7046766601) (lf 7046766601)) (node (lf 1695939) (lf 9150422825756193669166) (lf 1695939) (lf 1695939)) (node (lf 140203907735787) (lf 8781280757807751200776) (lf 140203907735787) (lf 140203907735787)) (lf 3178813))) (node (node (node (lf 110512261111941) (lf 3391869) (lf 110512261111941) (lf 110512261111941)) (node (lf 1532083) (lf 1008893188418813980) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 135805658841139) (lf 16846151899) (lf 16846151899)) (node (lf 113643749955258445950943288) (lf 9445579719443640451084) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237015) (lf 107214867365946) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 131952939352094) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 98416626106394) (lf 15504007331) (lf 15504007331)) (node (lf 141304358985967) (lf 8707908122574102265882) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 4228112411) (lf 1117019164512288870) (lf 4228112411) (lf 4228112411)) (node (lf 8657575997) (lf 1135039058768003112) (lf 8657575997) (lf 8657575997)) (node (lf 8855486620552901755048) (lf 122052099571763) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391763) (lf 999907975236288582) (lf 3391763) (lf 3391763))) (node (node (lf 7181131823) (lf 1026922979286351930) (lf 7181131823) (lf 7181131823)) (node (lf 7449731143) (lf 1080969476167958586) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107241) (lf 8560081958509419560968) (lf 132507192107241) (lf 132507192107241)) (lf 3162439))) (node (node (node (lf 112711552868493) (lf 107215269789760) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564857) (lf 109962706780188) (lf 1564857) (lf 1564857)) (node (lf 139103322218701) (lf 1112516660436992008) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599019) (lf 8707854071681992327180) (lf 16980599019) (lf 16980599019))) (node (node (lf 3825410057) (lf 954870335466537012) (lf 3825410057) (lf 3825410057)) (node (lf 106115557187741) (lf 1144046257351671838) (lf 106115557187741) (lf 106115557187741)) (node (lf 134155989721314) (lf 98418102501424) (lf 134155989721314) (lf 134155989721314)) (node (lf 70926889590849) (lf 990888681219424304) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1297071879068287000) (lf 756690508969213980) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1153027620096901296) (lf 1135009372222488634) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1941613) (lf 999920069864292403) (lf 1941613) (lf 1941613)) (node (lf 3178789) (lf 9445804931310846591046) (lf 3178789) (lf 3178789))) (node (node (lf 1433647) (lf 126458870759526) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 1117015865776078912) (lf 6107586579) (lf 6107586579)) (node (lf 1007667) (lf 8707754990291166740488) (lf 1007667) (lf 1007667)) (lf 3162451))))) (node (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 11142328850567662002214) (lf 1035953268285292644) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430134419) (lf 1144046259633373248) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 1044909887320621064) (lf 2007267) (lf 2007267))) (node (node (lf 918828892453732493) (lf 125357412974692) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1466535) (lf 131952939335708) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811344076) (lf 1112519958971924488) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816699) (lf 8781650055176219508748) (lf 17114816699) (lf 17114816699))) (node (node (lf 1269787) (lf 878307492936286266) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 954857690277511208) (lf 139100906021037) (lf 139100906021037)) (node (lf 61029808365639) (lf 999895880608145456) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002337) (lf 1153018270220681264) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 124256760676515) (lf 1026906486611935260) (lf 124256760676515) (lf 124256760676515)) (node (lf 2654292) (lf 1135012670757371968) (lf 2654292) (lf 2654292)) (node (lf 132507057873069) (lf 1112518865097424988) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162411) (lf 1153042459476590672) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3457383) (lf 4764803079) (lf 4764803079)) (node (lf 106114751783085) (lf 6862999526919656341528) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631495) (lf 1008923978502946900) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 9445804897225986129928) (lf 8121131093) (lf 8121131093))) (node (node (lf 11879456905) (lf 1135014318682636312) (lf 11879456905) (lf 11879456905)) (node (lf 8120705081) (lf 1080969474154692636) (lf 8120705081) (lf 8120705081)) (node (lf 123710025162911) (lf 135799081926668) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768237) (lf 9445525683944693301274) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 981886983818403986) (lf 117661167542358) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9298010295745849426076) (lf 7084387486198430908456) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1908841) (lf 1044938479656304700) (lf 1908841) (lf 1908841)) (node (lf 141303419248833) (lf 891816085681651772) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11745419399) (lf 1116985076229275688) (lf 11745419399) (lf 11745419399)) (node (lf 127556839325832) (lf 131955758039126) (lf 127556839325832) (lf 127556839325832)) (node (lf 8855504637150434525356) (lf 1071986461673111660) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3473717) (lf 9445777921807710224476) (lf 3473717) (lf 3473717)))) (node (node (node (lf 145138219294726) (lf 3506547) (lf 145138219294726) (lf 145138219294726)) (node (lf 7084346957107568115856) (lf 1026930676404617240) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6241869851) (lf 1144050659827368056) (lf 6241869851) (lf 6241869851)) (node (lf 9298276040562678857908) (lf 8560081960708442816524) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295474329) (lf 1116999920575774750) (lf 14295474329) (lf 14295474329)) (node (lf 4228341787) (lf 9150620974244193681436) (lf 4228341787) (lf 4228341787)) (node (lf 141302345490653) (lf 1071933685114978316) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345131196) (lf 1044919782925271066) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832345243) (lf 1135024766928781398) (lf 14832345243) (lf 14832345243)) (node (lf 12819325103) (lf 131954818482216) (lf 12819325103) (lf 12819325103)) (node (lf 132506789388489) (lf 1062958375723958342) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211529) (lf 8781641074365243818044) (lf 3211529) (lf 3211529))) (node (node (lf 128104447402121) (lf 864790094165835828) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925339) (lf 1008908583192444980) (lf 1925339) (lf 1925339)) (node (lf 140203907735727) (lf 693629114774667272) (lf 140203907735727) (lf 140203907735727)) (lf 3375425))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11363716799950966136882) (lf 7084306414808068325404) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1810525) (lf 806241099449761800) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284664) (lf 8707754992490189996044) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671562903) (lf 16107724972) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860061) (lf 1080962877219045406) (lf 68723570860061) (lf 68723570860061)) (node (lf 827491) (lf 1062947928685772826) (lf 827491) (lf 827491)) (node (lf 140204578824383) (lf 8191201142220318539824) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12819095707) (lf 1135043458626453624) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 864790096044884020) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449976939) (lf 135805256138832) (lf 7449976939) (lf 7449976939)) (node (lf 3244315) (lf 8191345269503022563398) (lf 3244315) (lf 3244315))) (node (node (lf 163834346553390) (lf 131954281414720) (lf 163834346553390) (lf 163834346553390)) (node (lf 16040845519) (lf 131956429242426) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363505) (lf 846751502105542664) (lf 141303419363505) (lf 141303419363505)) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 136355549151352) (lf 16040468655) (lf 16040468655)) (node (lf 696403) (lf 16107962568) (lf 696403) (lf 696403)) (node (lf 2023651) (lf 8191345235418162102280) (lf 2023651) (lf 2023651))) (node (node (lf 13892722823) (lf 139651064135806) (lf 13892722823) (lf 13892722823)) (node (lf 2023615) (lf 6641611578635998052380) (lf 2023615) (lf 2023615)) (node (lf 9298154428528259072156) (lf 693631316415168524) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2072701) (lf 9445777877827245113356) (lf 2072701) (lf 2072701))) (node (node (lf 32437673615379) (lf 1116999922454822970) (lf 32437673615379) (lf 32437673615379)) (node (lf 139101174472885) (lf 1116987276863143976) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108608643271) (lf 1062946277069520944) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358904033) (lf 8781641067768174051376) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 160535408967720) (lf 810734804009386014) (lf 160535408967720) (lf 160535408967720)) (node (lf 1468229559387799623) (lf 125357748748388) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 139104396091621) (lf 1153042462899437660) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309867) (lf 1153043558988234832) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 3195245) (lf 1122439) (lf 1122439)) (node (lf 106114751783057) (lf 1008905282778464280) (lf 106114751783057) (lf 106114751783057)) (node (lf 1108003719927611542) (lf 1135039061720793172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566517) (lf 693631313797922828) (lf 8389566517) (lf 8389566517))) (node (node (lf 10109185075051814371347) (lf 109964250284060) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12416622761) (lf 1035937875927810076) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612375) (lf 999897532962947084) (lf 140202699612375) (lf 140202699612375)) (node (lf 139105067180221) (lf 8560136011600552755226) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4093878299) (lf 16107765955) (lf 4093878299) (lf 4093878299)) (node (lf 4362592303) (lf 8486340035802906968104) (lf 4362592303) (lf 4362592303)) (node (lf 66527500738601) (lf 1071960077420576828) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482770506746634698944) (lf 8707755018878469062716) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1384489) (lf 105564660170816) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 138553498894460) (lf 876623) (lf 876623)) (node (lf 1957999) (lf 6936606350433440595976) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 9445777922907221852254) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110510650499207) (lf 3408249) (lf 110510650499207) (lf 110510650499207)) (node (lf 8855301943827497287824) (lf 1026943870544150552) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8255135771) (lf 1117024664419237990) (lf 8255135771) (lf 8255135771)) (node (lf 974935) (lf 7305757406889440149516) (lf 974935) (lf 974935))) (node (node (lf 14295670941) (lf 109964250382376) (lf 14295670941) (lf 14295670941)) (node (lf 138001394393243) (lf 9298275991627431346204) (lf 138001394393243) (lf 138001394393243)) (node (lf 17181712606) (lf 792718200235491354) (lf 17181712606) (lf 17181712606)) (node (lf 9445872510601273245884) (lf 8191345245313766752282) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12684861581) (lf 136354475827320) (lf 12684861581) (lf 12684861581)) (node (lf 17114325167) (lf 1080980470076440616) (lf 17114325167) (lf 17114325167)) (node (lf 128108474212521) (lf 1112519963132674118) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326217) (lf 8781650081564498575420) (lf 3326217) (lf 3326217))) (node (node (lf 128105521160329) (lf 131953476108340) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906480269) (lf 1080969475765305396) (lf 15906480269) (lf 15906480269)) (node (lf 140203773452463) (lf 8707556831907562078216) (lf 140203773452463) (lf 140203773452463)) (lf 3547567))) (node (node (node (lf 1155085) (lf 107212585435160) (lf 1155085) (lf 1155085)) (node (lf 1098981675520925874) (lf 8486258964412544385052) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1567320846287716380) (lf 1112497968739041288) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8523849851) (lf 999876089399083020) (lf 8523849851) (lf 8523849851))) (node (node (lf 14429642899) (lf 878307492130979886) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 963880282023968798) (lf 68723570810909) (lf 68723570810909)) (node (lf 893029) (lf 846773490995847216) (lf 893029) (lf 893029)) (node (lf 9445881521099733975230) (lf 891809488611885104) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581552459926) (lf 810731505474502680) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197728433) (lf 864793394579767354) (lf 141300197728433) (lf 141300197728433)) (node (lf 876643) (lf 135805524607056) (lf 876643) (lf 876643)) (node (lf 3391773) (lf 9445723866517553774662) (lf 3391773) (lf 3391773))) (node (node (lf 130304812884109) (lf 16107765904) (lf 130304812884109) (lf 130304812884109)) (node (lf 22549241934) (lf 9150620990736868098106) (lf 22549241934) (lf 22549241934)) (node (lf 141303419314353) (lf 8707709954294892953608) (lf 141303419314353) (lf 141303419314353)) (lf 3342667)))) (node (node (node (node (lf 1597603) (lf 3211615) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 1008892088638734360) (lf 1450033) (lf 1450033)) (node (lf 14832804051) (lf 1035953272043389028) (lf 14832804051) (lf 14832804051)) (node (lf 2056371) (lf 9445723832432693313544) (lf 2056371) (lf 2056371))) (node (node (lf 13892968607) (lf 878300893584719896) (lf 13892968607) (lf 13892968607)) (node (lf 9076653869361316282518) (lf 1008905283046899740) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12913288357382577635406) (lf 846775145632071692) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 70926889361469) (lf 6936768489915630878746) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10404368998033204142098) (lf 123158390112320) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996946589) (lf 8486285992607378423848) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108608413863) (lf 1153057306105086000) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751841) (lf 8781650074967428808752) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 6912548903) (lf 810740301567524904) (lf 6912548903) (lf 6912548903)) (node (lf 127008023044231) (lf 138551888281724) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091565) (lf 1112519964743286878) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440943) (lf 1071986461069115472) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1237127) (lf 3342701) (lf 1237127) (lf 1237127)) (node (lf 132503030833321) (lf 7084387477402337886232) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167513) (lf 1117015867252473942) (lf 5839167513) (lf 5839167513)) (node (lf 16712114389) (lf 8707556834106585333772) (lf 16712114389) (lf 16712114389))) (node (node (lf 10403111059) (lf 1135014318951071772) (lf 10403111059) (lf 10403111059)) (node (lf 12953526425) (lf 1035951070067343388) (lf 12953526425) (lf 12953526425)) (node (lf 140202699579551) (lf 1044912087350706188) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653533) (lf 891797393983979546) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569883) (lf 123159530987604) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228341791) (lf 1008911880922071080) (lf 4228341791) (lf 4228341791)) (node (lf 128108608659625) (lf 108863664291910) (lf 128108608659625) (lf 128108608659625)) (node (lf 3195139) (lf 999902477678149692) (lf 3195139) (lf 3195139))) (node (node (lf 3288670217) (lf 16107536528) (lf 3288670217) (lf 3288670217)) (node (lf 1679555) (lf 7084360467899201519662) (lf 1679555) (lf 1679555)) (node (lf 13503584176538449985582) (lf 8190984947447971807240) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391803) (lf 9445804950002544263272) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (node (lf 483379) (lf 1135030261601239064) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 1144052859924365436) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 8560136003903971360780) (lf 2023639) (lf 2023639))) (node (node (lf 954862087250788484) (lf 1116999921246863400) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1126003273486450842) (lf 1008898686111252510) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504023779) (lf 891797393312735258) (lf 15504023779) (lf 15504023779)) (node (lf 69826438225983) (lf 9445723842328297963546) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 990895282651873420) (lf 131956697751652) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592305) (lf 1080989266169593896) (lf 4362592305) (lf 4362592305)) (node (lf 136904835670185) (lf 120958292295760) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260685) (lf 9445795918614033694780) (lf 3260685) (lf 3260685))) (node (node (lf 1044936279962468488) (lf 864793392700719162) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6376005711) (lf 1135030263480287284) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762365821102) (lf 792708306576998408) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3260741))) (node (node (node (lf 17985404941) (lf 13087637648) (lf 17985404941) (lf 17985404941)) (node (lf 417815) (lf 810742501396086812) (lf 417815) (lf 417815)) (node (lf 139103053766813) (lf 990890333439754248) (lf 139103053766813) (lf 139103053766813)) (node (lf 8523833403) (lf 1152998479011381260) (lf 8523833403) (lf 8523833403))) (node (node (lf 7895918115861830975622) (lf 1135014320159031342) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11658900736126696718364) (lf 131956429013022) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1099008067021611234) (lf 891811144321777712) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023841401) (lf 8707755012281399296048) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 4362313753) (lf 1116976280136253464) (lf 4362313753) (lf 4362313753)) (node (lf 1153027620231151800) (lf 123157785968698) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846266603) (lf 140746078945331) (lf 16846266603) (lf 16846266603)) (node (lf 3244321) (lf 8781695123058330501190) (lf 3244321) (lf 3244321))) (node (node (lf 1062952877965025420) (lf 123159664787542) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 2752593) (lf 131954818678848) (lf 2752593) (lf 2752593)) (node (lf 1153054011731804336) (lf 8117459179931387346952) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3260753)))) (node (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 167129056133160) (lf 9150341748868272947224) (lf 167129056133160) (lf 167129056133160)) (node (lf 6376054855) (lf 131956832010342) (lf 6376054855) (lf 6376054855)) (node (lf 9224480056518695862450) (lf 8707908112678497615880) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 113261375897744) (lf 123158389784600) (lf 113261375897744) (lf 113261375897744)) (node (lf 3825639449) (lf 1008908581581832220) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195735) (lf 1112497969007476748) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852675792889672658419772) (lf 8191147086930162090010) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120407194837147) (lf 1116999922857476160) (lf 120407194837147) (lf 120407194837147)) (node (lf 7084401006900703232156) (lf 7084360464600666636328) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076870068535266394278) (lf 990895278289027123) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224555201) (lf 9445777897618454413360) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 11342766215) (lf 123156577779752) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147913) (lf 1026937274816561236) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307497500845) (lf 1153049059969204328) (lf 130307497500845) (lf 130307497500845)) (node (lf 3309873) (lf 8707863122861712195676) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13356032135) (lf 3342703) (lf 13356032135) (lf 13356032135)) (node (lf 106114751733905) (lf 1008911879848329240) (lf 106114751733905) (lf 106114751733905)) (node (lf 189124053745688) (lf 136355549806712) (lf 189124053745688) (lf 189124053745688)) (node (lf 16980549813) (lf 7305703363693911605260) (lf 16980549813) (lf 16980549813))) (node (node (lf 14295441555) (lf 878307491057238046) (lf 14295441555) (lf 14295441555)) (node (lf 16711622809) (lf 1144037461124431900) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194654) (lf 1062926485860220940) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104664527037) (lf 8707755000186771390490) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51131384569869) (lf 123159665205334) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575611) (lf 963880282695057448) (lf 12953575611) (lf 12953575611)) (node (lf 136904835915977) (lf 999907980940656710) (lf 136904835915977) (lf 136904835915977)) (node (lf 3547567) (lf 1153024867290447932) (lf 3547567) (lf 3547567))) (node (node (lf 31339370061833) (lf 810743600102408238) (lf 31339370061833) (lf 31339370061833)) (node (lf 1794255) (lf 1026930677881012270) (lf 1794255) (lf 1794255)) (node (lf 132507192090799) (lf 9445363544462503018504) (lf 132507192090799) (lf 132507192090799)) (lf 3195197))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (node (lf 1466531) (lf 8412426952121298173980) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 806221308240166920) (lf 14967070875) (lf 14967070875)) (node (lf 141303956283625) (lf 891789697402585100) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2080579607) (lf 107215270019136) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026781) (lf 1144008873956327454) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772442787) (lf 990876586591281178) (lf 15772442787) (lf 15772442787)) (node (lf 141304358985951) (lf 8781713113267584204826) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6375596059) (lf 1135033563021803622) (lf 6375596059) (lf 6375596059)) (node (lf 4362543153) (lf 864786797510000686) (lf 4362543153) (lf 4362543153)) (node (lf 9150634525732254580904) (lf 122057803939920) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490067) (lf 1044943972181082182) (lf 3490067) (lf 3490067))) (node (node (lf 19998916654) (lf 131953878761530) (lf 19998916654) (lf 19998916654)) (node (lf 7449862223) (lf 1008922877246472250) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363565) (lf 8707655911099364409352) (lf 141303419363565) (lf 141303419363565)) (lf 3211591))) (node (node (node (lf 112711552966797) (lf 13423370384) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515687) (lf 954857689472204828) (lf 1515687) (lf 1515687)) (node (lf 139103322218653) (lf 1062947927477813256) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 8781641047976964751372) (lf 16980599003) (lf 16980599003))) (node (node (lf 204809) (lf 123158390014004) (lf 204809) (lf 204809)) (node (lf 139101174472891) (lf 783720904437121064) (lf 139101174472891) (lf 139101174472891)) (node (lf 134156258156770) (lf 96765009854512) (lf 134156258156770) (lf 134156258156770)) (node (lf 1729453183866994752) (lf 999895880608383024) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 158333969612828) (lf 94568470151196) (lf 158333969612828) (lf 158333969612828)) (node (lf 1630403) (lf 1144016571477246010) (lf 1630403) (lf 1630403)) (node (lf 200118431989860) (lf 999920075568562268) (lf 200118431989860) (lf 200118431989860)) (node (lf 3195173) (lf 999920069864292432) (lf 3195173) (lf 3195173))) (node (node (lf 3288719399) (lf 16107962512) (lf 3288719399) (lf 3288719399)) (node (lf 12470404365078758055954) (lf 1135030264285593664) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 679987) (lf 8781541966586139164680) (lf 679987) (lf 679987)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p31608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fc10a51478bc6451a8a4c3cd003e054489b51478cc21caa8a2c1c11fdd450e3b5878f903e1e3c0f24843908618028a0c01f028602cc06c513f825e04f4761513d858a371a89dc00d025144e61628ecca26f07cc0445135825e38ba899c1592189435609790d4a26303fc025512f82be44b607f817aa25700441e45129875a104c1fb846d224f432c3f950b582d242d2417c82f10b21fca892c1fd0441448e206848ea24342c4039511f905a215c3c381e08e93212c3a4804aa23b104c82e511b851a0dca88cc0e71f91445e3ab87790305445651482e5146d444e42b87d08fff214c3ff5111833a08523b9c7d30ee90b4e12e82d28ec71d8c42b8772a21f00bc051809ca21b04ac818510b814640b2884c02f0036028c03551078ff61dee3e2877aa20b44041e450618cae4182881cb4d0d1944062bd85790c3d43fe0ac90fd86b205fa87dc78d0ed2046287cc1fd03c543de277900aa1eb13bc2bf50f383fa056405050f1a1de3d8c1ef8f5ca1df0f641eb8f74a1db080411050d1844207f486880a0a1d700541e450e981f2034a873c6e10bad439623b83c8a1c71a0416950e18706187a86fc0ff03051efe42c87bea1bb0adc1b950db8f0e215c3de50d9a02620b286bc103052d1f0641d87c0a1ab0b14179475b8f8a1d6a869c13300e943460ac817ea19f0d8c0bf477990761de2866c78710ae1e6a865c8591015431e1ac90c6a193195c21750c7836e088a862c09f21870284860c02f015542fe22986e1098e130285ec02f0146026a85dc13d08dd42e605986cea16f16044178859215142d605990b388be048a858c75b0f8a1fec1fb50af87ee42b611190ab8f3e1fe2854c7f307ed429e32b865309894296143861b0a3d428e1dd83b50a2617942ea50a189da06f4298c53107111da641d8768a13f179c2eb509d8d561ad430f509b8372406284cc1b7043d425e1db909584c2097c00c5093836e062a848c759211f207c3c781e08f3f207c3cf508d8ff6204c845c3ef075a11b2844c3cf0111421e0e7810300d942160cb8508906b207c41a44c38576041225fc4c3077e12fa841c5c50b7a0f22077c0ef08591eae329834b0f551bbe32986eea1030c1c34086c684df0974180826e85a3097416847ef8fde0eca83fc7d30fe541f6039907b87de41e63ad87c50ff541de15980d085a30d2416846678ca2199a812c651204941d642587488cd7194415c85510cd541ce328866aa0e321644174feb8ca23faa81ed03d04cd41be15f8feaa0cf154c833506d868a1c441bd506b82763a72165c25702120b2a834c257059521964338864a0cf194415e8664a0cb0a341bd505ba0b601ca3e9c8590fa5418e7eb8750a0bb417403850258aae4092830c401085d417e039905d870e416e3ad87c50fb51e9642987a48f6b219c3da50598a7a41623d4c67b0f52414282cc1a10a41415e279861e8f471e8c13350558ca215343325053869e17523d4c5e10d891cfe39f87a884cf095413350518ca619ec375504f8b2e1b2a428c85310a1413631d86c8a097151c2fc484184ba21023d1c7a3109d41263a988590ee91f3639f87cca08f3b440968e7aa08b135c27b4841867e0b42413c841104d410e3288635207e09fc33250418ca218e41598664a07f135c290503d8f921e8e42f87a28f571a1c37747418e821eac13c482390ce208a81dc617052d40e633d86c503d61b2281bc25d0ca61a1c30f503584b609ba819c67b0dd91b3e22c81228d971b3c30286ca9fb3299c58f82e3164d2d3612e82d08a0319445a644fb8caa069426e851e86fb13ec303850086f30df413e837898ab0ecc03b8fd90fc9300e6018c530df23152818c0b3024540be32084f6a01b1c4c1a286ee9057031c39ec01f01050dae1b8836b052d14c63ec85310e7a20aa804d009201a20c641887d590961f52816c3cd003e0544041502b857219aa400c7d310b22002814c20704f21e5c42987ae87370dfc1cd50278ca2409615e866a94870cbc19e8a428f3321043cc502385764086075810483b7068429141d583aa09fc0ed4a4b9496295280fc2bf0cd52d3615f8668949b2d545a884351699292e52684351495407631a8662a03703cc25b8351085a1854377501980e6087c80bc75310b21e7280ac09b013a01ac03480f3069a0aec7e75011a022404e42b8786a0231d443e88387201f103403b812b091d40362748388a01701cc39dc7550e761f541c4500989d215fa803c757200b20ec407500389de0e22800c1a5034617527ffc63b0c3d3ff639e878e9ff715cc1e44ff9871206447fbc7d90f07207c3c14ff588b6187a3c4c8590f113fce22f83c89fa73f4c0394ff1836e3fbe01380469fdb15b410081e09fd718cc3334fe983723f9e276818c9fcb003c0048fe3839a01aa7f0c2b706f53f7e42f88428fbb215c3ee4fdd84f21e8443387aa9fb71e1c7ecc8570ea11c1e1a8867b0e0d3f5e42b87629fab20d440f87589fa706343aa878190961e02383c653095a1c1c37740c38176030c00c4fd187ce17627e7c65503420a5a7e6c34b0d0e0b527e5c3eb01413f2615b81048b9f194c2e78c4f835214925adcc4f0a562d6a7e3c1a10a3d3f1603d81fa9f8703ac2164fc18396071414b4c398c9a193c61c4fbf865a0cbc5de4fbd807a0e727ddc29b05ba0d92284c4d30a113ee614d82a51465) (ReplayFast.packedGroup 6 0x467c793837f07ca0f242bb82d2a49739446f380ff00e21d643aa87571ffa41d43bc9175229e012c7938021036e0f949255183a30645d28cfd175004e0f6c20f919ea4a30fa41e4524f82ce49361e481270d120b4a925cee3248602840ac817aa307460c3a35249816a109c205524784fa05ba922c15f0896045a921c1fd041e3cf4920c56d03c148fe01b8039052d42fe1ee90bea2e3059c8b8523d8166489c818523b90ba13128ecc56923b2079291cc6e109a148661bf9218a46f040414b5235807e0a5a919c38323dd48c62b3857ea45f0f2c35e8419091d48b6038875524571f548de52298ae63fca913c48f024e48961a4881ea44706f47f752218562041290fc73b00e121661f18858a43b007c04442c9858e0b247ef521b9fd21e0c3ec91bca43315cc8c7521784c6062a90ac6b71fd547de31c91f6a427034432280d2a4233ce4907c4ed201548362bb920b8aea187a904c6b70b51481e20f8390a40b02d430f5203a2de187c2bb83c8a403138c1c451ff8f5e205a8fec56d0f5d46ee1ee91baa3f740fc2ea51f983fa42162b983e30bba42128fbc2b30ccd47d6209905e81b7062c13180d581b6001c06a51f3a326011a8f8c4610c3d47be1e585a322bf1af4356916f22be187a8f6c347103d45168c89144a3d746447f851e987d642f28cdc15923352cfe20f8b3ea3cf1e247f651e58796478e35b85a2a3c301dc8efcfdb1fd9477639a9154a3b71a3c2d151d9a02645528ebc5030725475639987310cf61bca8e9c34b0d0e1bca82bc4f520ad47461da83c10b4d473e8488076a30b1e048c251cd880210b28e5c5730bc2169a8e4c5730bba169a8e3d193070d4716223811aa387110c23651c18eb601c28ddc4ed237546fe3ee87d0a37b13b41c451bb871214143e887dd072546e624c881b0fc546de31e86c8a36b1f743a251b383e602028d8c01f01b146be3ea8386a35b0a5c8d5c0ed01e200628d4c40d070d3fce1f38ff2a34f00d400c51a5a3260e228d1c64323430ac481a519f8e8a1f741c8519d876a020a8cdc1fd01314666277917ea32f00cc03351958f221fba8adc805104945563a88074a2a70f9401d81fd014143c62098386a1df111c08c50e3888e1d8285fc5050725421e7e0824ea10b144c2ea506f841e027a80ac3e307312d8e1008b629f7707f4436c56903c1219e1f2803b0141217e28a81ac90bb1a1c1a582d290b3144c1cd48578386072414b485387ca00ec04d484b84ba454a424c02f2029211e1ea83f08f531c143d4484587d64552421c01d210d20ee32690848a131934284450b8c9a142a212c64f08491976324865c8db7192c36d46d98c961b62410c32d1f75207e12e90e2902b1f94878480787d2456a3f2c3d521dd1f3e1f390be8e871f3c3a147bb8f9e1eea3b8c7cf0ee11f1642987e48ebf214c3af402d90a600b23c8c7c50f211e163e287848edb1f143b647af90b21eba001c85900051dfe42c877e88a3208422840af904202ba402c85f10851cde42f87369007217c42e47b790be1eda3b7c85f0edd1e4e43387928ffb207c43647c3903e1f0a3f6c83b10091ce642587388fd7212c40147e190961f821ffc85707fd1d8642b87608e6b215c39a47e990ae2052300c8490c011f9e42386008fcb21143004451900e11421ffc7fd07fd0ece3f583b28f631fa41d947af8fce0eca3d6c7ed07651d863f283b284f31ec413c475f8f5e09e23aec7ad04f102be3af80ae8e871d8405747378eba02ba016c7430059000e39b80028e731ce400147358e6a000a82cc65120dd19ae391866aa0ab195482c40ef880e03ba819c6532065410e15e90548a6714cc821503f8caa40fa806c6532019406e329901aa03f194480f501d8ca24072815c6512055076e32a81da873b0dfc1ce4fbd86fe3ef2375c6530dd53ee61538fb885b3097416c42d784ba0b5a379c6530de51bb632986ec88170e0420546698ca219a2332c6510cc9198e32886628de3194c37845218caa1482627c655189d149632a85248a3b195428e4fc78caa3f1a28fc6550a3d148e32a852287330dfc1cc44e1870613820c3c25f030d3f0e32b8fc28857195c21544338cae10ca216c657085910c632b8430a2e70fac8b950a58c22429261cc6491871206e41d881aa3271f4c3a351918ea61d1a8c7c3e3079145be22b916ea31b0ed41df8488a317082414b483d903e20f28c4c6d30b6d461e1f5820f0ba900ce01880328ea721643a98072806700cc14b51858eaa01da8c1c8590ea601d28c0c4ef0ad245fe1c488310afd45f600d80828e9f1f143a7517b8cb630428bcd07b00e145de34d846ea2eb009c8a74fdf84f218047ef87aca2e700e4108809ca2e3059414b516f88aa187a878d0f107b60f747c6516d839e0a5a89ac13922691dae7fe876a8f6709e43e787b2a2d70b144ed476590b21d928b4c2b506e5459e2b1856109ae1492405c46f101603fc42c8775030545960fe81af0435456e22f816922b5458e7568e2b0262394a756c12d02763ab28b0c8590ea5457e1c083c8a2bb45440384fcd84ba3f32407c80f10761f5a8adc12322b3003404d51138d0a1bba80bc073202e088a3c3d1130f0d455e017801d00cd455637182130bad454e871848c85ab09741a482d4a2a31d4c42c8747229f03fc022514d827204bc09e8e30885f195c1c0842ea297)) (q (ReplayFast.packedGroup 6 0x177c2d1527b8c5249ea39fc62f05de099c352873f10c530de3da885a9853195432985d09497292c98b8c37086e30a298bc43b0872309a98ac535207d4c4e019806ca6232d1c60c852f18454c3e20f8e44a13f1b8484f449d82b2107424e525da4ba0fca986c7f707e5401e803846ca4ef0f5c93b844307ae1eba921c447092304c4921448b89160ee4248530b869a0852984c0f101ce01a2983d00508e110f620f843ca497006c925530582ce059479b5303879e1cf2980c10304d2034297fc56903c94bf60138390a5f7104c97cc3ef25ef41fc1c352f5826a01c28cec01b233a443a979c3eb01394bc689383f2a4970f3c92552ef87d6443a2d6c6f10dd609f430286668b4b16941dd85aca5db129480686151f854bae00c909503460a5a33ec67d0cfe0f22974c2bf02090cf619e86d8a5cf14a428441e38402078a972c4430f5921661cf803510b13c9e2758f26a06719dc8344c218c5a11a43504c1b80760f9404e4c178cde1b62382c705069e171c8194b498b821bc25a2d0830dd90b5608e82d49687305c5a48b450a522d0a60bcc1b0a5e14b460b4c1b984214ac60d52e3875e1fd41f852e18ae616a296fc67b0ddd4b76221846ea5b7114c1f383c8a5b317841f585d4a5af0f641f84fd18dc23f4296ac3510de54b4e205920ca46715cc91983c8a4e349c481852d188a612f2967c3c70b4d4b361e38488a59700dc1b552c9803e054404452c788be4b160a19030a57b4af48a752c3a0f64b0609d8070a57f0f548ba92bda20a0fba95dc459024d4ae6052902ca56f19442ad520b8b5a169c33e920aa56b470c62ac44318a94ab60fe809ea4ef1fcc1f7525d8ec21fc28fdc56909d615fc0c687858f0a20da8e3d223108e44163a787fa8e6f1cdc3ae4ff7837a3f4a7eac6b7090d3cee3f087f49e6b15cc2f0820f07d645cc8fd85a6897b0fa425e4f278afe3f540394eab908e41e40394de7898e123268dc37f2209212e4258d1b0256379c1dc83cd079e3cd479d81311d5602cc09382c31e4d3b8e28b82969bcf3b8c6f3884b0036346c09580a301053cf67fb83889e730f841cd4ee39a36212c77183cd1e6a04c475583b9025602cc09382c3079e3cec793c56909de49da771cf2707ca00ec1bf884b1a3604ac39e80a51dc63ce475580b324ba059c92684591e6a06dc07f8413238e012a79ccf2707ca212c68d812b0e7a0294771801f011204c479a81f3036e03fc02587470efe1e247f4818d1fda3ce42718f3d0bba144c90c85730b4617542e8845708a61adc10986eea55715cc2eb4f279e4e009c4258d1b02561cf40528ee3003e4aaa92ec0b32062497409052a3877e024c8184d1d8c8640d268dc84b1a36347400f92a3255a379c051873d01020ed41e790bd221e4a0c0f992b39e6e08940739156a55b4a8c42591811e76007c1e78083014a3b8c0db92ad07ca00ec07f804b0e8e1dfc3c48fe9031a3fb479c84e31e7a177490c85730a2611042d1839d0baa174494e867f042612bc79a86b70ddd4a7e94f8388a5634914957c001229d4ab6951884b003e3c9c01391811e760f3c04180a51dc64aae0db8ff10e8e1d1439a877f0fa602b40c5826323520362954c57d03e54a9e8ff8498a54b104c93e528d8ec24a32951c84b02a23cd40a18eab2543111c94e529f9fee063294ec41325114a6e19a9028a5330f748fe5297a3164a560b5809aa52713bc1c55291888e490a947c7e10f614a364049242a1d30e1c022840d21d14a2e1d89242a513490c8d7880ca50f15a43d752858dc21742941d0bd069a443a940c3e902da42f2882c3e3220948960939225024549f693e838690930f9401a839b10920e6293fc3cd0296020a93ec80f238549ee150865ca4f30a4410a527783ca1e1e3c38388a49f493c3675275891a122431e867d0c3d49ce343834b0dd949c61a48126a4df1fa424c526b87d205a485e525f90061a7a925c0a920df07b40424e51814a41ba62ad0050765260e16181269097346c68e8e51249600bc425837f07ca007462a812b025a04ec7558f3501660064367816902ca059c4c18399073610b40d28417052e040c0694c5590960f9462a5243882611b2918c1a509ba061a908c4ef2461260e728884b24960e7c908484b9ca2260c095812d02763aac79a80b308b21b3c093816902ce43dc79d83cb1096133c35b8073091e1d5420691ae9e6f00bc053918b10ae49aa4c1c98318ab394492f8e5124863b8c03887550faa46f479c87591ffa07c47f68f3d21ee0e2479d84e30bba15cc1e585a693070fac79e83e91e6e0f4c72889831e6a110c62a498387d23cdc1df8f2724de3aac0a3903102ca024c218841f130549be1f58f3d07d23cdc1e98e51089631562b68c54a4db0a5c935c10322ad49a60798430a4873944925802f014e027403b8fdb2485499e20f8801870e200421e516d838e45b2932c44b24c70f7c3b05261825a112c0af8499102e20643b287e1022e00041c8518b8136462c04e525fa23a3cd292ec0a108c60d1c169525b8422084c14b5259882e483292bc43702f549560b5816d052d462e1a6918aa4a7051c0598126a49739446f380ff24963cd409d80710eb21d543ab8ffd20ea1de48ba817b1e4e05641f2803b10a6028492180aaa49739446f390f71e760f2c925812b025a3aac22c80b32062049c0b481671e6e) (ReplayFast.packedGroup 6 0x50be9958d34a79b0f2c9e6542d86fe0f22a15c56d283150a622c918ea84f095ca12c56d284701cc7ed81e4a843504466d541fa0fe0e22a0ec7590f1f15b43c7541b89da0642a0cc25703c9505e96b884aa82b0d8c11054138d8641e20c8c0730eb21e0c0c8541187124ffe83f92d6a5eb110c24c51c5826a4bd4831825904ae47128eec25923b9414e82985d0a6c7135c29b8fc6832309540c850b9828e42e2849c25521254b1612a818aa49f095c12a813906b20bc283cc459029a123a7abc3d91ea34c6c8de4f4983de021279fc14f22f93ad62b985d49cbb107c1ed84988923124479f42bf857e199a6f9d079258114c62828530892312448908e5c89233cfc6f98f511d6a3d5c1d683f70fe6432c81684911e913d5e6f98f57205a3d227abc3ef0fe6432c7a892431d6937ce0df80a31be53d460df8df3014649ac7a8814322fa0f344258f4907ae110c0df8df3014645f41e78f571096489e1f792870fe5438620991c29fef0f2c2444f59817a0062799cfc104a106fe0df93fd1cb93bb6010914e9a6713b47fb4d31879219d61c090e0837f06fc79f4421800e002c92741bfa7fe3d241e68f5907de1fcc3fa87d320ea0e1c206815125920d5c75a81bf1ea20fa4229848f22ea3ccc1bf83c90aca16349b14357879a05440598459244e4b120dfcf5907de4ffc7a4902d0fe61f4c1c383890c621fec3bd87f520ea1fc43f48d311a66112c0af87af0932126c05284d507f219d4776860101fe453c210804b030200940df83570f653d669ff8f49079a0ebc1eb83d507b23d447998f5908a648649b1cf57079a05441fb87f320e21f4c2c09363070d4ffe845812b02623ad497d83d727fd422e209908aa1d30084874540f814a4bca845c3870fae1f5480287f5211550361d683eea817050c85a49f9887227e2a04c6370cc540661009018a80f110c1ed8760a80b17542e983510af6500e25686eea3f706f48fd5401804e481a978c46d07ae4bc29ffd0b51ea14ff6890884aa7f702cc09453f9880210aa2ecc02f014e4bca2e9c5d90782174a9fbc0b30241481e1ed9206a7eb1bc43d5834506494fce33986a0a2c745348b153f18c4a14bc9f7c2a90cb94fb629385f8a7d718bc13353e98aa6409a9f3c2ad27cb18fc81a47198e320ae47f553e388fe13423d2c7a504cd4f863399068a7bf0d3c37853dd8df21b6e33786daa7b70d1c2eb53d98bba168a9ebc6770db54f56271921e856718e415953d386860dda159c2b30cd14f46159863920694f3e18c848e8f831f043ab53cd8d8616a23d8c7d50f614f2e1bf838120454f2644280188e071c0c7f553c7869a01a403593090206067414b53c585760a5a9e1c31106f14f061b183f3215608829dfc21f054608829dec0690aaa019a9ddc073277345843f992d6a76f1b0430f534b80464d2a9dac03b00314ece28d8296a763050c39e53af888e0b1495653ad82ce02cc92653ab86b204f486f41e38ada078a882c027220a211a9d4c0ab18354e9e10f879d0f3e1e243fc93a583c24e8e1d783f08b7300ec3fc85b9107a0ec42d953a1806a01aa9cfc2c503c94e7610780a518354e6e2b690e2a73303e40c15127a24e11ba9cbc54706f94e560f4814f003e02940405393878a00629c8c20f18354bce10792f2a71f0014040538d801e13ec1cd483f8f2220fa9c5c03507354e2626b851ca20b441402351b5865e40a285fc0271fde46d485f5387879a052c8be5385828a42d29c1c0b10202035a9a7c56d269d16e61f287f90fe220f43f4849b092e056420e80a1073a07f428185b8a59f0ee4967538184ae0cdc3d9537f832e142e269850aa6fb0c4c365537b87d600ec28c839aa1d7118c16790eaa6f315cc1e592db22260f223d6c569058a1eb49bbcffd25fd4dd61e781ef010d4dce1ac8222a373009c20f91b907214dc609e844322ed4dbe09c8076a55b3f5c809811903be0564956536d87e620be417857ea6d70f2c1e38585091d4da60138392a6cf06dc023536586c6060a9b1c68f2245203e1c3880f08d54d86079842ca6bf04ec9aec46f23834704409535b8172102a99dc0ff26754d668318070a6af3f0414b935586da092294dc6b90b493f5622984c71fa9401e09d900700e948d694d81e4807b00f491a5353a0f2211a9a8c16902514d3e36985b2a66f3c6c99b8ef6a69b009c022534b804a1d02986c77926194d260b382d2a68f42c4038518f86fe463a9a2c7a104cd4d0e2698fdea68304b4038533f80760f941cc533d856e0dda811c0eb21913ef6146827d0209150e2a184c320463ef299dc04b20ea1fd41fb533983120bda875d0eb024d4cde289855aa66b404c0ef533382b23f2a998c23906f11d263a48754a65f054c06a532d895a3ce61a886f096cf0f340aa80888197432479c842c817f032c05f801896cb01942aa83a894ef2d945b38a7705ba29ea5b3cb6505be0b8c5b3530f8a2600ec5c3c42d07392d9653c8b6505d22dba5bed30f1c7d2db69968b8716da0b745be532da65a2dbc1728b66a65b0b841758b64a34b4694022532ba6360e228d8c25b04c246c2994c7690fed4c9e2ef92e0a64b13cc8b75323878e0efc2f1850d0ba94c8628c839c81db03b400c531f89de3a2a60bc66f182e1a844018868a63b3034522843918210fd61eb83f4a63741fc1f85319a0fe0e1298bc3c70772))) (q (q (ReplayFast.packedGroup 6 0x13f23ffc15904a605a40b593b313f9063e2b983eb1a96175c1a892d9012a1ea411f81a103ae0a04157818f02de10942ffc321023a0ca2212c6b925bd063e10b85af04e609d404a8d4b0ae64b640d08a23040e1e5c3ff87a903ae0abc0ac93cd07d6175c2ff827704ae09542498169096e063c4fe8bc5071a1092511c7a903ae0aec157823f04ae09545db8bb51446063c0bb811d151d352e04a87a903fa083c0488d2d138a316c2718c838ada360262dd2cf0b4a1b0ca2149c5990634cc6ce434b8caa4ada04ac0950696096412b8073135a1d4439a8021138a093404e833f1aed271603987591ffa095c2a6c1fd03bd02561a58257012a0f2c36193cd0b4a0f042b283c709c6403c891802113890256129834b1a96025462d91dd0042026404d81fd0782511a04ac2530696352c04a824d06de363204ac095012e082c0ac82530696352c6c686b906de169412893630a9e15341cd872b13fa194c0b28fc09a97083c1f5857318524bcc2eb824b013e03c41a88fc086970d2c6a58d2d9a5a04e4a254d2d84ae50946964d4b8696083c6a58fcb001a00848ee812b025a501c09c86cf19a5352e2b992d90a1a145428983eb041e175c614825306a2352c1e591ef0b5213d435686b70c3e0e049bc4d4b86a20564129825704aa27f40b48165052e3f04124836b055a1eac5e449f38a264b621a5c9f30f520d2c6c98d4b07961b0c9e685a507820f1c27180a10042448a6a5cc5b23ba008405083bf07ca510c6a580271905316e129910d246e04ec23192cf08c2316c82b4d93a86e364a9abc48f081a404682d838a9b27022c049834b13e6363435c836f0b4a09242a7854d038a4d8c395839b0ca640426c6c15904b2095c6c480710eb21d448b08ffd1fae1fcc08a942b1ae233a40b483f51b2536260959237027605a46c48d8d1afa4fd426686d317610d2e4f9825307d615cc96c8c290bae144c28a93cd20223f2c0068021006e47749ab812b246e0d2c090501184a605641a889fd02ca4d5a4fec25904ae48dc038875122c23f5c3f9811519b6211c66b49f383fa083c0489445288e15941e389f304ae510c36189fd0b4927ce12b89f303ce1b0c8085447a88a169c2d484f309ea1b0c35789f32866094c09d9237221a316c8f8544587720f2c4f99443a21a50ce03887591ffa50aa886d10d246d27ce12b8d8913e64b02a17c25904ae04b4038875122c23f5c3f98115248a056405083e91b264b5c6ae4f3d8496093415a81d685ab09542d385a5076a0f2c34093e70142501c16a8a98831f06bc79e84e3031d3cf612a85a70b4a0f2c91b8f3ca80f04e409d8d1ea46f04ec0968cde831f09540c75189a46e465a79ec30906062a620c7cf3d031d43e61ef918881db00bc42b805d01d93f6e6b88d55288e50aa6c0c2570f0e079a6bbc25704aa0ed41e085a9103e338e9f38bc8942704048ab49cd827245e23d4c7a9284e17ac2ec941b1b391ea62ec80a70f520f2c4e683d307820f941f485a70b52138c35686b70dd6338c6c08d771aba1b4c5094d8198ba50ba671cce31a9527363d489cd014e00bc12b809b013a0d340fe8d81103e277a6c0c3cb04ae16a42d28565078e27f6271900f03cd27ce7ed81de939b27342f685e10bd61ea436183cb014e27f41e983c107ca0fa42d584e3285e338c62e8d771aba1b4c90f812b27ea0e844f94ce39ae23176a0f884693fb029c0178257013a07f4a2180a7005e02740fe89cd0bc21ea436183cb1ae227f4a1a85aa93fb095c2b281e71ffa1fe41fb49cd8f521b0c1e585a90b4a0f1c271900f2246008436183cb0b5215941e08257014e271687c809c8f531ea46c089c50bd617842f691c5005e029c62e83d3077a0f941f489cd260a336c6b18d350166007428284cd003213ec4fe49cd9ae234b409f9178938b36048e287a92892176462e83bd0782169c2d484e30c7627144e69421005e0074059801909b213f24e6cd2d027e487a4e2c5a9014e095c12a81cd0496094410593e7103e27123d4d4491b0250cc2f091c518ba0f4c1e0944d0f5216ac27189bf8276487a3d4c3e907ca029c2f085eb04aa1afc3d4856d139a00bc00e89be939b338c66b94070fe251124dfc3bf077a051405990310032049c04b84fb060627344df85b113a9513697d8d70a88341fc1fa543398ba0f04a1a85a69b0317646c494330bd636047ab8d54a86717646c4944928820f04a1985a6a88317646c4856d014e00bc12b9441013951261da8c5d2891512e03887590f86095c12a819105ea138c34785a4a88307f4a2054498bb2509c6c44c5da38a095c01780a718ba02740fe856d03ce511e7fe87592581511696b8cdaa88715b4a20c1e71ffa1d64039530587b24bea62ec0a7005e026c2ec825318ba4c14674543f814e0272930c3db24c14fd682893f4a3730f6c8dc534f87be4d3a972c3d725c94c0600e9300a5b3083c96c40af84b202ba3a1c2590e853d261e78f48a87b0d0c99e5383803a4e0a9eec33327b94f5e19c93d6a6ff14ac9bf532187c64c828cec0a3233940ce19c90329ca30fac728483b8a5620ea964c3cd25914f9e18793e6a0b31c5c82c40ef8cae03ba821c635208550ee1e085a8a01f1e2c7fe87d50eb2403c1c554398ada0792a1bc6c30b4a50d62718190a247096439a91dd0fa204ac891838aa8673554a18c4e32821) (ReplayFast.packedGroup 6 0x88499a879aa38b1edc3ae51858166050c069514d88864a9a86cd24121b2484289dc45f27f544a693a83c8a247214c9858c1a8b6b08042da510d829a122a870c02f0146006c85e93c7221d424e0a193f6a01f0d8c111482f905e0fd27f1c3cd28513f6e09c817e93e715cc4f94a2388b2288a756c45924a536761ae817e849b082c04f83430499364e017943e9b1b01bc8a68eac9b134fec0ab4d81806e4a526bec4ed1d8d35c69208f849ac705a46aed13b1f9535561dc83c70b5134d601c918a9a47082c04f4d1f8caa195c683c03b0739340e1e585a526d616aa67ac56d0f121ebc086943899df04cc162941d00ed33a61ec83d71f4133961ec83d51bfd336e1ea83d71bf1335e0f584fb8d861692076c4ed253d017602e80a71836082c104885307ca0dfc017801d1426455c84a81031e6e068432a839c80bb029c60d820b10a60f942ec802f039a0724076805d07360e6485280f31f9d03b60e481cd014e306c105820910a60f941bf85d9005e425442481a1073a195427d80ec999f00bc00e83a100d531c60f593cc98c70f2c9014bc98276470a5dbc3b528752a9e1ee92fc953302cc91247a9a83e0fd23cbc3d70f2b112c3b045fd9c0a382c2fdc4430ada498a17ac44708863b1216ac3e9005e029c94b42778896057c08c4275805e029c00e8fe284e75034237419184b60974193411b84c209740934057813605948c5402d823600b416a807322c21fcc02b402d80e61d643e18ffd023600b4233827504e6095c2be81e503be50ac1d782070f2a200c83e85fd0bf6095c12a884b02720bd4178835d0d39046e01686c30796096412b80730eb21d447fe8fd7176e50ac1d783b10aca1e5c08d827719d20644a0d84e327b233923cbc0730eb23ff40168bb70aca0ebca15827720f604b466d427780e645843f987550faa1b0c1e59079081a0e2c27185a307e635c4a0d85dd1ac500b6016827705aa085c6be427780e645843f987591ffa1e0c0168277238a1e5c66d88471fda424ca0d8cd719d2318c42c8ce48f2f01cc3ac8ffd0f06095c12a8c71285604ec0a281df28364b146b88d630432177454c8aa305f22a9a13bc07322c21fcc6aa8057a7462eda016c05700e61d648b08ffd0fe600b469a81eb17924714a0c93a319b500b603991610fe601bc3d48cfb108e33d4016804101560fd442981691a0d00b612c87510e6a1d647fe827704ea09cc12b802d0f2e50ac10381de8f531ea402b80730eb22f2412c87510e6a00848b087f30fd23ff46698ccf1fb63574a0c820f07d617842b98fcb0bae110c1d781590da2126a669c3e902d2026c11480a0999f0fbc1d7941897931f0c7fe85fd04ea09cc2fd825704aa15f468f813905ea0bc4a1581df06ba081c34e88030f291ea602b81eb0f512f168c28fe88f53340c69a813b258205143ab90b5200a4384683409588c647c202bd4350f52015c04a8bc519f60b5616a884a978b02545e28ccf05aa096412b8cd3025a2f22667c095178a051c85a82d5176a348a5e2c25904ae33bc09c80710ea245847eb87f31b022f146674d8180e245843f983f51a0e1f060b490b88f53015c04a87a91b0233ec42592c10f82493a6c0c09500ae35f663887a89aef0e1c6a5d07f07ed34d666791c51a0534b61eb92fa80af015c1e586c30b5615945dbc2572845015e04a8bb71aaa4714960813b19b61d643ab81451ffa1de480290b51aba110c8e1846f081a1a3c02b8ce38772337e1e385aa80af02cc0a28cfb04ae01bc818815902f605fc0ef80f912fe086406980ab00ae298a5dbcc71176d320e960813b22c21fcc89483ee98e3095c960875922c23ff43f983ef18b70ebc0f24bb784b2095c5db8cdf246e2f26038875122c23f5c3f98bc5a81a046a5dbc145216a35f45dac073151f0f5c83d4a23a172051c9d647a99a3e340c16ad24f0f8201ca04ac7a9012a17ac2f082d4938b1e443fd470787560e6a16ad4271389063e1f480a081e30ed41e085aa812b0254129818f1a5a083c1f5857325b24bcc2eb824b049a027c0788351056a3f3a04ac2d509c6094c0c78a23012a1ea45478c1b049606bc38389c4951f0254129818f14460b540fe84e30f52320c4e242d5831e4b3c2d286c305aa44348ee802123a2026a16ac18f0b4a094c51180950f520b52511c20f07d615cc96c92f30496093404f80f1056a0d9c7e747ff899e12322ffc5750a3d068632b80f3052d063e04a87a91a96063c69689c50342316c271886728221c1c63881bd1ac506863d48095031e27146968d4b011650bc16a85a509c650842ff824906de06841e5814d08b24d5a2ffc0951a96063c045942f0f52271469682d50b4a138ca10816502d2024c0d7823f26c617fc32184fd0c322e1c383d41118e2358c85f8d3485ab271436186b903433624a19418f9a9602542b992d9031e06847e5800d004200e401d91dd207e04ac0968139259e048c66941a1831e15cc1f58d4b0bae4b6404a825704aa022c1a881a104920b5426b84fd0c0a190c1698bc885ab095c12a85a505aa338a0d0c7a90342075c15787070b4a4b8427183cb280e487a383c35104ae095440f8707178d063e2b992d91a9602549e6818f1f96008401c803b23ba40fc967910c831f15cc9e683eb1a96175c61492d9012a0d440c7824906da0dbc3ff84250dde16944fec6050c26)) (q (ReplayFast.packedGroup 6 0x43c4025840d09c63c6c78681af0a260f3400f8151073a10748109429094e10fc96d88670cb216fc99b54378a360e72a1ac12f28670b1413b542f882635daa14c3cd02a212242299020a84b1fcc3e983870fea41d43f887dd07aa4bf697e9421886e4d32a0fc0b302dd50763e990f099033204999d33307ed408607780d901a60ac481053338fea41d40db9130a3bb08048ee49f981fe27e2985c2c5025e2a6a882c41d1001397609781829a0f00849994c819a0e45fc6404de788a6379a683d17f1a0e388c96b87f323ce388a683c3f70fe61f4c1c391050fe61f4c1c3840d237a387c3fd877b0fe21fa41f58c7f079a4b240a88d0707aa0f5c6fe8e1b06fe00ec289845325b60e74247842703e61b048804d07881a0d5c6e792c902a2007c1e683eb03e64c2c1d8856526c6386c0af84991cba10746838dfca80f144c1ce536388a64b6c247801506320362985c40d0f121ebc0f284410222043424786bb02fe0d8c71245818ace160293cc37f07ca288a937c4c7090d49ae1e68151091d44162098e129c9345fc72450e1894e133a86bc805104a20ea724c16b015636ec72481b7220a399c60d8d4983fa4e9a683c5131a0d05ae0b58d49230235ba6a4c16b21ae45fc68f8d4901460f54a038d87a5f6361a86bc16b1982347c9d68c9e984f107c2098c268d4b112c8ff849882d746040b58e731ad6028c00d86a510920e7c7c8837d09da435c81684c913f51a960518f610d4a3e5c1ee90d71f16107c8168f830826110c93e8387100205c493787d0a1af028c9358ec9205a4b647c146a58036028c6b5802f07d647a48b990d721c2501c03383a11f06073c352841322e23e2c764813124f9435e0518d6b07d647a48b9928301ce435a0b5d17f02d5466e21c8942a2b70a3493c4a1189de4a7a507c34306220dca504c41f13f3104c40049ef89de4c2a3b7c7f10fd21262352c0a307d24a046c0916c8aaf0f541eb8ef28a9f098412d80d6838f112c3d6416ba6c605ac05181c71dee0f5497d902d1e19071e9b1816b283e27bc3b781af014600bc1fb87f90ff61e7c3bd81c701f201948ad83b522fa04ac0bd919b043d071e0e381cf035e149c00d80a3005e01a49de89750a9e155c5048a0f0c4a0aac4fc83b522fa4dcc11183630cba27fc42784c908fe200c23386a5142127e6017801b0146222484a9283217a06844fc476fa6c605aca0f941d0fca028c00d89ef07ee1fec3bd876f076a021479f81f28edf00bc051801b00ce03e48849283217a0564073942502de13244ff810702f606044cf85470aa20d641b189fb14024fc4427876f25f60502a0ec3eb250647a401780a30036019c07391732839507e4f7941f01460fa488781fd2841509e1ec83d51ef150961e6917d284704ac0bd5421a80e50847bc93051ed550861ea83f10fe61e2497d92411f51507e1f4915b01463604940801b005e507c8b68065280e187430590952192106c441886f086e2202a0fc3e9014645cc6c09281003600bc033941da80e50741ea8d4721ad5076081829725f63612a03c01b079a45f4042815503e527bea0385f301460e844f7540d829e0202a03c3eb0742456e00d80a3005e438443f909482d74d8c8bf8e6707aa4c6c8bf93631cce39240b5940722b5040600e81010162034aa03c3d5005e3f2c0fe94071d0a50341fa54079c924bec1f78e7d0ff21f3c3cf94151d2505ae8bf816b1c92456e748886ba5ae1f168f387f282d705648bf838909e2139c1c393631cce41fc1ea8cbb197e16bc0b581fd012207d443b92fb081e0fbc4d98e7d0fe61fc43fd87890fba1fa43bd81e116c215942b88e8525b6456c3e284ad08fa10dc43589bd13764f740c0416b8b5e05648bf838909ce4d8c733907f07aa32ec65f816b1d0a0fd43f887dd0fd22d8672e841f0892456a0b5c3eb005e02740ac8e671c9241fc7458cbd02d605b40b4916d1c6e507442f8013001207d41c3840d07aa0fc43fd94070ef6396497d8e7d02a6034c07c806103022d8410c8b04a83b399c65e829707aa0fc47248387081a501c72c92fb1cfa506e0818269265d41fe423907f237950363f887e907aa50322dac5030b695066145816ea81b107c24c8e3725f642e473e515b871e0e440158389070e1424318840f22b5501e3fd877b25294f661fa8e44a79f051409353c7883e12629d9c0e7052d1e5e3cb87f0a75b400c1ea931a81ef040405880f6a747057c94a5363a6c60f94887802f06fe006c84a80a310920e7c9b580a325c607f49d183870fb21f547fe87f527494e8e209902d1f454dae0fe90f4a6c70f94017917f1c924b8c7458859073e3a441cd83d925ae140c3fc883d0b694d5e8b890b8a5c713b46a5cd4b071145fe80184ef0faa4b8c8bf530b8ace45fa96cc413088e04c494452c5888e1eb295bc0f302dd4a9e20683849dc70e7c4218ee307354a5e1a382148b6b15b42da515382b2454a94ac12f21f9498e0b6821310cd347e1f28d1ea2b30fa40b491590251494e07780188f0b15a40c687850b05493e10085b686af45040a183cd08b24b249e78356a46f00341e6814b0d9e022c0414c5598aa4dc2908c21302da3f2a87ac56921e9447e1f790e3a1c61fc205bc0b7025143d688f90f4a407052c8f8c459091d436610090d883c704bc16281e30ed609da24cc15f089612628eec359058a) (ReplayFast.packedGroup 6 0x1ac49db54298ca21954301860f285140ee306903a98473ecc7d685fb1f45307e09d812d1b912d1e6118c1f0a5a2d1aa35c15328d5046608c83b103c9523609681391d61522e1ae82f2862f0c5c06b54898272212aa43c2fd025152161c483871a07138c2068d02a40f00049035483a5d6069c14b54818b4a35549ead3d509192786a40823d04762782a40c9b1048a2e02a3fc2c518b5468606c91a101a551f60f59462a8f74f4406b51cb8bd616942d391cb04a2092c2ba8719189e156a8c4c01d0696169435f93e70e320c542ad81a928f2106c30e9188a8f3007408080d904c20a5aa3bc3cb1d5a42e41a48cd705a6207c2bb85a2a8eb07f49ac529b83d64a6aa39c5a328e30f1c24753d582564f52a37c6c319ae31c46aa8575245e13f2a36c12d1da551ae82e921f081a138ca31546989c61ea2a33c81f0b490e661cf8398a8cb1b0c1e585aa89f717ac27d54638d86340aa30c30720f1517e20690c582a64312818c145206151761b78250999f029c02e8ccea8b70fa40b4809aa8b304e409d8de8a8af3f041255455a8a6156c627838309b60f22a29cfeb0cce18dc247545186da093a1b5c36b049d513e09590b4a89b05a49fd514984b64522a25c69b04e51e663cc8dc6a87f17bca1f5449825a511e0bd9445a09201c2a21c36f23ed1c5e38b91f6a87f0dbc124543b88ca0f22676c4ef1e4133ae6758ced052d50a627f855e98fb18543624c7b98fa31ec14b51afa35e1e2aa10c6530ba511ae221846aa83f004c00480d8a0e342e476545818fe641c42c0541b89c6402a9d7c2c521dd4e8e1ea92faa743138c1c55363873e4e82371d1f51c05083610686e30ba54d661628133266a45529a5c03b07314ce6096815f219d4c1e243848d081a04ac82e523d88b2053424651f1828e116491e4d69828e47c269ecd1f1a79056e0ad8d69260e3c0a874c47906452d8600690e882d71f7483a8b6082b74c1c0b5815b1ad23824958c0ff0e9306dc3a480729ad343dc0b54b61a8422a9a0adc16b201600bc983816b00de13bc6b48d6d1ad635bc276807309e2139c7c887590ea21d543ab879f0f861f743f487d50ef24ac42d783eb10b23d8482f90f1081a103c7c1801d02b6212c0a9941b0202496c7e5809d02b22d847c5816902da3b2414b916d025a217c00981f501a6018453e52b182d64c1c27780730eb23ff47f68f96a18b0ed41df83e9231a4ac4247415b9ada35a4037813906b243f40ac90b91d92057c0ad815d1f160fa486281fd043606d40c481b126721ecc17886730c012d861ed8b60a68b0b1499a4d6388be358a99bc14709154c1e890816aa5631aec26740b18162507a17fc33f05fe207a922c3db0f2948168b888668ad704b49ac9204889315ac2248760a40b04b492251fd8c7613fa8a4c2ad052d43b61eb8fb0a1b31dbc1fa4fbb983606a48914ef784d20352685c7d121e133ee3e89002906b47f43f947a78ada497234cc40d09151a467418579a882400a21fc34106e90b1e1a0821482d705ac21f8d0b1dee15e4781900309de1f6441a82c71dfa1a4434d85690b051a4680187d91ffa1e0c27792d90ad206344368f2103ca3fe40dd83350d221a6483487a58f4a1ee2163cf0319f63bfc1638e9b20061f647fe856903ca1e661618eac858f400c3ed874f0fa23f5c163812f25610b1e80187d91ffa1e0c3e884ef0ad2063443687951e4207947fc81b303760f7c31782c704ce081c3cc87a699f73c0c80187d91ffa0fa467d8e9b02d2052c367800d1f76028267dcf0319f633fe16d914899f7400c3ed874f0fb23ff42778cfb19fe03fc8a7804b0ad206ec7fc92ff1e420b1c317934b26893c861c488319062160a72ec0b1003115e62bc8ef71cba3c820bcc15f02f13c867c5919f01fe3d8401d83e5036e012c3a3877f0f121f4c8788f211f0542860ac90b89e43054400f8fed03163e5c13185bf01de209478dc4011f8603423b1c12f28661d8c9d14f159fda433487645798af2397477b4179825e05e2786c5350739397627781b7253d15e677b80ff036e012c3a387d321e23e0c78680ff036e012c3a3874b0ef215e442586c186b239722bcc7d30f121dfc0db8d6f1ad63fb40c58f9704c646a40a892c908a60f3400f926b26c6036435886c10af24812786d40b1d913bde8c08e089d4717ec3e84e498e4e0de26efc7890ee9346e20f89269a1710fc7398e411a16436473a4d0f868a1bc2685c16b015610fc6d98e731a161f643ed8ffd0e9e453c1f580211f760272685c43f200639ca21fc16b087e392267ac5690f29114622887e699030b0ca1c482582a2408221fd17f087d201628190a08ebb03fc40046d5826e4eba2d9c13d1555142e98387d6889f1a2416b443f9902377c21f8f2107b203fc95f92fb07de3bdc78687f30ff21fd41f283cd0eca1f4c41e9075070e0e248a7804b081a103c20a8001004600941ab81511d4646f427381bb089e3c5467a9244889f3bdc1bf83d91a1e342c22983c90912159426387af1e46113c40288250eba142c36a85b29a230b14a1c47eb82be112c24d443f9902377c6868d1107d603fc95f8ef7007610fc1fa8f150b7e10742138801081a1fac2098f0c8fd70f342298d1b24d64b2436081f28b7f0e641ce8513075510fe6ef92bf1dee00ec1bf80ff07d61fcc3fa87d320ea1fac1c38389237a)))) (q (q (q (ReplayFast.packedGroup 6 0x25c1be822d014e40b400e802f0496091c6b78f831f220b548de8ea31f15091e017809700ba007405d837d0bb2333c0ed824b045a091c7ab8d9a849736646a3909509da14144aa424783920b5404b843d0ada072416a83d9035e029c8168097005e17647ab8fa31846110c3be87d10fde0e1c3b6840d048e215c8c5820b076a467479f812b02863d4ca198edc848f485c9c140bb814e07348ab810301f208b4816805d012e02ec7b08d6b1ade3e0c16a841324ce3e2a05dc0a7045a40b404b83d9048e361c05d424787b240b412d861d0c16361420d841322820e1c673939b0fa102ee05381cd22ae040c509902d003a017404b802f05aa462c26483b5077a020c4158f3f025602ec0628143049602641238f73254a3daa125c20b25d5091e05381cd142601742188275205a025c0b79189069215441238f9f1e9a3b6420982c517bd091e1fa87f30fa60e2420f8a4d03122f4a116c5d9048e08b4053802f012e3a449b5809d07d23a1c2bc8e74845b025c02e8247045a333c0d7824b1ce639c427785311cbd092e1c2822d199e072404b8247197a330416a824a845b025c02e8247014e07348ab8a1301f2040c3c78ca7194639cc72f822d05aa159c80183b5077e39bc3e8841f248a2004717840d082639b40a38d69218a2a623c7c3d9070a029c0e69157020603e4509809700ba091c0178cbd1982399c16a918b1d0a0ed420f8801081a104c73e90c51cb21e1c8f88e368f0f107c0af8499089604bc40b88190eca1f8490381168d4b0fa46c0443d9eae3eb21c2d3ff2005092e74292b31d1502c66488c8d052d025e04b8d93014e01740588ccf07424982058cd93041607f49258247014e07342f58a1304964904112878b09c61f541a580b1070e3cdc2098ca88497364c10585d91992331479b422d9b26082c6538ca31e6d08963c3924081630f2c05381cd22ae040c50985eb1b26082c00e805d005e17641a58f370c36425462783c50ab648542d14097816200bc00e83bd212a0fa41df83d300ba492c12380a70bb208241058097044a455c2ff860f0496061c05980c30245089600e83bd212a07240e68225045a3972125cc9f199232c421e8c90816300bc00e83bd212a0fa41e083bf076a01749258247014e176404c86a5039a17ac1c2915714264624125824f01f2040c21880b102de07ac1a9943d00321e3c73f8e87141239a23c7c15929321f5c3bc87d91ffa50e41618127025605f2352c02f014e026400e805d2496091c2ec8ccf074206bc98486a501da3a32352c1af07d20f4c123926d01da059c7418e651c6a10f62b6841f0d490e1601780a701320fa41e083b500ba492c12385d9039a17ac8ab8a13231231c407c816f23e23ab4a3b840d0586138c1c287d70f1e1fb4743843d1cd11e3e3c787d887171f541c552b3a88246f2936c1af01da32d465c8856a3970f641eb8e86a31300bc053820b01320d0c127514d8b5216942ba84fca12f04eca36503b825a3b526c6c47b01ad35f635686bd0b1a34c25c3c61d214a2e1a2ffca1324d9091e02e85ff048e082c1048d7d21ee029c1d081cd1426455c0818d8d1ad635bc14b4d8d8bfe43dc2ec942720f9340e8b087d300e20e241c3812b1a052f262098bc8915707841d7907c8eb707ac8e545ff8bfe35f402e83a08bff091c10580a7039a17ac3ad88ab03d617fc128836d28364622455c75b005e029c1f4809b02d236042f581cd048e082c104806f003a455c081903b04a24cf4a2f81571b1a22ac03b90950eaa0a5c3ea9201069540ee00e802f014e0fa404d81690bd635f41cf81cd048e082c037905f00e610343aa87d50712138c1a592b304c2096c84b80d902ae517c2ec83e9014e07348ab810308a603e4017809b02b201cc3aa87570faa1de41c484e3284651523adc5eb1afa0e7c0e68247041607f405385d9102a40ec0f5945d04a241f4267836d229a462427183890fb21f6c7fe875b258235c281dc5eb1afa0e7c0e68247041608240fe802f014e1764a37801d1426455c081903b05a64c1c756825102de4cf404d86b7176d51be40a907d109604e403b87590eaa3ff43ea90f11ae14c1e1e58ead02de026c1de83bf212a0a5c307834b030e167406180bf091d47462bb86eca397054ca374e5d877a47445db863b09fa183c26c8e5d052d17fe01780a707d2026c0b48247041608246be85d90796114c3619307094e472c1d0837f073a17fc1e451cb8d860f2c0f580a7073e17ac8e58c7109c615dc1c482d90fb61d6c03b812b064e123c0669156a8bf114c1e584c7292151760f5945ca29b0f2c3619480848f029c60d8d7d292e00bc053809902b202741f483d3183643dc03785d9199e455c07c81032936091c83e8f971ec23e2c2b6841f229a2004a2f8f82848f07e412582470bde4f4aa4dc0a722ae040c017809d07d2306c6678a1308620ef400e909507820efc1da80990bd6092c12781eb06860ddc0b780b30032416ca4cc389070e138c20685a30696102c35986a722e2061430f5497839a0e82a4ac0e702dd35f60538d7d24c25252a2ec5ed28b9498611289b09afb029c017809d07a641f4053802f013a0fa41de8099183609d4a4a81af0392070c00e909501da359c7af8f89083e45c49308d7d253d525613a8ccea9271b0c91e54918d6e4c1a4c1c9832871523e253842ca76f) (ReplayFast.packedGroup 6 0x104c5e888fd009e319c08280ff1455013e027805921290ba614d860b0c3a096c1748d050836104c4e448c584f60a2412d8c67020a03fc4b742e984ba131c7568d09050a0a2412d8cd102de057c4c7429b85d2231414d828504f60dcc64989fb062226ca4fdc985027604b46828bab19a1208629385f28537231464982e913f633c44f18a971a0a04ec4c2829b14060c744d9429b84b6272c14d825d13b6341430b860b050a09ec5e688210dea1a4c37e86f91a1a27fc5008a050cca17743764bcd8c5e40f254bc2e913f633c412e825b152e1a3c5c8c15306452a5e50186c3179a34324fdc2e913c60ba412e825b13b60b744e548c585d2185c305828504f60974462837319e240b454b86cd2606050c8b58cd0918b0ba430d860b029e4c0c68684ff09de27ea174c2e9118a2f4c5c84bdf84f60a2412d8261029e2f6e00f8bd7820a03425e9c60b0c3a053c20d91b097232314682825f04c202ac01793a319ee0dfc00e8018918b0ba4143828504f6184412d88c5192602ac0ad83cb29263344096905d081a054ca3c48c585d205541e68b91175634344628453091a1a3c5e6c569216d2316668828504f6097c144825b04c234240b7815f118a007c0688019009a04125d5c45902352e460aa86c303de064254bc25d04b62a5c5c88beb05ba2f5a5c8c25d04b60b841758bc6952f097412d8bcd17b60b945ff42e999e20a1413d837304ba096c1748bcd17b6245c1718aa517222e12174c25f04ba096c1308a97178e24341748a9f16ee01ec055801d005e006254bc25b05ba0b7c5b48a9711fe2e4603d8b0981562a9e0178a99803a4252526c0d305620362509c3cb24161af42d24a0989ea318a2c0c3d90b01271601d83e506fe27124f0c03b07ca0dfc1d589c5a6964e3492949839f860e724aac7792259236e3a892c0859f02cc16793ce8fc308a4433447190a608cc43343ed89b6147a102c159225900b61f6802d08e20f744f7801f014a089402e856d205a384c04b8def0fc208146e747e1803e0294112805d0ada40b4709940b0166050c70d873d25ca0ee47fe89828f33054c24743ed805a1e641ee907d005a0fb43cc805d1b6a0f7497d450789c64a9a1f6c02d00ba11c41f685071eae36e21f6c47107ba41f402e802d08e21f842f583dd18c2317c46d8daf07da1fcc3c487d30712138ca3b8d111b552396271932a90af13d499247e193de01746dd850787ba41f2238c02d0f31080e1df848e80932024238402d80924e54016416b803e025a016d2bf0059044e0a986c326365212016c02d022647d41014113809200b40a9811303d61b0c82d9484805b329c0164113804e05ac87b811282d727bc7394049a57e0124052801f044a0294816884b13de05aa101cd5b0a0d012602492bf004e212c101915126dd012695f89ef0091160634d858107d91e6602e8c750a0d1db60b480a087170e2c3aa44bd88be05a425e47618bda1cda3adc3cb29251cde35b85a48bfb114c93745d98da62a32283c9ef005a029495c801f012e212c0b58225879e41ba0b5c3dd1f0615b40b582051d9105ae2b683dd281602cc0a18f8b0e7a110c1dc87ef024e1e44640402d93de05ac112802d1ce6080c0f58027237639c42f58e6d07ba15b4283844702621d843e888090712138c42b85a48a0f15b473683dd1c5e051485a85d91cdd080e73682031a15081622382c50fde1e44a1c42038ada39b41ee90130bf61d849cd94391cde110471782c302d2038e6c490b4805b17f48fa802d1ab2009c1ee85af0ada417c03987590ea21d547fe87dd0ec21cd483a87d51ae250e49b48aa707f6038c0228389040a080c33c850701fa13c47ef45fda3ea3e0a1fec15f0935089602e8db31c0604ec11283dd0ada01dc3ac87511ffa1d84a1c8441088e0b0c3be8dc6844b01746d98e030276212c03a87590ea23ff41ee85af0bfa15b467794390ec2371c1618441289905ae4f7838d00ba1e64024815302d607ac361819111b60e943ad876d1ce21b0c0f5802728d6340c3a3804502ee27820b5c0271ce6044e1ee80730ada1d643a88ffd0e6a1d84a1c811305863ab4764404982d6212c47280490eda39c2024c84b11ca3294650802707ba01742b680490712089494f87d90fa2081410181bb1ffa1f7439a876128722a9c08983fd01c61cda024c5eb11ca009c1ee838d09c651dc71782c528721e2c83a87e126d2140c07f83a3009206bc2ae48e58272460a0b5ce73291201d43a8875502d641723ccc9ef071a16bc02e8c731c1236cc3cc884b03d6236c1d28e0709da14145c793891721236e361815303d60f2c2f584fb18e235545db84f309ea0f14247841718c51e6602e813900ea1d647fe8cef0f3250e242bc68f08dd20ae22f81690245206605287ed879e07b400f80848f1f05a489d477d81664f3a3b6c1bd217d1766221928f280110861e6927f08b2052c21045318bf6202496e443d888646e21a4d19122e90b561ce86091f8509d635d9078849715a4275936c848f4b5c9cd87f0845b04b4547807083b7236c0c488e483932da45848189175502ee4e283ec814f03ac218409783d2503202ec05d0176025c2ec8ccf035e28440768fb280bb460405381cd22ae040c07c822d017640b402e80970bb236946d48fa91ef20b5420992671f6102ee4f780bb00ba176466781db0392)) (q (ReplayFast.packedGroup 6 0x266c07683631a4e06fc2f489a48ea70164023811b04f60a1c10b81d104ba096c3a981b7132e0b744cc475380b2011c08d8217050a09ec1b9828703a206dc4cd411b842e0a1413d8373050e074430d860b04b631ac1ac89af0ea625bc4f2859d09fd011e023807b00f2023e13d828904b609845eb408d84ba0984090811b01160f0c84a404784be098400f898f00320234047808b00b225ec1e7825f04c2263c00c802100761f1413d8287042e07440db80470e8e1d143bf8aff15a2097c130897b2112263c00c803b04f60a1c02c821703a22c141d2825d160200841e7828505120634100873509c6043c8e4814319d51f1613d8287042e0744142828918da486c63d87c5253e2bfc2718201239232123e2c27b05120a14143921b18f60f544c885dd07e21f14461499187aa096c4c8838903122daa4c8c7d90fa23ff43ee8fed072632142818eb4931f09ec1438059042e0744142828904b6263c90d88cb11c231ec0ed854711cd263e0db88ca864f0d6446f431f850a09ec12e825b063e0c9c35c837a92f701644bcc21702b525b607f896c92ef28fc0b88aa492df097412d89c713ae0b944f448c3836e321244bc25d04b62c0c7ec807b13351d4e4cd8189138d09de00d827688db07a4964429b853602a4816429b84f60a2412d826102a22f6a04bc153012d094e3a987de84530fbc79d9400812f1b0c0c84059812e08a402c825d05363ab402e8253112e11b462f4897912e4afc3798cd8912f01747558c6c84a7448412947ad87964862129c25d05363ab4143828504f60a2465780b104a645fc65e425388a6017462f8c5906fe0f9413d82530512097412d83cb24320f24662856507b2041407f83ef0fe61fd43e987af20ea0e1c1c4844d229e012c20a84e70312009401181bb0592289a14dc287050a09ec144825d0f5a32a4657878f05351eb68fa825d1afe1e3c67086f3825a4d1a14dd2d90161025e114805900ba0974052829b041e39449798c1b02b2001404b889718f24afc69f4097844a40b404b87ad0de6335468c8d291a420f542b490e3108d1bce3798ce71b0a351c09782c5108e4ca487746f38de60b1495f8cd88de7186c305825d09fe1bca3d6cc6518da31fc6358c7707aa4b12379c4ef13b90a6e052825f04ba098414d88971b2a00b43798d3e8537097c130829b0de70dfc01d801f00310a6e052829b005a33642b683d9205a447c69d429b9a9a0f5400f80a5044a0a1413d8287051233ac81680971b16111c3d6422980b20a141448493053605bc6968229014a3944429902d1b1600b469d42299a5a0a14144849302de0f5c02e896f1186112c0af8975195208a48dc8c9a8453124c30b82850c3a0a241f2803b10a611c4433820f045208bc3798cc513de32f44bb8ccb0d6e10b45c385a50e56152c99f49778da62bf24bac56b025a00048ae496fa0fa3232461c22d18bd1eb6143828504f60a240168da51a5e1eb467542e9841e0fac2b985e10ba90a6e1748d2d053511b695f8c9a85d30974756429b80b22ed465480a502861cf41dc811a84ef097c130837f234d01661748d0907ae01641bf8277212a007c83e8c9284ef00ec02cccf705d20a6c02c8c6709921874144843319ee3424142825d1d5a33440b7815f083e2bbc4c888c3009d01661748d0904ba01646828ead19a2057c22591b880b301041748d0907ae016412d83f525861fcc64990cb0eca2f7c678813d25ba470c172840d04ee450466842e980b20ba4682896f12ea33dc1ea92c307de324c3f987fb21961dec5ef940b19e2334409e844708da11bc20682eb273228aa4bac03b06fe42541748d05003e47d4649496f92de33dc4b8c37f006a2a624b7c2e927463412462c3cf117b028c39e489788be4562308c60b0c3a106a174c29b050a09ec12d8261098e0dec68a82e90c2203e400e8d8d01a1184602c829b04ba3ab4668861119e20d740978897117a054464981830eea458486948bd95520b9454d4611850e0a1413d861104ba096c0a990e928f1225e143828504f6184412d847f08f251e2174c27b0536131c30586671a2a0a141bd845300b2185c1448c67020a03fc45e8cf1112e21bc4b889770dfa1bec4bc897b05d225d245ec25d04b60d7488a8a3714820b8c23f8a14912f2f7c05540598536185c305828504f60a2412d805906f6345445e8c670cce133c462810509a203fc51980ab08a60f3444b8a290df60fa41e48a35146216f437648fd829a2eaa45ec9c9050a09ec02c837b04b622f4027806106fe23e444b8cf702ee0f541f787f322c201c40518c92917b016468a828504f60dec14d825b138e096c43c86170c160a1413d8667099e13444e884530dfa1bec4e989d5139e0ba623e8b4480b30a6c47e805905d2319c68482850512096c4b784c901fe263c668816f02be2862174c05918ce0ba405588fd117a25bc4fd4a2b803e153a4fdcd090c1609ec30e828904b610b407f8a2d1456107c21a8cf7146600ec1f286690a7e0e724b7c27b0512041245ec25b228225ba02cc2e9117a01644e4caa704b623ea02cc06100b2153a45ec8fd1a120ba414d82850512096c20689c91a0a263c668816f02be22f40278ae29393342422180a3200e324a4c7c47b175525be68482850512096c668816f02be2b8a47ec2e90536131c682860b04f61874144825b0836) (ReplayFast.packedGroup 6 0xf2257ec44725112be6425879d1bde2bf43ce8def02b62be472c8b451eaa083c433815916120eb41eb8a9902d23ac4a4680710ea21d547eb8b6ba0ea4abc08b4b4587b22c2657c907d1cb12bf695f8f2e95f32be47588ae1205a4b647a24af98286056c0528af907ea201c54c4af98f3a37bc0ad8d2b1a521fcc3fa87d320ea0e1c206801f016645049d88b6101a60ed4158805695df00d47714ae787ce427a2a6c78f02d20b0c2a6804e95332a649fe8e5495c70fdc4254a99953201747738ae3040215b40f08ffd0ff2505a0dfc1b9037d2b8e7a78ae30f3a2a62571c84b1532492c77380a324363d2c42c8f2b07aa4bec8168f40941313cc5044ae1814a056a54cd3fd1caa2a646f5884b014a4ccc7734aa9a5e600dc10785e5049a515a54dd2f300763cd254cca9915363954773884b00e645843f98aa925ae3d3a554c84b25e600ec7558f2a95372a6477387ed15352a9e979917325952a6e7a68a991dce212c1c290031e9e1f543fa884727223caa54ccdeb036e212c99d8dea952f1744829911294830d8c2484a37894e473251acb89172a10d45c54a33a3ee0342518c5c7069e1bb2007c00f001201aa515cc03145628a637d8a2894571bdc6024a298dfa315a50cc6f717fd1876144861d08592856276931e87170e2c03b4a0f8eaa1f5487849fb88b2051c24445cb8b9606a41f642cf88c60b3a4f4c44325e1279e6aa848c93cb07bc5b349dd881a35da4eac1ef2439274e1bf83a110fd27461028866939f1de486f49cb87963f520c7c02f031d0bc616293350f7a0bc24e4c1a509ba14824e3c7230a8a199229cc2b90c6a1c94333451f8a72198c839860704fe147a269c64d09a6435a4e1cbb70bad03a607380e9013526ae4fb8a01086a27d24cdc57509c1265e04e834d013512a625484a1079126461e586b7264d263e31b86668f231e440f2497b8f12316c3d7496f905a404c97f48fd80760f941cd48f3a32a0792461c3eb22563f2a44bc3e721cd097e12f826106fe4ed23e7c57307964b6a3e2c1d300cd1e7602e815a843f276c4e582e5140506fe7f6820100b3433410f404780b2085c0ad90b1008d02c602d80510031013e1f587cf1f95011e039804700b21e74665804f198a0f6410093c0809f011c02c804f050a09ec10b879d06f6332c1b181bf01621f14055802f12e23f2c64d815907aa0fc4883817e8f8b0fac2b9861b050e306c4f389e3013e177426684ad0a42176a0dfc059042e0a1413d879d06f606fc12e825b0d862e423cec0b1037e013c3ce87c5112e054c54a4897808e06fc3e288fd191a1e7405882850512013c02c8201198a15cc1f585d70dc232bc0b7815f02a629823e2c79d008e013c02c821719521f141008cc50ae60fac2eb86d10dc232bc1eb844307ea1fc43f4913309351f3e860809e8f8b23cc58489c28f3b011c02c85df10d6331239fc20107de0c7e3f98789248102c6142827b051206fc023804f0afa016410b825d04b604ac058846707961b0c5d58323191a0dec6f38caf02de057c18f85df0e4e33141008ae0863f1bd45738af715f61cfc39282a115f102c6142827b051206fc023828700b204ac027825d04c232a409880b1279e04841df83c70882117c0ac8caf07ae0c7c66583f50fe61fc43c487e91fda126c66286d10bbe175a18fc059042e06fc18f828504f6097412d86f506c60dec26683230b2e2fea027c05903fa230c0df804f0d861ae434780471996363c09d92c10eae458480287f304e5013e1438059042e0a1410a81fd008e013c2ee85df0f3a332c84d8d9e8f3b01640fe88c2809f013c3e28059008e32d40fe81b9043e1e743bf8fe88f8b01cc0fe875922c23ff43f993a4809f0a1c02c8217050a08542b983eb009e225c4b787c50f9d25be14381bf00b2085c14282150ae6013c44b83cb0b46138c0fe827b04ba096c1bd8323025625bc03a87590f3e505410f81b718ba322442c8d5092df01640fe80471996230ea0a8885a1560fda027c059042e0a14023827b110a1bd41b1837b123a279c055804f17ed221602388852242332a442c287037e016410b8285042a15cc1f580470c3a0a243e28c831936211c3f990cb1109225e1438059042e0a1410a857307d607f40238ca900e61d643cf94151b1e1f147558d3a8f9f06fc35c8573008e016410b827b07964f342d184e3112e0f5483e87a9195e1b843e784c71bce283c3974897808e402c64d4885910a10cc65784670c16187420d84c9184d22169c2924319191f1630e828911091d4e07f8972837f011c02c821703e2011c3a98c9700b2011c3a98217050a09ec1b982870f8a02ac63589af00e60d8c8b081bf0fe6211c68c91230bbe26da442c513250a4c3a3e2c9711d5634623a9c059008e085c142827b06e60d644d788df0156013c5c042dd8796054c3618453091d011e02382770036016410b828504f61874144825d04b625ec01780a3212a3d2443d887906e621f416e8d1906c60f5424890c925f6220c4428d21083e131c692411b86b221f2023c059042e046c02381ef02b5011e08d804704f60a1c02c821703a2186c305825b132a26ac0c489b509fe007c7a4411b80b2011c08d8217050a09ec1b9828703a21d4c3e281b704ba096c4cb899905ba225a3e2d17f1a511d4e02c80470236085c142827b06e60a1c0e88753036e))) (q (q (ReplayFast.packedGroup 6 0x158c988812f1db92b1e1e785a293ef0ac40668cf3196a342c29183790e4e1c7c1da857d13ee04ac0648ae1010127de67992a8876b04ac8b18cd90406175c4fb8d1d23c9080e1da82028a4704ac30183431a1632d46798b5b019a0de49fb852322c6122c62c918d0d6e1c742eb89f783ee27dc0978ac716c604e47144ac7827238e24fbc5bf16c63acc0968e5a93e32b1c57c45238a460dfc91080351a11178e2f1813d15f1276660484691825178e57c812f1da5148e5ad86030686339c67983791a1632d429182b1020a0ac468e812b27ee033424589d900c2013402f89f10bc634624f8c2b3199e2d0c4e485210706324a4ecc12b0e7a0ed41dd8d0d0bae029c2f189f707422a644f882e713b1148e0958ce716b6180c1a193f719e60de465a82b10a463474690812b019a122c1589303206a4f44030805f0c0e1ca429285e91686333a690c2b11a3a0334158903527a218243038729204614942f98d2100c2017c2af4d21897e04ac24589f51a41148e09580cd19ce2d6c301834327ee32d467982b10a4534864fb8f7f22fe3e7a291c12b09160de468e815b106e148c68cd3d10e51148e39185e9199e0e942918b429a2f4c442b18cce93eb27d45014d159da2196c76b4d0d876a0ee426046038562180c8a44d0b99e60ac41a083729a130ac481a8c930c0e061a682c34302dd069e1a081a7229133de37b8abe99e70ac46544cf1807e0f8ca1b4ceb992e32d2301c60320692b1ea468ac699cf0ac49f24ce18e46410266cc3bb28e1335689a884a93ef28144fb84951325334626284ce8e33199c38c87250915333e6678eaf02623d0a667c13d025e3b42664c5a91aaa4b4a557ca690a5a2aba662c053020933061da83bf197b123c268440b88161a3430f4cb58ca60d148a44cb1868219540d49148995f01847e44c4d989a2582563c12f1c6d29ce534852f156114ae563852b14e532a602e8104992f06946544c4d8a5e23525adc2b1067e325c81a4397872e2d6c6264ca98356324a4fac46913e9327e21a8882916322cc45884351169326e19f82d2956b297455a8495157d325e30282d2992703247ac419b833e066a646c67710ca080419e4c85a1ee2be2571c0ff289116fe5718ee50b7e212c649902d20fa38f2571cae3109532062e3821498ff15ec1e44ae382b616fc5718dd3190238f43ae930295c72b8c6418e3c95c7056c2df801b079e020c3aec12b211516fe2df80a31c7a32147728df315c516fe63f8ee11ba616fc6428c8d1dc916fe6e98c851dca43c420987d50fea212c1d183ef07a60f64775803b0b7e10743ae4c85990a38f40518c7f1dc2374c4258c93190a38f46798ae101fe4af41f78023004a1fcc3fa87890fa641d41c383890096103420a840f06ae3a5c0de84e703760b24774943903be47e47754c85990a212a649c3d907aa0f5c7758ee115320dfc3e7815a990b3aac6428ee099231adc2674c8d81fe104c400841d267d32066408ee123ea3b94642c84b06fe056c1f283cb190a04b45118e96990b01c48b087f325ae0fd454c87cf1dd532060208c7f9096211c6e99425109531e682992de98ef198c80e86330b4531b600d80a3010901a61f5802f22e601a4035899701d24f120cdc19b003131ae34186ea98cf054ca314c6587d63fea62fc0a523021fb457c4c5987764b32462c8c502b5312e15c9452984f18a493d925f109d308e6118f0b036e3842611c1b9037a3762601c2c5286a1dac97f4bffa37e400a3c3c3db0f0d2fde26c818697bf18643098464902715a4409858296c3181430984fe89bf005c0c386190c26137ca1d4b598c32181c20d4b5781ce10c6256816e872f0e5c5ab852916b10e5e297852d189503d60778019072e03d421849d5829e27524aacb4d05a602cc231924c906f0a2c13e81d090271e4441b411382263c1a114c7911025044e11481131e32502c753895525b23c42076c1bd01d92556114815b079e044c78c83e91a2a345c81692c902a2114c6be80a3245e49ac6f18417257e4834a168efa845308a44aa8f1084532d841e5822896c32f7c5b08efa845308a47264bdf9e0e39340898f190f823a9c9a9934096c33c1c72681131e32114c3e0815b1d4e48649a093b91e49283e35685850d7a34c24aaca0f25823932089cf07022634b4788483592aa1d5a114d0f71e45044e78383d7106a3a9c1fa87f10fd2126420e87f520ea1fcc3e9916104523bec0898f2507c64d04726801f02a24acc78f88590a26378c5b0839c906b08a477d81131e4a11643d6815a822720d475383df04523bec7568f0706fe0fbc3f9815b07ca1f4c1e5838714461034a30811297b73ef4a4a483588963c1c1ef883507e908a611487f307ea3c1a114cbdb1c9a0f6c5ef80a31e0e08a46f14bdf97b639343b28bdf029e050c24894351d4d2f7e981815a97b73c1c1ed907c97af084c7e549d5879e27525e9d0ef0ed6077a56dc6730d3e30dc83442af855e4f923d1c6290f4649ea515cba515b612545d84a299456300c5148c0697a309fc1488104979b06dc0dc8dec94571b445154a198df6286227dc1eb09f5212612f8848938f0ae44e34bab816649c25cac45b249103de2f6929a806300c407b4b91800a48da51bc0f3146d2e260238d6a970f0f8c9874b81879648ca164c257059116e61ef85b8968b0f1c93a4b098d06) (ReplayFast.packedGroup 6 0xc2c5c74a05852603240fd89a901e20154185830d0562280c0408a050209298614981fb06ce08fc1229149192e1572502c05f2211280e2778e7c93ef1c9c2fc49a9856232a402a871900de26163ce80aa915f0d0c1a080988ab322bc2ac4719852607ec18589b08a2319cc1658c3707691376a2181fa852707ec18582930cd632bc4db43978caa0d2c1cb8d8285270a4c65780f103f60c2c26889b289772a0c5d7846917390a4e65781fb0562041403280530526102e18589b2852707ec185830d0562032404080bd06d201543898727052609b41cb840b077e0f0c04e92eb1b3643dc65c440b83f60c2c149826d072e0c34064808101e20be43be898484db07ec13680bd01920be4187825b0caa45240d2810927261a3433a8c96852707ec13680bd01920be4187825b0ab60d2c8a48511034a04249c9840b2796325a084c3c3003103c60fd830d05f20c3c158825b01e2033466c9221052626a41e1845508ae114c7e1900d019202f4136871909761c9c1b4855900ca33142ad834b0032137408445598ac63f3c2ac44bb81e212ec4d4c1fb061e03c4066830d091e0edc9108203056227dc26380c9017a180c853802f1406028236dc9a9137626b44dc898d137a265431186f70db5280e1a092ea93ef07ec18780f1019a0c3414992210406336426787130e4e0da439289db0caa0d2c032855893b707ec13680bd01920be418782b104b6061457780a708150a4e05e82928c070d0c4fb4293856207ec187830d01e2033414986572796032417c8ead06164884101805519e6276c68280a7099e00d4393836925d6180a4edc4c7094e0dec2fc83410c0728044db4293a442180c02e82b103f603c4910830b13b61944149828f0caa0dec45784c703a60e5c6c88d67176a32e2301c0f10c060d1491082b10e2627de02e837a8c0707ec136860293b7006c5b3460383f60c3c18680f1019a48841018cd905f20ac412d8109019206141a1836919a212ee22984ce830b0e0c12d91490066061400c4109a2de102a078c1fb061a0c3c066848a80ab07ec185830d00aa0334a31405583f60c341859221021203c402a410980364222078c1fb061e0be41858ce30ef901560fd830d061604244bf810903f60c3c1858055196a298412d82b101e2338c18692210976180c2d2824500be01340308a01068232c48a4837b0736195c30786510bd22ad44fb8d909327298c789410984b60ac40fd830f061603c46718055196a0be49108a610976169416d8a0319c214ac084805f00c22d0c6588a00821307ec187830b00aa32d4530825b056203c4671810909770d0c0d084bb02dd04260fd830f05f20c2c02a8cb524420b6c5308a030b4a33842be810913260cdc4ed4a0381e216942be82b10bd617a41bd832b06860d0450091f70211280602680a08213264c5018a0113b6281408486230dee2b6a530c1fb061e0c2c2d2872709a126164bf852ba08e14ac09d8e348a5704c4823419f852634d202ac0cd03f60c2c1869463061e169402a824526ea17ac1b78ce305f2067c4bf877d09a22614823419f80aa07ec185830d019a518c17c830f0b4a09149ba85eb19c217841b7819f19c625f464b877d09a214ac4c28a611cda3d5c73f4a61825a34544dc4055819a298415881fb061e0c2c2d2828b06f629b402a830d28c642240cf80610526096c01985e90e46338c4be80f105f2325c3be8b43073629f482381311d8e4e8c75e4a6d93aa02aa530c1fb061e0c2c4be80f10562032405e88b1807222c24facdad037a391a4c2c9f5130922c614582931161262673c812d1d9d25f61db83c50b5522c6975809c8c0703c46868cdf0981067e0fd830f06161694078828b033a067c04e805f0c0522be393837a8c070904158837b0bd207520fdccf3056207ec145837285970cdc16543b585ce4fca0fdc1fb0a4e0acc0fd8cf3076a149c15881d28a4722bc00c43b583f622c406283b519e6468c291897d00c202aa295c6030a562b0a301c60314da14a453746038a5a14bc56041fb99e607ec30180c5076a262438e8ab8813300bc04c498999e60de2301c71f06f107ee9e88989018a0ed465a81fb157a33dc55d41fba7a22d6c65a8d0b0c060cac1a183b5116203141588a7913122a4c679903503f60de431087290bd2074c54f8abd14ba2aec53586db157d297e24980a71569262e39191f6931303141da86030686342c65a8cf316b639241bc86f50e4a2a5415880cd0656347456589891542297c5628ab31586262c36d8a6d106e0194556498986562b2c3158ac91546298456686db14e220dc02f89888db7095c324819505524fbc42688650e82058436d4a79876a03146798a831c922a1a53ac05f0209298e5458a7f151a29e453a8a8914c618b437b8c8d109a4fba539c54b0565262e313862d159d22c61da80c5244222c467980c923660ed40629221116233cc0268d0901920edc89b48b1819a4c0c9e8804d1a124f2c4584987955e2ac24bec987131614bc4be49f78a4e14845a1473d88b2121a291ca7315590ed6301834316b604ac9fb80cd0a4633cc1bc871f025627dc66c83bb078a0ac465a8d0b0e4e0ed43018d1d0e7a34241bc87250e4e331402688371a2d27de15880cd19e632d4685852306f21c9c38f83b50e4a04ac30189f71a3a2b1c2f18af9079a3ef48be8caf00be)) (q (ReplayFast.packedGroup 6 0x6dc143828504f60a240dc8c7a80b7186c30584fc80ab18741ce40538bba17940ad4051896e0d4407986ef0c2a10ca026c33b01be1d02007c00f1f9100ce2579112801f07ec00780b100aa190c185830f00a200cc02689b280a30e0c1e284fd09fe17a42654033806602c420581fa8067015415880bd0192006426c800f0c8629d403084fd006617a427f403381621c640fd830f0e5233ac2b0400f80aa190c00784fd03f60be418580550562016c0d3800f061a0cdc05e80c9019a01440588719061e096c30786190706184c26b84d908d2180c019834506ce00640298035204612fc078898714be264a019c25b229200cc0d6400f8562016c02a80510a8e0204007824506f60a2c5fb4081856207ec05e805b01921c640588051034e01741bd8343065641b404084bf279600640268527061e0c2c17c86da8103096c15881fb05f20c3402a80bd00b60324187830b0162033402e837b051e11a41a1906d0916190c54180cb009a00d404080a7097628ac4c440f1891612ec2b18988819704249c9801900bf1a3433a405b83f60be418682b100aa02f412d830f0616190c38c80b100a20334064805d09160dec147828b06860d141a084dd27ee016c19b805f00a600d481f8b470a562ae202fc28b0c4d016e145828f00b6014c0e1405b8ac2135c27f8bb701e2459c500936280a3015432181fb06160c3c158825b00b6017c03280510336033428880bd030a064c29b80cb09fe16a45fb9392819702c406687190c32032c4d54193a29a0df20c2c5110336014402d83b70032189c26c837b039a13f2058c0550c8607ec185830d061e0ac412d80cd030a064c4d480c9017a14442c880b12442017c028819b197a189c1db801906f613647f284f88c4f0a3c26e81c397ee00620cdc28b03860dea058c59100aa064c05e80c90c8607ec1e1819b09fe183c26c914901620d9c41b459183f60c3c186830b019a0ac402a8185032614441b484d08a2309042a4837b0516074a265c3b70b5213fa234d3f711620d0c1dac24506f50da666c93cc866f27541be419383f60c2c186819312fe32bc53e4203868208bc1bd41a7868208c41bd419383f60c2c1878193137632bc5cb4193830a033438c81fb06160c3418782b1032623a41018ba90cae041466080c9017a069c4dc804d21c20282101c71903f60c2c066841d146a32bc4dc4193899607ec18582f90562064c5bd8b0104062dfc83682451359080e0fd82f906162374316805505b61bdc3378c2110c221449f78b710a5a10d45bc8b75192e0e5498a4193899618b423481fb06160be416d82b10ce6064c586833716221bdc2888c2110b61ed44328202866f41b41228994832719cc12b86490c5a11a40c280cd00aa07ec185830d061e0b6c1548369066e0b2c3dc87bb10c60ed435186f70afa189c65a92ed03261d7c0728ba70b222e2a313c05503f60c2c5d9939717310da60c281fb06160b6c15883690c4e19da1b4c18503f60c2c158834506d20dec56e82451319164626884cf0942123c2c893968cef2ecc56f834306f609144de46278ce61bdc610885b10ca4f5c24984ce89970614066871903f60c2c17c82db160e2e845b982a90ce619dc5d186f70c4e119c26581312065132e3db886927ae124c2654677819a07ec17c830b16e6095c38c8ba10c92061416d8cb525da0da40c98b9b15b20cdc16580e52389189e06681fb05f20c2c5b986730e322e84311818505b60ac41da885b0f6a0b2c082860315b11446580851115a10da61a284ad0dde0b3c682426d895a13320c2c9c7030a1c4c39386f5019a1c640fd82f9061e0b6c1b4826d109a1ed4432862708d2315c4e18bf08c4f30c45f0867720664f5c165810709263414578436998a611a4616426d938e061439381fb019a0c3c158826d06d211a45a789a918150da63938b5d13523092136c1fb061e03343938627138e061438983690dea0ac408293ef0a5a26dc2348c0b04da30aa4dbc7130e4e07ec1b486f5019a0c3c4db8c2e8c4f189c3118c2e938f1c9c0fd830b061a2a1a4e1c1fb061e0b6c33b82cb20664f5c08384931a0a2bea4dbc1fb061e0ac431393ef0a5a3094628810504db014c13649a980ca0412101d03327ae041c2498d04830b26a40fd87130e4e0da406680550c860c2c186830f056233642638105279a061430784fe830b07ec187830d0406336405e80c900aa190c158825b030a45bc4ed84f8935307ec05e80c90e261c9c1b4871900aa190c18582b1020a26dc030805f009a09b42b08b471b06061427e44dda796137238cc1fb00aa29cc32189c706162e4a2b1c493145615661a286ee834f0d040d392ea89bb0e0c1db8cc909fd0a4e1a2870d06f503c62b989c280ab033407881fb06160c3418782b104b60a4c50289a900aa12ec2b1855906f501564d481fb06160c3406484dd01120edc38c829300aa08fca148a609353137438c80a503f60c345028293061e26a44ecc9d9155526a6158810505621c640fd80f106160c3406484dd01120ee42b1837b0e4a01544fb8a6305f21df4502829300be4c4453e84ef02623b722b1c36909a11376502829303f60c2c186830f09ba2e5c5cf846915091566392855889bb01544d48a1505621c6453a829300aa261412284dd0ac522c69fb877d22e20efc1e188b0940b2814531c1fb0526) (q (ReplayFast.packedGroup 6 0x18a65e3862904aa192413387a111322cbc5698b1312ff066402648998c52099c3d082550c9222645758bbb032a013244cc62904ce1e8412a864915d2065c0268bb8896b226451d84a98b7a12a403e804e84ef20a417d8245068a1c443f7827705420aac513427790520bec12283450e2212d44bf889909a2133c13b86e50be925fe21c84d1099e1294372890b04ee17d225ac245068a1c4441482fb0d06184c342837b04fe231415a8ae917ca1a0c342864910520c4c17d82db048a0d1438887ef178e2cac4868a3b17d609540cb93eb08721e845f1804d1772171c68785f5096a16641e4496d802a002c06848dd95ea05c455b48c58b822d24292837f07c222c61e485990be920a6388933081bf065c326883b10524e0406f80e5031228b241cc18915c91fbe156830b06e91eee25285588f73151c1d047b78ba206a42eb47a3939214841c180188ebf15cc2ee85d08e6f17a439b47078c063192334c48f19b20f0c33442378e0e371a0cec19d046d0da636183688e33132c66c47078256307c09c8dc30db60f2c361870686d34f3426583688e0f01cc82f907b081a0f5c24784531b951b6e87b8dce8d5f138c07b4677987e310437e8bfa8ce320e487c46698c06168a32bd16f2251189e6238c490dfa300230ec5e125c1183e35c85e90b49166e2c4859b07910c5e18b80d28c0711541df8a088b5316442d445f38d4e1acc33a45918d5e1afc33a4585906e45a22b1c15528c51586361941b0b45153e25893608a7b14f47e34509833216c428444d58c5619c426a86008a2307b4844450b814a089227cc3ab26f5137678685a4895f1014257846489b31c3437644d7829a4aea265c3c7245e49621cdc99702dd00fe01f851b073512fe34d90f10826142a25dc5e92411016602c8fec88d30dbc395440b87d62aa21dcc1ed25910dde2b985e118e104d609a8afc86bf0eac99f433781ce0d0c88c897115dd0c8e15c8725131d0a6e1a2911284ef0f2c3e791d1095104961bb93d3067e0492130ca01015509761a691ac846f0d349d9421d8c6e0afa08ec11d05a107ee63590510b5107660f781550d86279a0ebc15526e9070e23d841a832311e420d414f829e011c5c480c9032220646514191829e011c5c480c90386212c0f58191223a025c6ab419183d604ac0c886c30276355a0e1c139008e070c639825d00ee1d643a887551ffa3f5c3ee90750faa43c41c38d571d5a33749ac82c503fa316c0eb886702b24abc08a41d7808e070c63992fd1a6d066e2b683dd0fdd053e023819b008e0734425857d0192186c30581e909fe13bc0eb8cdd019207a414d814f1aae04c454241d784ba09840a48ae1024e0ee404341cd89de15a48018ced1ff21f64172937683870174064419ba1ee328a0c2cca304ee34da0bcc25d04c2117c9a8408187524c7202dc03b07ca1c1a029c179008e016c5c485ed1af217ac13d860b0cca0a1430b80530dda35948528185109607ac02e8c7301020a1c0eb81bd16162c4458785b10df62bfc1188b02830b066c16d81790102016c30b860b04ba096c11e824514ee2db45c4802d0b0a16542f681850d920dfc1f290e48337066c0c2805b005a02020cdc2db02f2016c30b860b04ba096c1bf83e5183608c41158b6d14ee2e242f685850b2a4394364417993de0202078d36b183502f61f2803b01534cfc29d839c8103014c0238d7280b7014c02d80bd0152020205ec53d214902a6143827b0aaa074a040c04711fa33f40298d7300b6185c142827b01021e74017801d212a02a42a985e90dda35e41bd83631246237c48f85970dee2482054cd371aca14144964081850e09ec0e8405b8192016c02381b718e60204054801d050a09ec3ce802f0bd20dec84a8d7906c6134448b40a983723592040c0a90102328a054c1511189020600e825d1d5a337412d826120be01cc20687590eae03642a7879f0ef2054c07c884b06b24a54110817902b207f40c78d5e80b7032402380a906b2212c1af835300a602042f9852700b61bd412e825b017a0c8c38d871516461e8c5aa40bd829e09ec144879d18e60414055896c8153014c04085f300b602a405e85510e462cd205ec5270dea096c05e86f504b61c9c59180b116a902f658f8b3b01630a843d140a980b602a40588b3d0e362cda058c2db050a09ec1b940a985b60a1413d837304ba096c58f82e5164d02060298d7300b617a46b280530bd242943058287050a09ec100821515fe2c5c2c98b150a5219a458c405b80a6185c14286ed0bea011c6b98cfd1af2014c143828504023fb410a8aff163a404c2cb879b16361be410e405380a602a407885e10bbe011c0538cfd1af23594040805b1a6e488c3a6879f201d016e029805b07c603c402380bd015217840298cfd010235942ef8d7904f6182c332828703b200ec0cd809d0b8602c20cdc28504f6097c03c837b06c62c0a078cb8900a6011c6b280cb8ad24022054c04701e2032c5c4861b00a60a1c05e82770a42182c13d8cfd1aca02a42f3866509f213ac50389b5141608dc29680b0830b011c69b40f1817a014c023821700360a1c13d8d65005e028c84a81b903a621d205ec047017a032c5c480531aca328c2b48f2681971784064c04719f902f602989790bbe011c6bc8d65194606e41b190168163269c4d185291341029e0238c728103) (ReplayFast.packedGroup 6 0xf141db8317064f09cc2c8941b0b550c5e1bf80891cd6354c6a883c5076e0e0c1de831722be3dbc19392c082370dfc044811b1cd601cc193d1610fe60fdc7b2431786fe02741e283b70b5618742718f7d28223d92180c2c50231046e08d809d00160054470887720be0184206889501ae10ec8fb88e88237022473b88470fe61f4c02e879d06023a04209811a860302246668ccb013a0f141e183b707060e0413993b702a65194283848e84e7044c04e8326823702741c0879d09a224dc20d863d0c8225f204ec11b01120274740841304e5027604e81530112046c04e83830702333466593b7076e0f0c247840d04e70dfc7358e7725ee211a08dc09d0236417c20683c3001600543be81450602036208dc11b04e601cc8b087f3108e3b3208dc0730eaa1f548d480730eaa41d4139800b002a027418b80f9269a0f0c1db8383070204d42858c8b1c2e322408d450b813a09cc03991610fe60f0c1db879d108e35ec6bc85910f323e1a139c37f1aa6354404e83c3076e0e0c1c0905f081a47d47b7811ba76e1e6204ec11b0a16124409c809d022612441ac813900ea1d5c3bc87590f3e00441de822103fa43fc050409d80ba027403a87550faa0e2487b8272813b00441de822b047a0272139c4e300ea45843f98757200a0f141db837f0b2e4e8c13991db1ef5165e0238839257e322c2cb4839878a0e0c1de837f1aa63dec8f78f6e8b2f0f141c183bd1c4a47bc70b450b8112046c1bf8e6b0a16017495f8dbe8a170224248800b002a044c1bc835910fa244405580611136245c26784d10f8238ec09788ad08f6244c06b843b23ee247a08dc0891cee124409c80770eaa41d43ea811b02260d643ac879f224a022473b813900ee1d5483a87d50236044c1ac87570ef200441de80a102b23f6a08dc0891cee35e46bd837f1eca0f141e183b7001600441de801500ba00b47068f9b004e0e1c1c490f7008a4bcc107840d09c63e6407c823d01ae168c5c092ab0c7e40e2044c11b15c2022408d8f99076e002c042850b03d20734248450b82b6046e0058597044a3d24285811b0225165e052808907860edc00a81130b2e07bc03d849106f20d64456812f027a3b347c39225091a1f04267459782262754193c49106f20c9a285c3b70016021404182252785046e08d84908113002c04481130a1602242cb81129053031443c4597876e002c00883bd014a026c04e80850106089c19781e910fa21ec24882e1111a05443654089842e056c4148217076e002c4ea849106f20d6441d83d507e21fcc3c48899107202244568597027a2484173907f28723e9c2ee8faa9073085c4ea837909220d6441c887c913320ec1ea882902a20f0c1db800b0112165c247840d25f120ee10b882913aa0de4248835910fa011c1e183b7077a0dfc6a9883b141e20e44ee848e90770dfc10b837909220d6443e8f6f027a22b441cc07b11bd20a64bc89d5042e12441bc835912391eee1bf83a310fd1eb61bf83a08e3b249c9e5889c826b104c09a46cd886e2292326c8ad120e0b9c490462987d2117463f43998502419201ac0350731171622c87ac8b7b1edc81f85d08b33035c18b93d0833b0aec0ce4241856a0904836443f8dee19bc610430f861e1c741568231087d12e634086cc896b23dc37e88f481cf039c1a884ad02de1eac75684cc81d703ac07384c489530d0c1a0809e894303cca47442fa3fe126a1bac47f0e36413a157c319055d0cbe182811c846b0ad411a8374853f0ad411a837284ef0cbc1b24267855a0c2c1b9418fa086169206fc727266101f691f80a080db3f749f54033848a0d143888fe110520c443f7818f03de01e403e85f500660a7c250829a80671c441228829031e07bc1a287ef062201b4133807d0bf217d42e085af06f60ae415a829905023f8413b8547006610bc25484b501be2d4450e843916a912d661d8a4f087230ca254caf310722b5a217c8dd14a10a7e841801501a100ce2de80332106463c2174277848a1c442fa85bd0b8e0d1413b8033118509de3888245068a0dec15c8fe12639063e1a282450e220dec13f8267015609dc6878215031d09de2e3804e84cf099c1a282450e220dec1408fe110520c443f782770dde12cc25a896d210509de2e285bd0dca12e40b74267868a09143888fe110520c443f786ed12da0a7a036c06d04ee0d14122871106f60a047f0882906220bec1338683095205bc04984b9a1d612d603e859903e912a613b882905f612b4372890d053d099e37784ad096e28ec21c8be280db0d14122871104ee0dec15c882905f601b437784ad17d101b641482db068a0914388827706f60a6415c87ef05f62f2c1898bf30c5e3f8418882670f42208c48782b5166609fc14086130d0a1a0c4628bef053e16bc3729083107605bc03e859917da022c09380ab2096001c036429f8d061a1412287111a1e12e4458427790520c4c17d82db048a0d1438887ef04ee12a425a8bcb121e2bb45f98255053e4fac3d0864d0c261a1434187bb177a18a45f788c504fe41b23ddc711048a171c68785f50b324942326ca310dda2ef42e08bef0c5319344bf44b5848a0ae483644a98e2220a417d8245068a3f8413b8a3d0cd628e213bc3450e2209147f082770dda170451886ef10520bec16d87ef06f60a6415a84b50c521eec25484391215)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47dc48b804d115a0dfc25280511f8622fc0b8889a81d701b48fb8917009a0f0c1db864519790136036800f1246033c489891f0bb620e2007c06d01121b44130890b130e03ac37b891f001e022437b8327009a0cfc0058015121a0de2026c0890dee240c337864b078600441de8015121e0ce41938379061a0c4445a8127009a235c15a877c809b0e64172862f053a065c47a8195009a0dec1a188c701c31e94165404d84aa09f415b88a527d61e8402680e10e81065e14e82e504aa0d0447781a712ba0adc0cb88a527d61e843da87410596038607088c7128a129c0b7430d81121bdc474400f84c201b404480eb0dee247c3688987001e0c341938378801f0ab404486f7116a0c9c1bd83990686003c4bf4327848a222a075c08904c21b44485806d1242259c193834f127a03ac1dac43b114d03ae1e183bd001e03ac267434f84c201b449080890da2261c1a7824511190d3e368808904c2261c029806d12420c9c322805f055a0dea02fc3c507860a3c19f805e864f098404486d1130e0c9c1a785550a390d3e04482610da20d3a193c26101121b44193834f8f5a1472193c8d9120a233413080890da2261c2a3851c84e70a2c13f83b484c347dc130894d013a14e44d04261869e269c04e866b04c10876494821d1249098604e902b0aa6233c8fb818911f50276036891d13462442036c08900da1b4437c88c5013a268c499406d80da25ac044826110ee0d4c4b3827312b60c9c2ed894702360dfc21c84350742229c49e8555019a141415fc189120909ce044835304c20c9c130808906a6046c1bf87b884c301b413089330a961eb2130c06d04e6258a10ec00b002a08744c7826120ed09ce03682730aa224ca139c06d208224cc812873b120905de2a8940880db02240bb806d09a609cc46f894d14621814833854484e7134c0bb806d08f614cc13989a311de24d42ed8a310c0a19b434382bf20ce233c492892b113a249c484892d0546065c31680e10c9e0fe412b832d268509ce299827312ad14ce0448635057e0d3c04e89391146176c4c644d382ee01b404488990abe11ec2e784d3013a268c49a44d3878a0ef41bf85db11964cb44db866d0d9a134c299834f0ba91b361de87ad134614fca0244d38b5e24bc46789251256249c48485c10c5a0fe412b84d31259173e8128935136e1814833892e8abf25349f485458abe15141a7894a8abf25342a889288a8b234c820850b831223fa23dc3810c6e098445b841a869f15142854273925e409446a91f704e509861c0847b1325039e1c1837f125a4154467406d81121bf445a806d01120d4c37e80e7107602243668353118a046c1c1837f04c2173c1a788e9045600441de9111013601ec0ad85f70156164c030855e84c30d4c08d83bd04c11b36462835302360ef42e38261911623a411e807b04c1039e04486fd00da05d4463406d8112231443b835302360d4446184ad1692171c1d384b503320d4425680890dfa232c48782e104ae230c2e38fbf06fe01445a48c39128a01b407380890dfa1b3449d406d818e033c4528fb912060384036417781121bf44dd89bd02ee22924dec12b011226ec43b88c513561bf44dc8173118d26ee095800b002a26ec10e91f701b126ee095800b002a28ca4dcc35116ad26de1a89402936b10dc493495392a6245a4d5c3c3002a049c4658122918b231437e86fb12d526a631e8381083513de2a284f692a7254c37d894e934f24ac4d1c37f0aa20e824d0c9571202062446a9025125d176e1c0837f0bb5265632184fe932718dc20d48b781120f0c1db800b002a22dc24786fd116a0874519498d886e250a4c3c96112ca1bdc4b1497f918e05c4452497d847607d24b6c0d1056e41b2465c4ad0f55076e0ed88ca92bf31344ab491b855a0342486c2fd1fc20342485c94f12a61bdc4a848f7914610ec49c48ef87060dfc2e18c4e91bf254437c895290ef21dc4a848dd8016005406b48cd8312256a0c8c63d032123164b486f912cd230e04488770dfa1be4996896891630224490891f0dee248c9968916913300441de80a0912b019c1d1487b886a244a43bc6fd129d20ee45286fd113520e621a89148efb0dec0d3834301411cee4ad818911b1176e252842a8b53194c33d86748b2f0f141de8241056a069c2ed459180c2035a28ec93112661bdc49a44b5896a23ba282c50511b1142e1c1863509f9141e495852912610e9e1d3895e8a0b233437e88d6874f257437e891a864f244449886fd12650c5e4b289610df62472139c1891201046e4b189610dfa247204ec9650df2258a044c11b0a0e02242828316811309cc08d809d01120c9c04e83c5076e169c271873b00e60274473811b0112141c7498273013a0c9e2f580ab10ed09ce08d808904e636fc7478317238e39da139d20f04e6014c1d38507013a0f141db8da1064e3ed2139c3a70a0e02741e283b70a16367c6d08fb50b5209ca285c09d078a0edc285941b0b4d142e08d83a70226141c18b91451c4914167cc92bf1c490e9e28283a7125d14161d38507062e14147da85e1005a3eda282c37f0236141c18b83830a16178428e892d0a0a3e6c8e38e268a173e648e38e24874f0dfc08d83a68a0f43dc27783890fb61d3c0448317023645d46df431781120dfc735831721ee3dea18bc37f011239ac6a98d51013a) (ReplayFast.packedGroup 6 0xc6c008837f066a1e741d1433584b60f141db85f30b4e0a0c68e42eb85d611fc00882a9001600544d480d686270c4c998433380ba0e8a193c38323f90bae008800b002a0a1615480d0819b00441bf8285019a0a2413d906105521c0c308847905250ace1bf83a28553013414ec37f051d0a16008804d06fe0a14147c06107450a16329867b002e2372136c7ad002108761c183810be642740fc4219a27e212a073c28f050a17ca02fc28500bd01ae1bd806c802f0e0c1c0829c802324a44978011119e039c1548931002e1bd4393871b0e1e244449989350cde08642a4821d04e601ac47840178022233c154893100a602240188933002e244437d89350b5218f413642a98e424fa210ec0310dea188c1c1838110d2200c10e89250c82106c81784670afa1a72035c04d07020dfc03593dc84330a9c01886f50cb201341c0837f1256141c159884d1046219428493dd11e201ae249842b0122249c24a88c0802f1c6c1c1837f20aa0134121837909a2165c36185f4802301ac4988011042e005c15489330e36022410c891106f21344361815a84331bec10c89350e0a23c2154c06b126224ac1c0837f00621bd4393870f27e2244449a884d0432208c43288f127ba23bc249892d0856346c9bf4017866a24cc01886230dea1c9c3878911126a0864337833311e223844778593125a0c9c29688fb27de0bac613884d233221942b386d8802301ac49882a9002e002c008801506720cd449980310e4e1c3c488893506ca148c13681c3870219040e14365866619bc01886f50c460e0c17683650f961f2442888030cba10fc34f8527124a15f481743358c760cd219cc06b126224ac19c83a7032224ca1d3c2a9002e002c008801500621bd4393870f27e2244449a885503120ccc3e688fb06ca033c1768522867301ac498826d924a087621a843b0e3901ae1c0837f0e420874018893320b23fac44e8281219226d2026c88900d6013419c887e809b0134136433991120dfc1d0800b00220e8c9de93cb06710a7612d863f0c3d09e614e89a904f10e5e1628e9a8673222c64f8880866b0e0c2c784fe85671894294865c84c30a0c1478372809b01340c8c3810321033631e85a880d7268c43f404d809a098400580110f7601ac44480cd0e420cd42a882b311a6142c4a540cd911609b4130800b00221eec03393cb009a01ac444837f0e4e1ee41d08527067221f4026888d0552098400580110f76019c4448883110e03340c4882910e1033617686f50c46197442788030e1e223c21f8439110221bc05880cd10f10dd61c0864508350d3e74e87871e110cee68e85a28673098443a43358c6a002c008806b00ce152c280432787062652072c0e512850c364ac88a108722502130c26111110b2e49b889f0876253a13cc93f04f224da155c7230e220a8614e8293913e0a4c49f429d87860e041de837f0856432407984c0852710e44a74279886e227a130c26113a509ce2d8833c84db005c0058011002a4f22130c55510fd01b603680311241003e018800f12d5095619682e106c9017e1a2805e848307bc2b142278ca20e5a0cbc3db278d05c6393827282370c741ba40eb803e4612070c4050a9d00fe1f1803e80631a3c01840dd88aa1ffa04ec3bb168901961ef844880a301942a1404d911a00c6026803111c50136026808900a200c44858345129a002c00a823b27861fbc4b6403181c2013406e82b7034e02741bf8b650022005c1d0853b035a0e8c03084cf0702408c029800f111e194c1a284ad00620a5a06ec00f009a03ac06e88a901c2046c0b881971171037600880eb02b20ef402680e1013a089c06e80a0844f0904005801106fe0982075c09d01c20134005801106fe03ac113824104aa0986122889484ab26ac1bc93c3029a09b445d422781d6003c4648169099d03ae0708051009a003c0758969115223241a1811b073205bc25384391291065e007804d278623b208dc245111d03ae04e80e1009a002c008837f0482046c075834507324f0c21888ba82370134070809d0016005408d891b20d9046e120800b00220dfc075c24500ce0e9443985e52659038604e837f07460384451809d00c22222070c0e1001e25942ed919a81cb10e445140e180a2258204ec92f009a027443f803311c10376836827f068a320204ec0510a3a0222028c04d001e0ae402889a3126a41b4122887e80a3013415c800f078a0ef449787ad204a14fc2a591f70cce18144b28345052613642ea822703b5013604e806d122e133c036891f122e013447c82a104aa003c49184a5095a245445f80dd120e19cc17280510872226a06ec0e500da247c32480890236003c491838307021a1c81b9273146216bc2e084b5074e0cec0cc8279104e4b9c21a89190c82244a028c06d001e248c48f8917094a24542568051018e21ea028c06d117e247c02688f9054218bc07088ac809b003c036892323ee247c48b804d115a014448a80dd095a22fc0b8889b019a21ea06ec06d07020e0c007892301d640dc483825723ee247c3118089122e0134326865304b619d433689ab0c92046c0cb88bf11620d444dc85af0b8e17040b7889b096a0e9c06e82ab066a06643d984cd2052218c23382170d4615f40ad419780da47dc48b804d115a0f0c1db81711136033424784cc80a30e04007806d1246)) (q (ReplayFast.packedGroup 6 0x7ce00591e9079e319408f917c839f002c97783eb2506006c8f4917318da07cc2b985dd185217fc0e7925509be0972119c68b05ad089e2f491e4843b072ca284171801615cc1e78c650bba0fac3e781710c06143456391e518f21d7a0fbc1370daa1f44404838908de138c3478ac6833715b422382c50f22066a0fac65528410216a07800507d602942f2840b010a0eec61441db8ae617ac1f582e9185214340b841c3a47213120d5c3450e124b7a0d3d25500f906960f892ce832315a491a886c82ef46f48c9922282e704fc8bb4171801615cc1f583cb0e0e47ba0aec60908c9046e1fb835b2159016610081b700b1039e12c873481cb0c649f240d382ba40a2067c97702ea05cc50b40c7899227fa044c6f5099d01b61ae812f154901ae005814708b202cc5d5902d079a4a8c92640638796504c8f8406188b23fda019ca53006601ac30a860d0c26185c04e808900c2115c354848d07960f340368a550d52295c31186f508ae119c33682db0d42018c346872d05f62882030c08914aa00cc22b84670cda018416d86b114ae123431183cb0bea17e42d785c70a4e296437b86a1182e218413888510cb9018622b8061091a0f2c1e6806c80c3002c0448a550066185430686130c2e181433d86810d5a296451d85f500c2172424886570df6120451f830f01a902260198089006625cc50b809102e6286a044ca3f05721c8c0d3406b846625ca019ca1708ae119c5128a530066031c52b848b091a0f2c1e68089149e18ac06980cf00d6085c33686130dea1c2c39185e70d4229645218a3f10c6305c3e685b104ee2944151853d1439034e17782ed145e262c51f40cf83ea2882063c03314a61aa403580c70aa22912063d04101a90226309860509ed01ae0bb8a448067294c52a80330cf61a0435886a914b228ec03084910df628fc035837880db07dc510406b848a25ca019ca5514a6289450b845708ce295c245848d07960f34036806b0dfa1bdc51f8a59144200cc4b9406d94ae181416d82ef05da28bc51f82ad206901ae311866d0c261a84430885b10a221940358a59067a09cc2d78a510a7a28749f793f10a4e40bc527406b8d0e28ec510806300d625f451f406b90c61f3443088510c460a9c12a865d042e4fb2031c6871476218c3e6886110a2188c38886dd147e0a9c12a865d042e2082030ca1705b60b7c1738a3f14ae2884356806103ee08ec52940618d520c4c816405f801606940d58018809b002c8898b090ddd00c620f8496802f05bc03e4011825a41aa007c1b7037a3c4a005c017076e0f14007800b0b4600443ce82b2802b0f544238f3b0725002e1bf80110742005c005806d0bd20872007c26d001e151c008400f84da003c0308017001601b4008873312c20aa42ed80e4801f09b400b800b00da0184395400b801602240188011001e0aa4155400b802e003c008806b001600540318285076e0f1400b806b00be19042d188e7009a08e41888fc480bf005c035800f011200c402f8729068a194c1e183b707020dfc20d848d02a6031c08d86750dbe10ac149405f811200c4007806b002e0f141e183b70702194431b870d00be106c2468153028e046c88186748113005c007895080c70f0c1db80cf091a0dd2007c06b002e0e041bf832300220aa4069837500c6259c4538439128e176c21584c7001d018e03583230022005c1bf804d07420e8c031808912c201ac008838106fe034c1ba8031098e10ac00b804d07420e8c031808905520392069c01700220dfc02683a10746018c0448901002e01ac191801106fe01341d083a300c60224069817101ce08e4473417192c200c437a837f0742149c05840e7802e01ac191801106fe01341d083a300c6022406982a905b60bbc066906101ce013400b83c5076e22d447481c300f6168c4c240e782e210e444880e7112505c646888b301cf06240e1830c81a70dfc02683a10746018c4b18089809a091439381710a8e0e64018800f12b632d415f88d880d701ac04480170322034c073803083230aa4008406b8112005c026870d006201ac11c88ea80d71c3415c834500d5034e069896681cf1c4c16540898112005c007872500220aa439388f712c1034e1da893c81130044026829d01120b2a066c2812235022600b800b002a035c32883c50786096c31c86750d1a0be4005801528f501862a58010802f0134005801506fe004406680d3002e01840448953129a15440bb83a520821642030c0d3129a00441bf83a30022034c02680610e2a064200bc1db002e0c54026823f056a056c1bc80e706e5076e00b831503b6085c1bc8261044e039c08d85f2844f25e40edc017062a01340a7822706f209842f9898500f60c9c9f381da844f0dfc1998010843b17bc0ad411b84f6053c10b8372802f0044005801502360aa410e865101a2005c35491f6843b034c00882a903230334150411b802201341bf828f01a6033413c40d38022002c00a82a90322034c08d82eb0636096c026807b044e0a0c10e4227809a0bac38b831b00f611fc18c815702361c6c157863f04b60f0c1bf8d1d12be089c2f984b91b1205a426443179cea00b472f4227844e0d2c6b393a31a89046e17580110e2e0c6c0c882a9019a013400580150112034c08d8313062d0c6e00a831b00220aa4005819101a50c6e9f1871b05d6) (ReplayFast.packedGroup 6 0x3c0226cc1b713e9134e8f9838889830a2c81f905289733c0c6eb8e41079e31b225ac3f51c3512961e59412892b272c248c41924b1123e85c93491d59122e6db94351b5512262b985df0ba10e861e585df074111fe2099318876f15dc1db44458ada493a02fc05f0f45073e22281ce802b41fc00a447b80ba36f2224c007244907161f481c50396069a21fc6d1255510ee97d8e7e84bb15cc12e40159d56005221cc461024d10de221912707e910d60e68eb28863085c16d835906f22cd21fcc1b71d410f561d2899c87931b543a243c5910a4dca00ac38d00290f0e3cf9372877b486c6ec411d87ce002c08e86c90a1a4a121dbc45d04f10ed60e68f4686e70fa43b6434b8bce3f420d2d3850f1e117c0b4923a821b0dd44f1406982863a9200ac01500d20694086425987d60f2c2b985dd03b60acc6148258834b211c3f987d32006211c3f987d30fe21fa495f81a51d1636e41c3840d061e095474181971c69069695f804718ba138c1a583eb0f3a01741e585730bba30a40d2434b9b7631841e585730bba076c0d2c5a30d860692187c2a90f3909660d28857061d04369d6810c84ab0f2c12c410d802a01a408683d506960f2c42387f30fe21f4c3f48387081a0dcc016825516fa391424c82591c510dce1e58e87032e38e412ccd69192227ea086d2bf108e1fcc3fd87d30ef60e1c206878908a609641e5837300ba043472587c11c5234441c785be821b114c1f483cb04f215944e583d504aa04321c7c6c30f3104363c48e950f820d8c3d781e5021a38e21b9cdbd005a09546d6434b86e63a42034c01500d20d2a1c0c04706fd0436088810d02fd0d5e3b28789023101a69d6806907024afc42387f30fa60e1c206835702a2442c1c743a18ae6478a034c04705520e041d08d9b00d24afc70f4381870240b21d3cb91281d08ee051823a871f007c70f8dcd1c3227542888ded07071d8c6ee4381814a011c0ad837f8ae617740b883eb18510d2e9d6801506964afc12c4373805a056a12cc79d04b2056a1a5c34b257e317442384e30fe61f4c1c3840d22160dfc35b837324d50dfe35b83cd1c4217a40a8947286eb0cf4089835d0b7d0d2e95f92c922160d2a1b9c44125310d9634790d486970f341d188470fe61f4c1c3840d003e05441a59021099e3034244841f08824a6470e434b88a649ac2c68339879a0cd622983e904f10c662c68718862722bc14f41b58d1e480a00ac01503690c2e8b685fe836b1e740da40e781ce0642182c4ef06fa0e944f642f1841e07d2141c69b217509b60a180b317560a0a12cc02d1c45073e2b887ae836b4e8c42387f30fa64afc8018e1283630c141244015a746005402e801510320d2a08ec3e7051e0cca080c3cf03da02940428a9a8133110c20f8497071e1b44281875e802b0f5497d80990ae6011c08e8e7b069632b42ee88470fe61fec3e9877b07120e1c271840d003a00bc1f581cf002a02cc0a2801902024c04800925b22e2013a00ace31108e1fc43f481971cf239ec1a587fb0ef61fcc3e9838909c60e1c20685730bba073c1f5802f003a390c656804704b20bc42d0801506a60d8c74088450dc21cac3db875f228e14fc2a081032462030c98940159cf6177442387f30fa60e2427182590fe21fa40cb8e790ae60fac1c3840f09ce13c43fc879f0f1232ac18586e1112e1d7c0fe85030436077c00a81b5036209b2185c4d104462fec0c4830b17a90bc62ee85730b46002c35f8319063a0ccca0f850d1335096630784d11759073e7218e5306b2007401781cf016600641f585dd0ae640040f881872462169412c86070c261d7c4d789b30e261b220e7ce431ca60d640ab91631c6243f40c1815901f2013c06a81fd04c60bc208ec1cf257e047470841cf93aa17742b98047108e4afc3f987f50f7e1f4c83a8389070e138c2068ac7039e1a3c189833906b20c6c86a8dc8839f0f3c05181f3039d02661ea809925f627541b2410382020a5c0818ef681330cd41ea92fb01320d9673f886b1c85026604c8f0f0b7e211c3f98789079e028c9d88d111d39026642387f30ff61dec3fc879f0f120f3c051917d02560d941ac90fd0306056407c809922ca455a1b2cfed1e8d0d2e95f8db4866b4e8c19a433d86b2290219ac33506734afc6ec4335908e1fcc3fa878920ea3fc47f68e1486670f9c6148ff504f104760238f0b1b06006c1e780a3005e0fac8f48c6d22fa07cc7a49173132e04747688f430bfe0d64193c2c5053e275a034c01b014601a2191c13d0262370a18dc0eb19ce450218ac68f25b90c4e2df8ff11bd10c3e36185a2861b0dbc1b681a70f550be625184b30e61002e005862885df002c2cd42eb8016195a165c00b23550afe00594828567002c63240f5801603d2157c00b12a90aae00592288553002c3e742a780162822150c00b14450a760058c62817f002c05f429580164de2149c00b21290a3e005867c850b002c96d42838016493213dc00b1fe509e600583c88187002c061401980160062139d1df00e509c637084c884db00a4164426188be521c859425d83e2169a0d2c00b0bba0f2c63286030349096e0058a23012642e212cd23107d615cc2ee85d50ebe4004048885d17ee4b3c094425587aa1cfa11fc2c517a508ee005938707d64a0c017801b23d245cc3e7816f05020a5407481710f89))) (q (q (ReplayFast.packedGroup 6 0x53c04c80730eaa1f5410783eb05d201740fa92ab0a2a023c6b186e90231023e878808e82330c340e28248813300a42b985e1002e31c402f81eb042e053c10783eb05d201740fa92ab0a2a041c01485730bc231c404c808e820f1ba40e29355034d026636881eb002a4b043a887550fd241d43ea80991fde06bc1c4824909c60d1421285a481330bd46e3829f1c09023e1298118802f005c04781db002a39b46508ca5020e212c01485e1027a083c1f582e900ba026495585031b6639bc368802707b6110c93e839308221f7c3f190cb0fa6000c3d7881b25ba0e2426a849b02c21d0a0edc08f002a212c09c80170052017404c80710ea21f7488e81188133178410781690131046601480151efe380c1ed802723ae0ba204cc3e708be4aac42e93fa811f005c015c3cb0231005e00a8029002e38bc039875520ea01748ba8dc6802f005c0ab8015109644fc01485e1041e0fac9558fcd058a2a8a00bc57307960a1400a884b226a023c1c68029042e053c1e580150bc215cc10783eb05d201741598c2925563f340158477002e168a047c029042e053c0ed402b90960e941628a9c805300542b9808f005200ac1e789d503fe026413d8efe8537110494e4099802a02640ff919f1bad07fe047802b13aa0f3c01480150ae607fc13dc3e704f609e42208219253907fe047802b13aa007c1e7805f0bba15cc14d81fe855f01ec4eb429b82864ec404683eb056630a4231846120ae2b1c18d91b70c7a211430f82af2646024484941ff811e00a404c802b002a2754425805f0bba15cc10c81ff1c0a3b1401381b71fe20d64269874709c61efc1b28ac683ff00540ff81b71fe24a7c3a384e321960c5456341ff8ec6371a015c099011e00a401580151c8236cc0139367283a1d1a057c7e702be02ba04cc09903e6023c04c801d00be17742b981ff07ce30a4051802f250645cc352825585260c2a0ffc015011e02644ea821900520bd494e4099811e007402f85dd005200ac00a857303fe104c1c387d10fba1fa41f5802f07fa400404c8e6f270a1e3c90881f117ee519a04cc3db013107fe00a92d91c5d05de2ee857304f2102433f86850b4614dc2e8408f8796023c08cc4590565023e0158015011e0324720837f031a3c0417684c10e8e1dfc7f3408f8ae60f2c015811902ee0a1400a838d0566115c4ea884b03fe0b5c0db808f1abe3b141bf823a811f0e3400a8119005605dc2b983cb050a27540ff81b7056611542158151003e023c1bf81d507522cfa11dc2c503aa065a0ffc3cb0566115c16b884b18ea31cc6e38171058a07541768197874a2ca20bbc015194609640bb4119805604640c6c01b005e0a4c11d4119802a328c12c851c822f07bc9e64103877e0a6c2eb40b587964f542d1402b816a124c03987550faa46f43a887e90056005482f840d0206065c12a8ec6820700ac03987550faa0e2427183cb00de15cc2ee91c90ac207c205ac0730eaa1f548de802b00de00541548f891abe0962018d063286900ae8fa8029802a3bf40148e6d002a275442583eb06b200ac701801500be06dc0138359079e17742b98ff10e8e1d343a2877f0f7e1e7c3ee818d0436138c0fe8ac70baa1a3c28190d507263b0c1ed82ab1efd00ae4ea83eb10960f3c6ad8d5703e64bbc051928318da3b0c5a68211064e17fa014c0151dfa00a48f58e028053017c00a8d571ab6007401783eb0bba15cc014812b027204b44258ec3016600649189001030e414c30c86070836040a014c05f002a3bf403987510fd21d647fe801d005e0fac2ee8573005202cc00c92310ebe175436881fd03c2077c1d783b105861e3c0188f7e8053017c03987550faa1d447eb87591ffa005400e802f07d635646ad8d570bba15cc761802b03fa07fc2ea92ab01421454286923102b20b2c1a88019023205bc14b80ad016a1b9414c8739022e187c014844d0c420e2427382c8805701cc3ac8ffd03c215bc1d78751266a1d5c3bc87dd0f3e00ac39a810f20be495c1c8402b802a3564015802920be487c318840f277e0b22199c00b066510fe1f58159012210fc24d452da51607820f9c0a303e5130600a8f012446375a00bc4c1207e0a4413f80168a4713b44df450586c62fea02fc57d00be00542828511a3ea3e02283c36321a114162be920f00bd13de4fe84f68813119426f8409003113de5ef84650c1213f225cc0b5016611921fec0b300310f26563815d851e0574364405f802a0e341f5805f02b6017428280a51f223e0c0b58af9079204f41fe43c9814a05ac57c801500ba38249d88ec90792488a1fec3a5136201fc4c0429f87b60ff202fc50700bd05de00a8176821b2f342df405f802a148c08682ed03aa275442583cf0566007c2b983eb071a0e9425c899d00f629a410c80b308c60a7c2ef8845055e424c045809100be175214fc379053e0be68db831a85db13dc2888e06853f2cd45a582ed14d104364ea83cf0566007c2b983eb005e31b497790bd2506028c1498211276204342ef8c290bfe074c14f8281057a0be40b7410d93aa0de426880a30219148e00a8e41002a147690d8e708a2313dc0dc8dd68a17381c90d8dd68973075458284f70972486c703450985561bbc0b38bd7001a0482283c05d042e00540a7810102ef39c40bb8db28a0b00547394501a5b238da27bc1b7037a) (ReplayFast.packedGroup 6 0x3bf202ac51307c600ec12c82a900a9061e1f185730bba30a427a84f30b3e025490c40af811e00a40ff80290316023c0e980af05da061c70340af9c0e13b42e28dc706ee02bc425418b9a6600a404781d3031a3c0403987550faa41d43ac87830f3e0bb41c3804b03a2103407c85df0316088c7ca826306b64cbc42541d3811e00a40e981ff9b6603b473841d383a600a4047920f1c0d074e0478d330a2107461e585730ac2506c0e9408f8052005c0e881ff1b62023c03991610fe60aa41fa8df883ff023c0238259005207440ff8db90422486c6d642118052063404741ff811e011c12c808f005207441548bb5241e38620e8c08f008e09640ff801703a203b473241ff811e011c12c81ff07ae07440478029031a13647a88e4707ae4a7c27183a11d1e0fd497c87f30ff21fd4206877f0f3e41d40c582230096098c1ad80f9265e395a0ffc1d1011e00a40c682a91c8a486c74141d1811e011c12c8bb503a2023c00b80730eaa1f548de82a91ee107ce2b985dd18520f2c13c829510ae0e820e8cbb503a1074e1e5825c83a3023c0e8804704b20aa400782a91a663c4c03987490eb2402c82f80f90f3e1e0c271840d03160e841318faf265e088c1ad8a9883a300a40c6c3e30bc217141e5820f13e6063443392ab06a205bc079835e831b17841f1820f0566219c25992aa82ef12dc1ce408fa24205dc0148db5011e063473d89f3210a390c0fe81b7274d06360bb80291b6a023c0de81d1031a390a0e8c80505d105de0e8844307ae05dc047802907ea1fc43f481d307ae124c01d83e30156214c0ac92f5083a0e7428984d903aa13244cf41d38076178410792f3087e219a0e8c029011e05dc97181d3005202ac01d81d1036e3914a2d92d91c51074601480ab10a645cc01d83e303a226744cf83ab0992144c256875e83a300a405583e303aa074415d85130ebe0e7425b84c90ea5074e1f185730bc2083c4f985d710ce3a0c25b835e833b107424b418d9a924ea20c2c41d13f105de047802925c636e484281fd08260e1c97d83270fb103a634b8436811f448404740c1875e3ff49cf408f802e39846968e63009f422c1b281311c5900a600b805d02ee013c03783cf03e6063445e8c6d030a0acc0f7802910960fac94192ef042201740fe91e902b204ac03781850146006c01780e91a3e17fc04780e1033a074c15e80c081d33adc11f8f5a809f03a415a829f0552013c42c817700e61d643c181ff1fd23e220ffc0e9056a01cc3ab87790eaa1f5414f802b009e21640bb920f1d8e4ce40ff8f94856b0a7c015817700ba3a6c074812d009e21649168f00811f00bc02e83eb22e6023c04d429f81d205dc0278859053e483c7c0429f81d205dc027829f056a01cc3ab900510b204ec18792911d8d0c3e09d8bc4856b017477e8e9b00224a8214fc0e9009e05dc14f885900ba01cc3ac87570f063ff48028fe91f022f242a68f88853f03a4027885902ee017478085231df903a60bb804f10b239c402e80e8839f48c49c5418789da3f4a027c17700ba005c7778e5f1a6e013c12c802b1ebe3adc0968bc4809f05dc00b8e5f1eb64b0409d8757200a013c9488eb6809f005c72f805d1eb64b043ab90050eb23ff409d81871eba05a402781fd0a59061e00b8f5b25821d5c8028bc882ef011c017805d07d6005c0e783cf03e6006c0c688bd18da47a4977928301460acc09581ef02b20844197802902ee0a7c68f85ff011e03840ce81d3057a026c060d3210946061c00c80c114950a7e051921b053d05de02e85bf02ee3c2c96c8ea082ef01748de87d90fa21e0c7eb81771a3e17fc0d78fe682ef3bc49d78e9880534bbc108805d031a028c1f59283003607cc1e7802f0ae6177461485ff00521a940bb429f80ba35147968ebd0bfe0d6416281d3056a275a0e7d121039d026e1cd809a839f0c3c42c81cf053e0aa41bf92e31cf50a7e1878859039e01741c883451c8e38d473d8e8302be0f5c3d4829f07de138c72b87f30742054c36187d3099e1a641c34345a37a486c3ea87f506890e4642c846706ff4b8c295908a861f44840e780171c5a0dfc18781db1cc10dfe0238e6307ae3d44732825925f639820e7c05d002e073c0b4804f03fa0dfc42c838d00560d9473d921b1c850dfe0fe837f071b01cc3ac8ffd11550dfe0158e6106cb513c84541cf8056073c42c92e306ca3e745da8e7a86cb320c42c8d2d1d050d1602e93d8839f00ac1a2801719063d9c1eb81ce868b00ac00b8e631a5a3982193c3af211d0c56738865b1ced0c36a1a922b0ecd0c2e5ac818685eb13b48de81b90f521f641e18a98853f4c3494a410789ee16ac1478106850b04b4916427b803a0ff212ad2310739094e9598a9883ff48041d041db8262422a0e7d07d1cc104662ef8573231e0f8c27b85a30d4e041e2048465080a33c2074d21b1c8102be099921e813304dc950408f805e265c14080e903a6465a02fc7f3219611aa014c02f003a095200bc029042e053c0808029042e053c2f080150ae6005c63881eb00be023c653820f07d60ba49558515020e005401485730bc2005c638808f1cda01746d9802707d6083c95586d105d2140c6508ca51cde0f6c22193690fbe1f8c3e981cf00061ebc40d8389070e15bc24b849b09e2104421180ae811f00a42b985e1002e31c402f81eb042e)) (q (ReplayFast.packedGroup 6 0xacc005802b046600a400b808f077207547968ebd1dea0b140db8196801f01541e782b3001600ac119802903aa023c154801715323aec00782c5032d023e02a800b0552011c1e7857307c6486422a80f50bba023c61482a7074103d602a89d500aa002c01480f5008e04742b98fe3055205741548047023a486c9598dda82bb37b470c83831b9903d602a89d501da057402a857300163f8c023811d055206340db80f4831b16fc7508f1303170f5c1f787f30eca50d20aec05500160e842718047023a0aa40e8411d879e48641f182a90ae617840f6861d185226448af8519152d041e34582d280270f3c90c803b002607fa072c03b00aa0f3c90c83e3005215cc00f8109020d002e02a89d5001502fe4ea8054811f0f8c2b985dd0a262a5a02fc05f07e901e60f681d2801701541e782b3017e0aac119845b0016005c03c8047020200a42b9808f1bee37546378de51b8a0b1409b80e50bba415c563811d0d6638041ad837917b903966ea81d51bf606e4074408f80aa0f3c15980bf055608cc00b8079008e0404014857302ba062c0db818d1d724a7c90d82c509c63da48e485dd158e04743598f6f06b603940478bdc831b062c0db801700aa01e40238101017e05741e782b308b6002c22083eb005215cc0c685dd1852415c563868f027a0d64405418d83aa0e941ea8b0500f604f4534418b802e015403c8047020202fc0ae83cf05660aac2208ef11d3204dc94e415d879e011c08085730b7e06dc90d929f1e5a138c2ee8ac7023a1acc07ac375215d03a6532899900f62c0205fc01700f2011c02a8101005202fc0748df91baa37943b18dc481d302fc00b8079008e015408083cf05660fac014857301d2177407a81b702ba062c75c87631ecd062e2b9801700aa01e41f583cf0566011c08080bf005203a42ee80f5036e0574220813d06b206dc94f928909c613c42738411158e1a3c2378811101a40143e190750fee0bdc179936707ea099401180251d763504164415d88820f3c7948a99253e0fd427187f3158e432c347801f08de04ac0ae40f59de216fc77985571d320fbc09b82c50fe6057c1ab40e983aa0e9407481b7160a0f5403d8a6905ea333a074cef525663bca05fc01700f201541e782b3088200a405f8df71bca04f494e40bf80f201541e782b308c2118c00b8047020211041f58573017e17746149057158e1a3c07480f5036e0f1207acef11de604f421b40e98d1e3ca40c5880e817f01e402a83cf0566118c00b8047020200a42b981d5074a02fc07481b706b210c4582899d166a177c422807b04ce326c5348b2105c62ca2074cef509da074205fc2531e5901e60148055031a03a403c83cf24320aac01d81ff03aa498c68f845b00161104023857301ea016c28d85192462187c0ef837909a20eac99f84b10852214c43382970b86088c63b807b04d60b0405f89d90b3a4c44667929c83bf177c10840e5934a2c34598807b14e20b8c16f82e7164a2ce45ae82ad01c9061e42e93db05a503d61de8e1080f3011c0c38055079e486401d81ff1a3e0f8c01484f7075600fc99f88fd09be101407080f508ca214c433860500f2170c9054013879e486423084631a3e0f8c2b990850bba144c82b8213259e2b1c3af82d303be14241e7921903be177c2b9859d0d66004a084c14302110576147815d08ca12e43598403234107de1e7801f046903a60fb802900aa0f3c90c8187007607fc074805b0b86219c258835e821b0de40ea807b047e06dc0de83f9021a044c1ae930a847f0de41ba8a6681d307dc2ef818d00aa007c01483cf2432061c01d81ff03aa0f8c2b984f7099a08d40ae85ab00f607442768ccf14d606dc611800f021a03a4089423580760f8c8b988530136137c16541f780aa0f3c90c8187007607dc0ffc3e30a261d7c1ce8685095d07de02a801f030e06341e7921908820f8c02380290ae607fc931800b169a084411181f701da333a111c5a7209a35520fbc37903aa088c0db8c23037a0fe4086811306ba07dc03d930a844729c403d89a4842301541e7921907c600a42b986e10912146419986b3158e18d4394849f06bd07fe01d83cf24320f8c2b984f702320f220e9c01f02864222084cd1f00760f8c08481d2830f061c2718d4a830f01541e79219030e177c23183e303fe084417c8ce2842300ec0ef810988c2118c22f84b9003e484c0849231130507fe02a83cf2432061c68f80290bba011c0e9418787c615cc6148055079e48642308463008e00a40c385a71aaa415c31d81d389f202520c3c055079e4864023857303be061c2ce80130c7a0c6a009c3e31852118c3648095108a1464270881f0baa004c00481210122020a0c3c055079e48641f185731852011c0148ac7030e074a0efc07b023e214a0e9c4f9012a190c320914083a34a7c3d4800e831b011c08080548317103418d40af86a24b7a047c8370469015600b808f00aa34dc057825900aa023c00b8e5f002e47d47ad40af811e015400b8e5f002e483c7af4055815e023c0c58ca1194a00a46d983e30a2642140fe803b13e601541ce8e411cda10740db90f108261f643e887db253e1e7c7fe874f09e2139c0f081df076215c40db93670436012c0008023004a0a9419683ff1fbd062e057908503fa023c01489f300aa1b8c03987590eaa1e7c3ea909921e2) (ReplayFast.packedGroup 6 0x2d41bc806b0dea0dd442583cb0016048436983df011e3a6c1cb812f02be1fac1ab881682433c143b18eca816b1bd40e940898052033c1e5806d0dea002c09086d3026e0574425837906ea023c0448e40811f1bd460386f123a631ac04740898dea0dd41bc84590112002c05a415d81121d6a09bc06d019e00a4090856d07be1b4c0ae81871d35048600581211ce902d66008c6b20a202d2090c00b1e0a048476583630dea01cc3ab8779033a063c4254121a67241249a04029819e0ee403680cf0242212c1ae83cb001600a409b81d9827201dc3ab8779031f42847ed4137a4f20c5a014c00b0242212c09b802d06ba33540c781d9005238bc0eed4350ed63442014c02900ed07660ac815f1d6e067e3f08852831f0484005884b026e1b4c1e586f50112002c0cf413786ba39d409c80710eae1de47ed815902be41c2090c6f50016048436984cf026d0576225815f085d04de0f5818e824307ac0ae40cf8dea133406781d1103201b4067884b06ba0484736813900ba380c03889cf0ead0486090813d0d2e14c2090c00b1f0a39d4221813d0d2e4d72067c9d500da1bd426681dd0016033c369813706c63bf40ec8e40819f002c7c28f050886275473a813b26be4b0434787570ef24ce486793651d96056407c8145016640c4067812105f635520eec6f5099a01b400581eb031e1b4c7c281dd13aa39d20eec4430da604ec55c92c126ba1d5c37c8779028a05fc0af8eca831f1bd409b8c4306a641449ef8677031e09220ecc5fb11b5067e0fd8bb0812b07ac5d6406d80da025410b86f5033e06e626781b883ab347c6a741b9837207420cfc06d012a085c0b8c6f5099a27540e8416184060d048a540dd98d61bac3428278812b01b41eb80dd07ea1fe441e80950da6111204ac3f50fe6458410b83630dea002c03984cf0dea04dc0e88bfb0da21b0c3ad80951c720ae40af837b06862bda08bc4cb04f10376036821707ae1bd400584cd06c60fd40e880dd17f61fcc369916100e639fc93b8bad05f64f040ee8be680db1bd40058bb502c205c40cf811700164b24959806d1e39074e26781b8833f002c72583d7002a0fcc0d28e3e82e305841dc8bb502c2067c37a800b022f1b4c26780dd8dea05c2036c6f5008e002c68980dd06f20f2c00a8ef907ca133c37a83750b7e278c03d806d05423a9206ec3cb022e1b0c0aa81ef0782037415385a4833f002c3d4819f09c6396c0c594771c7106e61e581d882c32ed437a800b099a06e40e8816113aa392a0e8c37906ea2fea0dcc6f502c20f5c21d80a513fd06961f2803b0da60f5c3f8818d0b721fa40fe850310ce12741ce419fa8d2335a0cec4cf0eb506660f5809682c31b4c62181370de2474c375905127be0a34145832b06a22f9c30a861318822f0457b825705c2219c219852506c205840af8c35187a4f8432781992389065e1238e32811f414413e833b011d04763698201023906361f2803b07be1b4c3fc87f10b7220f43f4850321f20e741d8819c830f15b410091e70ce105c609b8c4306a641442d6867682bb002c6ba8096823b15b408e8fec826f310c6878bfa823b20fc2db4107820e09e208cc6f10dd609f430286648207347c90240f5878e040a04bc09701e904361f481a482130f2c25d40e9850e03a2080c5e70419014e0298a0e81eb054c1b440e98522067a072c27b02ad037e6088bf50df63052047c35b011d03261a190c2812b30fc04a8c40817f1ccc138872a812b1bdc621408f97ba2f3c1728c04807f0eac007c03f001d01565d78b6905ca2dda01ec6271432311437c8bfc80570d441a685d680531d5c3bc8fda802f310c61f86fb17f5004e3bd908c801f068401e9014801701544ea8017001e002c69c8d3700aa004c0b8800b002e003c0148df51ebe06f442580131a6e01541e7802b0566040475b82330475004e02a89d50016212c00780171eb6004c75b813700aa0f3c14d82b28027002c00b800f00aa34dc1e782b307d6004c2ee8d390ae6118c2309057030e2b1c23193b10636424c31e91b701224c8c04a4013817e002c00b800f1eb6002c4258017001e00a46fa8f5f037a34dc02a83cf056604040ea80131d6e08cc09b808e802700a40058017001e34dc02a810103aa3bbc1e782b307d6212c6fa8f5f037a04f41ac83cf0ae6074c9d8814314ce29ac1bc80df0e3e1c4c2de9316801f01541e7857307c6486400782a908aa004c2ee85130ebe414c06481f2802701544ea8055079e48642b9800f1fc608cc005884b0052004c17681d501ca182c30d8d6519ba13f427682c516590396007805502a20f3c90c85731fc608cc005884b0052004c17681d501ca0eac68f83e3079e15cc9bd8b2922be0b9c5a540e5875629a2009c217029e0472007c05513aa015400783cf2432004c01d81fe80270f3c90c845f08c2004c064c289170d003e014800b001e015463981010a15003e02a89d5001d023e16280e8811b266403d8a64801f002c007808f00520bb40ea808d03be0dd41bc83ab16690236005808d00aa086400f800f011e0f3c90c8233007600a407281f702320432047c0c924363592046c055079e4864014801f02124ec40a1808c801f015410b814f0201002e0058055070201544ea808f00160aa40148017001e336c7a88dfa801f015400583b9001e0f5c7a88055079e)))) (q (q (q (ReplayFast.packedGroup 6 0x306c10483e50076347c00f8189056a015a08fc25925f5021e00a80a504aa029404387ed1f51021e0528c1b041207f41f2803b132e214c0c280151a7a0a0c0b29171050e0f3c0f68087023e09e40ec83ed00b507660ec8371099a26ca143cf9f063e0fd2141c0a503b7007c0c44185802a02940c2828303b61fb47bc9427048e3afa141c0a5030a05ac052803b28b61fb42f1908a830b029400a818504ab1fb47b54185814a05ac0c241d98bd63cca0c2c0a50076516c3f68fa91da60a0c57c4013809e053c0c28255273a0764a078037004200140068e5102b202948b9820f050e179404281f503d20aec0b391711f82093c1a98aa7055a004a15dc5e51a0a093c0d784ef09a509560ec939d1ca200547b382550ad2059c75c879707e90766a078037000a00347288159273a0054052816d02d209540dc82bb1d7a15a40b581d91e590aee8b9820f0bca07d414b8fc1049e2a9c156821d06a6004e99e8012855315a40ec401381a2035c095840d002605fa143c57d06090956a078037014a45cc107939d1a7a0a5c14381cd0bca08747944185809e02940b5804f030a0054052814f070a075412a82a900760f9460d805704120ad601d801f028602cc159ca4d06160ff2154c0150af23dd212ac015086a007c0c48f7518063cc20c4c03b07ca214c04d80f304aa0b2a0c2c04f014a06140b580a50312076e3ae880683130e140ed8434830b013c052816b070a0ed2027c189009e320c00590f7030a41f41eb8f9e830b43dc00580151ed6083c4338169212e07ca027c1890016013c1548185056634b474242b383721a420c2c185002a002c73183d708860fd43f992871ccd06161f5803b0a2606141ce42a9801639e450187a8809f0054107800b0552013c733886702d21402027c2a9009e005415981b91cc90ace154804f041e219c02d800b07a20eac99f84a70962463c155c5bb181d013e0bb8015009d05de1f5820f007605dc43342a9802a0fac107800b1cfa398401d886702ee06e473d4189831247d49dd82a919d241f2154c0151eda0e340fe886702b205a481d826c852b42440394189852a0624152d305054a07ee0fd908a854b472c97d41899cfe39f47ab8e7b0bd639fc1ec83ef01fe1fcc3fa87890fa641d41c4804b09c6062400a8e61007639fc1548e8109a200a45d681eb19a60a92154c0151cc239fc07b82a501c613240638bad14a62f5411c8fbd27a24752071c03b02d2334c071886723da1692152ce531a2238c214fc3f51d0d0a5687b89ef1cfe0a5414dc3ad239607ec94e4295a1ee10ea132c05b0756099499f429184c613ea144cffd1fae0c020ffc1ff1b790a1e8fd8f6883ef112c0fb428387b202ec68842758ba60594216901b080209d412d427182b209b20f9c1f300e109b607f944684cb0f2c1f2845304f215d42e588670922095a131c3e500760a9c2138f0d267d08fe11f872e83ef057c09781f684bb0a44a0c425987b243b212bc453084e129c14e82538d7a121a0c8c1bb032108fe8e993f50d720c9211dc3af03b108d60cd8e9e83b3111c0ec41a5834a0fda111c01f2126068c1fe421580024af20d4c01f10ce424c1a381a88427392c0d28e4484233eec1ce41a9a2b60f9401d8d1f042a09fc0d4839d01de0afa0d1c1a3252d08366d78dab258a36ea101c0151bfd07fe4f78dba81f31a2407c410785a61a2408341fb825604c485a8e3883ef03fc0bd87750eee1d945b541f38eaa1d5c83a877901fe453c683817a83b3076414141df88be09b20ecc2c5045105de2f2851302ee174a07cc68b04f101ee5af8a9100f62702033c02f062603e403340c387d200bc1e780a32502443c45e82152222455c0d180c281c7117c07141d3802a39820e8cffd18b506e62748d4a832f3d5c723418fa5f63c2a0b9c0151c7d05c61f5803b0a26219c1ce85d306a24ada0b0c3e3280d05761d28c18826f1014203812682434b0409d883481b303bc78d80d8823304fc8e0817281f322bc86e40db81f2036a067c419082e0baa064c01b073e028c424409582764782044c6d30dea310c6879051023219da036c0890dea00a40dc8029011205c2014c0890052002c0368f8d1dfe0d8c78a406d81121bd403684cf03a101b604a815d00d902d609c9346812b002c0148089012a0fdc3f987f922c21e7c0398e450402505204ac0151e2e3a1c76d8f75025a4d048bc87590eae0f4c3cf87790076141a036c0890dea1334014806d03a20fdc4ff87f3015645840a280b325464c040398e450a0a0dec10180c880db02240058029012a0f6403681971cf1025637a84cd1e2e3e8428293a313fe0e647ba83e5007634140b080a0811f16348f7408981120ee40448029011e39bc05a8a9906ba0764014808f1cde02d454c813900e21d447eb87591ffa002c7c68ec50602056401680951eb902d6014808f1ac20664044408f811200a437a800b011e067454c835d016a50c4a3b40b595320764743408f8052002c0478a9906ba02d40678139025e38ca067c3d915320d749a3805d1b6e0fbc3fd877b21bd02d67438edb268200543ab8f750ef23f6c0ac8095a8ea219a047c00b005202240f5808f005a025c68f8d42811f07ac6cb809681131bd4266802901122a641ae8bfb13fe08e45d640898dea133404a406da68e04ec4c440298dea01b406780290112) (ReplayFast.packedGroup 6 0x1b0c0eb81ef094a1d6c6f08007000a3d5c09180151bba024c51b8dd5267e02a426e40df8022004c05a80bb00d6370205dc15b0176275400940bb82b600442df80b5002631a40a780e70672062c6ed40b582b600446ec801100164c146f0401382b600446d6801100164eec6f040118026056c05a80130016037c04380110796005405d811307e24be499587f9081a138c3fe82410b7e03ec7798ef90da60dd40fb86ff036a3a6207dc013001602ec06f811300da17dc05e8011016a021c97c840d003e209205dc0b50026002c06f808700220f2c0a7801f205a275412d85bf01f602ec2f489e081f70054779818b1d3102ee68f80e711ca479205ac0130016037c0438015016a41f471f40b58026037c00880ab01f6306c0fe800b010e044c05a907d1c9502d6005808725ae02ec97c87f3042610348b09341016a3a7c25285be81f7306c01d83e51a3e037c00580110026053c35b80eb22b6026a075c3cb08b2051c08b8d6881bf004406f8339002600540a780eb19f2039a075c01101be0ce40a78d1f01cf054418c92c881bf004c0558011001600540a787c1009e38fc3798e98809f114c1e583e904f215d468f885300763eec248825707390046009815b0022004c00580df1e1e0f6402783ef0fe61f4c1c3840d002a3bc401d83e51e12007c4ea85bf03ee3a74075914107fa0ac491882d52069013e00980df002227542df80151de2002c78783d928163a74097856d058a08541f787f30eca1e24027811481bf004400989d50b7e011609e908a8023004c00880451c8639140ad83f500161fc42fd8e4a808b004c0088045176a3c22022c0df010e4b0a008c01301560044721815b0026002c02240119906037c78783d9257a0fbc01087f328b64584008807081bf002c0ad408787b20f5c78b40659c8601169828e4a805304fc845401380264ae40144043879a11640a5927f08921232014c013029e010c00583cb008a00540328815010e0fbc3f987f90fe245843e9883d0ffa1fa41c38389081a138c0148071268204ac09c947d23e23aa2014c015001620547318e691cd61b4c01487eb0bd638b473284a51c9e0d743808529269d021e0058815002a17b483e8e631cd21ea41fa856d09c61fc43ca94771c590196022806520fa0f6400583d7075e0a5482f81fd081a219c031815915c63b6a032c3e5008a0f2c00591cb00ca039c06e932b099e0eac04388fd181e090c122851f1682304406f852f1d1d039e02280650bda002c8e583ab11fa4cfc1f787f30fa60e24271876123ca067c1f680f3051651dc0b740658016472c2f5802900ca3a2474a83ef0f5215b43f884e30f2a51dc71d40658016472c35b83ef0fe61fec3e9877b070e0e2420684e3044e1d8466c812b040a067a022c04500ca039c0058015277634cc7bb40e780ca01141e583e908a609e43e080e70b12162c68190a881cf002c27d801500e641f43ac83d91ffa3cc4a3f8ec080cb011400a800b1cd201947ab8e6480cb005400580451cd20f641e583e908a609e42ba85eb074603fc1f787f30fea1f4c83a83890096138c0d7855d14922f4429240459a3e099413184fb008a347c1e583e908a609e42ba8565076e12445ca861f245e04ac14a81fd04e2219a022c00b1a3e0f2c1f4845304f215d42b283b70926119c3e0849113962e5430f8621245e04ac0228e5b1c5603fc1fb83d90fe61fec92e87890ef650e4088817a808b011471c8e9501fe0b141ae81e51bbe060a022c3d907de1fcc3c487d3070e0e24273942b1a2250e43d78c8f0cf20fec22840438086005402280651ee62ed47334065802a43dc2bc8e62808b004c02180e7008a01945da8d331f59019602280d304b241f2022ce850f522854742846701a63a443d484e707ea1fcc3e983870c621fec3bd87f520ea1fc43f483d7197e32ec07f80450096103c01280230376019430087710f66058c36b817b03021fac1aa814081cf039c069857921ee06e474140e793de43dc2bc8e8681a700ec10793910bca05842898867214609d40b840bb831a0fd2027d15303cd010e00a80130f82013c0218e671d7e04b49dd81891ef1010e00a90f713de327464c8042809f004c3e083e9029e347c01d80bb02a6013c07393bb01a6083c0bb92112722219c02d85190a36069c134836d06be027625384b7084e02749db85d7047a0ca2069cda71dbe368c9a0812d0eaa41d48a7913104da009401181bb01a60e32073c7c11c6e039c748817700b6201474540e7997e0f642b680ff07de4af43f987f5004a008c3c487d30f5e41d41c38389089a012c20a84e703760b24a1c404f829e00ec68f83e921ee27bc027820f02ee4844433805b142a0df40ac851b034e0a641c487db0e9e1f5c3bc80ff229e0eac0dc8181004a008c5df8cb7196646d2027ccc71986010e801804f14221f643e880fb01fa010c0d98ffd01cd02ee3e0811f15f227c405d80730eb21d447fe93bb030a062610781f2830b3f5c76f934522a60c0205dce37058a03b474581771d220f6405d9438823f07e487b89ef023e05dc50a837d07562e3a08fc1cd1cb5021e1d584cf13d5013e277900321ea46943ec929f032a008c7fe81908027013c00a8013010e002c9ce8f6b023e34b47b9411f9ca200549ce800b02d24b6475f40878026013c0a78819010e061408f4057814a)) (q (ReplayFast.packedGroup 6 0xa6008817280270d5c3ba401180ba001a007c5cb04f1001e022800700524e5400a8011001e004c060404fa02a05841d54045842e004c0ad4011802625e40084013801601140098203009e275402f404f809e015c035805f8026005402293bb1b61015e0098015008a3714014801523ba3792027c013002a0114a178df68027013c4ea83e5009e0f3c02f82a100ae01140058df11c2a04f4009405f8016011402b8df10052321c02780471ba2017c3b1809d1c39017e02b800b008a37c404c8e1480af013c4ea886b0051013e0058045009e44846de404f90d6003a022c05f13aa015c02f804f0022011400a800b1e62353c0238093013a2052049c3f10ff21e7c863405f809e0044890800b002a21ac7344045809e004402f89d5002a002c4358f6d008a3cc202fc015009e4484730800b260a39a2027c09313aa013c049803b07ca015c02f91210022085c0058e870156306c1fa87f30fa60e1c8ad840d094a026a027c05f01261b0c1f283cb0022085c023845304f2013c0aa89dd19b1013e005804e8127025c02f801102a235dc1fb840d0fe61fd43bf9075012502760738338809f02ac0274097a242015c0058e5b00be004410b81b7253e138c2768e8d03e21cdc08d8e94812706dc06d804a80bf4484005805700be024c4ea8e7e8127017c02b912100164bec4ea829a80bf002c02b805f1e8e448473f801101fe024c1d683af19d2025ca058ed4812f1b04162897b0ee9024e07f8359042e011c00583ef0ff61dec36081811daa0564a0581a880bf015c97d83d700be011454c405f80160044890805f2816422c09e81311d65017e10b80ab1cb6214c09e815921fa1de40fd87f7053d015e4358010801f00a40038011001e015c02f80931b6e0f5c6dd80df03fe112c6d580d3049636e2049c05f21ee2ed470d405f80be36dc0058dbd18c207ac0d28dbf0bda025a02fc6c303d6002c68187f307ea4b5c70e4057801e00a4003801100ae017c07d8db480bf00440038029001e015c64180b480af132402b8db5082636dc0058dbd03d6069402f89e91b7e1a3c095836f0bda08fa02bc00b0126383c70a81a500ad024e961813b07b2004a02bce0f1c2e1abc3d4400f8052001c008814f012602a402b83e11a3e00ec9c89263041e3f2c0bb83ab267e4dec007836d02a609a404e405783fe43dc02b87f322c201c49a087c1046d02a668f829104c9024e008802901260f4405483e1000e00ec1078fcb02ee0eac02d933f0962109c25082ab04f102a605a938503fe307c8454093a70a024c60f8db5026236aa049c00b00264c149a38db480f3179484340298052024c035807881270054008809300160304049800b00f200a400380110176002c01d820f06e602a46dd8db70ad2034c6dc84e9105d034e107803b06e6034a054c00b0272044a049c0150022024c6728db1139a3792049c011012637c40718029015201e2049c011005201e404980a903fe03f487b8e2281fb04e403891610fe627bc25a40a9879649e2049c0790f8200a203cc00700524ae400a8007002201e400580a9012637146fc8de519b6071c6fe4093801602ec00580931b56122c6db8dbb08961da42b483d70765024e107886702b2002c04940a98016005405480c19b6243dc6fe40a9841e002c433817702b202ec0498dab1b7236ec162856909d225bc2bf409381fa01c487b87590ea20a246e74079802201e40498dc31b5e08b454c4093812636f46e88e1d01fa0442049c3d907de1fcc049916101fa01c2049cdab031636da03cc0150052001c008814f012637946f889ef00f22be2049c0150052001c008814f012633944e68db0812701e40ff80fd00e245843f990f700ad01e601d8d1f07d2114c1e5826504f2098c2f5857509222e54509829d033e163412b933f073a14fc28b864704d6495202bd2d71c4500a60038011029e024c0148079002a015c6fb40798052024c0038011002a01e40058c5f273a39446fe81690ad2336c62a8df880f300a404980070022053c00a8c5f00f2015c6ff85811bf9015e052803b28b6015a014c011005236d4060800b015103066da93bb1c2900a60498007002200a400a820f018236bc6f292c100762a3c1b98a988183083c0058015018236c401d837301f736dc1eb80fa818304f4107800b25821d5c8b090050fe6044c005801502d2219ca258dfc8053004406080291be2038e4f78af88053004401481fe818300440608daf28b2422a060c093000e004406080e308f6472c6db84430f4d038e09e911c818304f400a8169223a11ec6d883d908e2038c1f784e308fd024e00380110182024c00a8df71b9237a416280a510a6306c16889df045626b2049c0c10022001c00a80a518be1fb4049939d1bfa0aa46e24093812637442c08dce8127024c1548e228127111c1ec8092822300c403840c18022045c00580b50022045c005811101821b6c6d540c1818236bc106823b1b75030603890f725861d640608af8822f044408b8de91b9236d46778e14822f045c9828dd0822f045c6de8df100e20b1496181d10eb1045e1ec8246822743dc0388a8f1c3504461918de9025e372207ec133046d03ee22180dfa44e36ea05dcc851b5d02d66da80a9a1ee384a049c2c50ada23ca009d08b1c29001e0ad8011002602d406f80bb1b82052c22c800b13ca) (ReplayFast.packedGroup 6 0x29402e816b03aa019ca058143074613242d94067814a05ac0ea823d005a019a059c0a507ca03a44298d1f0076085c0a7816b003e075407280b322e2050c15940e590320392086c1f701fa111c16290fb1a21039609e84bf25b203f2061c0a913de0642051c1bb13de071a04dc035013601748fa81c7037203fc061815108860f7c2b680a281870434209910481471ec4878409d838e00b404b409580ba025204dd1f5036a090c9504095823e00b404d4059827e00b404e4035806a025402c818902b6028c08d89d5079e030c0ea93b102aa078c06f40598312017c02c811a812b06240c1820d00e500d60ad8095031600d44ea80290276104c09a80c7270a044c1ef856d2569025601a89d5012a071c20991af1fd9025609d8095082604d411d80fb270a04fa01ac03502b5019e0d881f6806b47d401a8029079e062c0ea80670146030c9d8811303ba031a033c035008e075409e80ff08264a74400927d088e1074089810d018d00d60ea835903be007401a83cf014631b406188bd0992019c4f140358826077c01781d506b204f48fa81c70ada486c00d8035012e0f740cd928d256a06d42208151016609ec0b4812903460dca01ac3e5002a0074017829303aa04f41cf803511fa210c28b8157058e07c491880e514f5055e433810324aa03cc0ab84c91a0a2a920efc1d503be09a408f41dfa3ea075413481b903be026c1ee841303aa04f42b68229256a088ea05814083bf00ec1e782690ada080411493b103be02441114229827a034c10c8229252109a69d5877321e108363ac8ffd023608041064237846e034a132c0df09de0992133d47f258909961628812849715a41254263a76e4432119c44f046609e211bc0df02221a6c11b42618d2a1a6c0b1425b8c1231f212ccb53204e30fa12bc45904f1095622c82790922018a068c45901662eac068424b8d2a3c820d8c2a901f5048e091812904c206c2123c1391509077e0a1822d13aa0f3c0ea813d1526132496384ab03bd034686e826701a1077e4ea81de848704c409d81b4848351942488c66847f1da4a1a423d83220aa4064423ba382470a044c5af011108de27581bd0f09019e18880668187492c061413382660c0206ad01f01a908d6249806c845b275403540e984fe03a2115c46126b5014e2ca805281ab4104a0480d484370d6410d4007800e0c5210cc0072279085600382188427001c66a420d800e35c2102c0072269080e003913e83ff001c89c41fb800e35b20fbc0071f2d07ce0038f9283cf001c63a41d9800e35ba0ebc0071ab50756003884a83a7001c65141d1800e32820e3c0071ce9070e0038ca48377001c73941b9800e36ca0dac0071c5d06ce0038e768353001c6ba41a7800e35820d2c0071f21065e0038e088323001c7b0418f800e3e2a0c6c0071f31062e0038f048313001c77e4185800e34020c1c0071cd905ce0038f8282e3001c7c04163800e3e1a0aac0071efd05460038e6e8297001c7c74141800e381209fc0071f19047e0038e0a8237001c7c24117800e3e6a089c0071dfd04460038ec681fb001c76440fb800e3b2a071c0071d89037e0038ec281b7001c76640d3800e371a064c0071d6d031e0038e9a8183001c78040bb800e381a05ac0071f1102a60038f62813b001c7ae409b800e37d204cc0071ebd025e0038e5e8127001c7ad4087800e3bba034c0071a7101960038f6480bf001c7014057800e3832023c0071bad00a60038e408037001c7384015800e329a008c3e108a609e2003d1210022006c02b80930016001c00a80c9054a39fa00ac015000e0174008801b0126002c73480c30fca025a008d12100360054049800b03aa001c0178057008e00a41cf80c911fa4cfc28b841d10864d5c71c80112396436474340118036024c005800700ae00a40648047002200541cf933f03aa23f428b802f10864d5c71c850f07ca0f2c22983b70852109c92a82790c3e2bbc4338491245e0d1c1a089cb02a60cf40348e5a8053006c00a80930016001c8858e688023024c1e5801b00ae011c005800700520044689802f002a41f40438ef907a6114c1cf88fd267e09e428b8427241a1af40758843245e3a9492a815310ce51d42df40298036024c005800700ba026a00dd3bb00ae024c005800700ba00a402f801b079e028c63680c31e92019c2648065018e278c2f4833c80cb024c003801b01463d2402e85bf00ae032400580c3079e22f409593b100ca3bc49508e9880cb0d3c952823480bf00a400383d900ca0fcc3fc883d00ae017c97d81d280cb001c02e809300160192014c007221600a202fc39f00bd00a61ec873f000e017404c802f07b2015c0238c951c8a00a41cf83e5006a23f420e851710864d5c1f7876f1c510266435809307d20f2c22982790aea0edc003805d00ae011c64a8029073e00d4213829d245e1f0424881531c52272c1bc85bf05ae0dd4034c2c517b1015e049800b013201a402b91211d19015e04c80690126002c00383cf117a04ac02b908b1f49021e049800b010e41f2034d1210132486c003805d0126002c725801b079e028c45e80c31e923c5c2df830d00d1026e8858e4a813321ac1ec801101323d5c0c7409987b2015c83e8011032d025e00a809300164bec7b640938f3a001a02fc5b511f9015e8858006808b0fac0b481c30979))) (q (q (ReplayFast.packedGroup 6 0xe4045836a80fb0a04146816500f902de0b280b6819b45c403e40c581da069205dc069005a0bc40d440ad80d200b40d440a78d2e1a4c57c4057861247b2022c7c1015a029c3e080ad006e00ec22f8035008a432430c860902d2083c728800b001a20ac095803900ae14841a584d10cc603140d9917b0035015e3e080350bca02b401b803b08be0114864861502d2083c728800b001a20ac095812901760b340ea80c50376015c0c140c5a1ee41742098172817705a422f812907d2429c0bc81c502460b4a056c373041e00d2053c05d00760e8a04ac35d222d024e07c82d8811b0a3c7ff407b96da0c840ea4075867e0bf4083406b82da348a028c051029e01cc005806b01be40b405281850316031c0738d1106721e3411f811280a301ac039800b00a201d404980fa80eb01ac028804106b2085c03982db025e0b1403d8585108206dc046807480f701ac162835900f602b4985407b80d604bc028804106b2085c039800b05b60f3c11982d1169a0d1c1f4883700f6080409f81b702be2b5203acb0110822c0a039c00b045a00d2035c9d503a9017e01d821080af04f425f404782e60984132402f80ae011c0a1802f003a0a4c00c840d00ba00d48858419082e005401481c70f3a0f2c906833502a23fb40c3878b03661e043ea8fe900364e841134057808e0064206905e808f01440ea805f008e065c02b846d01c9015e0ad804780a207544ea805f079601440ea86c300ae41e4069806b008e06e4096800b23c2047a02bc06b008e002c08f8057037e02ea02bc05103aa01ac03a805f0796079c05380570282124419a4057808e002c08f8fed030e3ff402b87590c1e07bc03981b880eb1034271805103aa275480881b880d7017c1e5800b03ce029c02881d503d602541f2806b081a4e5412082550372138c069812d071501ae0f3805103aa017c03580570bda0662035c05f079601440ea86c320f2034c005809507ca07ac08f86f5272a054c16e81b90282037409685d880d3347c034405180a2055402f405180d6442c017805d00320b6c00e8419082e0a4c3ce83cb00ea0d640628015241a0cd40a880510256081412b90b907ca49a404b841f019a11e426780d103e22e0a068c3cb01a21c9c08481930b5503365d280d117f1014600c879d00ba0f2c20b8419005e00741498015241a0cd40a882db00a20f9413c825708ea11cc0da8aa502be03346828a5c80a300643ce83cb082e1064017801d05260054906833502a2017416d809727f2107c3c3805103e22a02062c019081a0312008c3cb005e0a4c1f28d1f2716004414e850f138901d602e8019081a0314014406b8266065c03581b9027247641618ead043101ae0998cff0266065c2b4806b01a6086409781e51ffa1d6403a92b9037101ae099819705b6051c035848f037207e45b084ef048d04ce0f380a700160f2c0998157012a05ae1f2825482af011c099800b023e08042b6822d052a06e2099c00b023e0f2c0f380a701a604bc099804703c63fb40a08ffd07d2114c3ac827901ce01c40dc4133801602541f280d307960b6c10c8233026606e40f680a5135904ce0058cef023d047686d92fe81273fb410090130f36024a056c2af16dd00660a1801880a3051c0da401982ae017401a80190052062c3ce856d00a2044c05684a5018e04b49329154815b017400c80510226062c2b6815700521e7401a81d5027201dc3a892650159014601a805d00321e740ab8029005e0fa402881d5027201dc3ac87511ffa3f5c05080ad80c6031a050d35921e604ca028c03508a61e741e5838e803302b40288035005e00641f4845304e6045c3ce807306c60f2c3ac875704f23ff43bc856503c207f4050837302b203ec096817e803302b40ab805d099e00641ba837903e22e1200cc79d00a200d42528018815b1e7401a806300a200d43ce89cb003309cc00c813e80a300d40ab879d038e080402e8fed20261e6c0288151139602b2028c1571fda1e2c3c08fe900361e741e5801503a60f7c08e81b30d6e17a4334816b036a078c028416b80c61e72056c0ad0441055e8858155806a050e005879c826b1aec83c85fd02dd019e1f4845304f24b4426284c70b9a019c37640ad80520d8c0d9405182a6075200cc00b003204b407d805d04e6031a00cc00b003203ec02e91e1018d006600580510ad60f4c1ef8815015a00ec00e8019241e07cc1cf81ce823703ec01680c881ef27bc09f405f81be065c02f80e5a1ee06e202fc0df032e017c277819702b64e540ea869b0ad2160c41688332026401413393710446034a04fd17307d2083c2f3834b27222a9c04f8ae709b6093c92a81cb0a41037e0058034818b04e482e409b89de20c49494093836e086a033c45d0d0609e2028c15f00e21d443ab87e90ef2126492b905c806b00d40338051014a05ac00f81d5044a07340b9405182360144016809280a3060c08d809b13de05cc02e805f01fe046c06281d503d64e14264856d00ba017c1f281d7052a34cc0fe817114422e3443385eb066e014412440c580ba017c09c80710eb21d5c7fe87790ada07840fe89d08137046c06f805d00be060c87b817301fe04b4038921f0eaa138c83a9131035e026c0ea81eb01ee13445418a21018a072204dc0df19de060a033c03500ce026a059c1f7005a0642033c0b31032) (ReplayFast.packedGroup 6 0x83c00580330012017401d837300aa13340a283ab00af43dc0458aaa80ab012c0a6820f00760dcc026c009099e002c019805d01aa0eac87b81a522f60632025c033001200d40a68045009617c402180d3099e02240f9865b01aa30fa025c035008a00240ce4033809a00cc02585eb005e011402c919f0185012e0268033005e011402c919f009500b6004802d022d005e514801708fa0232021c0090162045a01cc231048a306a019c03b07ca013405680390012085c0a7802f008a133c0218055017a4cfc1ce85350a1e145c29f80d10de2015c03080eb014643dc0a3841708324d5c0c6861f145203fc15b803280c302b410b814f090a12040674057808a002426780ad042e053c115826328ee03da02ac03900120114267804d015a085c0a780ef00ae17ac238816502ce10b48e68fc10c12185430c80750d8e015426b830309fe072202bc04501de002426783e5009a02b401c8217029e018c105806500ea01f42168fc100ae024403f8061026e015417f825080ff051c01c405788b2015c094407d88b2059405b805780ae1b3a032c0ef08b247340b280b70d9e0534241810680c7011407783e5009a02b401c8217029e01f4433842d239a059c7e080650a2e040c031807f00e9018e031803880ff185430480090d8e01549aa4065809a02b410b814f07ca01f443381671f821864304803908b2019403a82ef09fd01d60048045099e4cda032c6090072002402284cf009a02b410b814f0ab6199c15c8249266e186404780558c2a1824363908109ad0136004820f0bca013401d851310ce058480d85d2809b00e475680750bca083c004803908b201140268055005e0bfc267801700c901d62f2820f07d6002401c8459008a013402a85d70af60eec2e981f50016085c0a786330a82440436380b9029a135c6259081049101563d580af1ab90136022820f0bca0fac01c800900ea01fc026804507d600e400480550e7a263c13e923d020e3ab203fc045001200bc032c14b233e0192026c045041e17940fa83eb0072002410b814f009a01fc12b857b0ab2174c28a8085067e0b4c1b680cc810b3ab401c407f808a083c2f283eb0072002403ac3bb0bae1eac75640558012133a026c5e50012133c33b4039808a00d402680390012133410b814f07d6002c10785e503ea01f407a80750ba6175c28a83bb00fe09f41b682ad00aa1b2c0ea81072662087a03fc009042e053c8b8829706ce0cfc6c4812480ab002413e836d055a1b2c0ea810700a901d610b814f041e17940fa800b001215643d581ab017e0db415681d500ea08e402a4075841e17940fa81f90815013601c8009042e053c03980a5006a0fac10785e503ea503c042917300fa12a407a800d000a07a49be914903aa01d43d5804d00fe049a03ac3eb099a175c1dd808300ea087a016c02d00c9034610b814f04fa082c08140bf8d06085c0a783eb230e1b9c28a80cc816327bc0c6404b8012019411a80c2807300242668217029e017401a83eb041e17940fa807d0072012c9748a52809703fc0174039842e053c01a85e5041e07d41f5807d00160024266805d005e00e40b1814b088603fc004800b031a085c0a785e5041e07d41f5807d0a4e017461f8a531f7a0414158807917aa02940588119036500e633b801704b64b7c33d842d1f7a1b1431e8a4a8013011402580350992179c01c8009001607e45d640098012012c01a83eb041e011410b814f0bce07d403e836f05b616bc26486f517f62f04198805d042e02fc10387930f8e05d413b8a530532041205fc05d032a2d4c261817514a500260048045009600d42f384c915ed0026017804b0072056400480dd006a002c06c408b827605ca004c0090d6a1aac0b38217029e012c01a85e7041e07d41f5807d1f8250fc0688307063a02e421c400982ce0dbc10b814f009600d42f3820f03ea0fac03e8045099202fc39786dd01f201e47e0943f0116012c01a85e7041e07d410b814f07d601f40b38fc10cc20a5c42f80090cbe034405c805d020a011401c80fb02c247342cc40fb82b200bc934822b081a417c0c18151087a025a07cc04b006a056401c800b005e036406ec1710242006a06ccd33010347ec0dd4039842e053c02580350bce083c0fa83eb00fa0114264805d014a503c9ce8e5122e600e4934816701020332025c04b01ba036407bc1d52172056407b92b9014503de01780ff0272511a06cc0dd009611640228217029e0dbc236814d0d76028c85c8ead17560b3c87b816525aa076405980e70bde036423440e7818a00ba06cc03b07ca3f0432f8661052e082428b8249073a06b4137800901b103762f680bb033217b405d8217029e0f2c0ea816b01b9039609c921f288e138c0ac819f0ec10376025802f01fe01440228059233e025c09c90a1288d012e1d38045005e03740a8804b233e025a025c05d008a0e9c10b814f0bce083c0fa83eb00fa037401780ff001606ec0e181d10b5e00ec433804f02b210b4304861909fe13bc80187d70fb61de43a78181229e012c1518025004646d45e140dd842e053c2f3820f03ea0fac03e800b08b2011402e802f21ee063c07f919f032242e40a38bab007605640279447239a04e40ea813501da428c0d240d381ee063a040cfc109860af40404043814a11b402140d18c3e440428691868073)) (q (ReplayFast.packedGroup 6 0x6e06f8012801b003400d800300430144009401b80260144009800d005e3fc43a3878900163fb40e340018002017a00bc0012245005600080aa802700040ad40098002031a003c001018100160008086800700a4000c001001600140568035042e053c001806f001200bc00980ff28be036c00381d5042602549b740138002002c00280ad006a085c0a78013000e0752009c005000601bc004820507d200bc03b87590ea21d547fe8fd720ea3bb4050400787960cd424882dc800b000401085eb001600d41e58217029e02b400383c710ae00142d140078002005400580350796001c13c83e50035001e000800b015a00d410b814f000a12440034005800200842f58015001600d400486c30d6e075411a8004800f000400580ad004217ac00a80350796121c267819903aa001c0178001001600d40018013002d003e1d5800e8043000c004802f004234cc0884021800e0052007c3e5267e23f460d885301c2003a002c00501b5006e0038016802b000400480e30016000c017813f034e00d467781d501da06642f580b4802703fc0724001800643dc000400d869200ba003c00312ea00ba000c001042e053c02e802f0006002407e81d9025a4d043aa875720ea1de48a79175225e00840c8818f000e07dc10781771f96484401f400183f6002407e8299005e000c096934101fe417490f87510eaa1d5c20784151fae41d43bc934d229e44bc0c8802100020094011818f000e07dc10781771f9606940ac84e505920452003c02f000603fc00480fd26821d5483a934d032204b4003886702b2511a003c1fd0ada473c0014005800600c49b74003801201740038003000a029400692b9272a075410a80130bce1794728826102b2009c11b82c506ba00ca006c0a5205a002407e80a502e604c4223939503aa003416283eb0bce4ab40c687bd014e522a002c007014600bc00185e50036001c0404003800e000c0528009000a076c01680050176029410b814f001200e405980fd07d63944a079173002a00dc14b824d005607a42b281d5058a450ca1a4039805a001401c8815002e33d467d4039805a001405d80a5042e053c004802f07d6083c728940f22e6005401b8297049a0d440f485d303aa140c01c83db17fe4da201ccc03019100b600280bb014a085c0a78009031e00b402c83eb1ca2503c8b98015006e0a5c12681e9039a0752016c0a501e100160028012802f002408d4013814a40b401a400d814a002405980fd10a604bc0ac810d205a05ca002c0a507d203a405d8217029e01ac35282970012083c728940f013e056400680050026075400b8079267a4524013802d007203f481680d702e6103434b86d5009100e605283e901d202ec10b814f00d61a9414b820f00260754004809f1ca20564a078017004e1a54002807922924cf4006856901ae103404d4033823a0bca016c12b04060f340414027831a07fc06d812f25fe1e34816876921de058a00bc0a507d203a405d8217029e01ac3528297041e004c0ea809f273a002402e802f06fa0e9481680470d96031434d84ef1839004e052805d043a07a479e4003802600bc04b8007037600240da80ff004e45d43a3874b0f12000c3bc92ff021e042c0bd4013800e028c10788670012017401780ff0026005c5ed84cf14a5005e0178007002e028a009c02f000e028c0098151002f05dc00b40138012001c051820f10ce124c00a8012802f020400d40158502491a009c05d000e028c107886700122f6c12e802f01fe00ec0dd8217029e013c079842d034218240808513208a0e5400d84e9148d001e10b8051002a053c00381b30026037c1e584950669004e02880070366002c01a81510bda00240da8015038e07740cc81d4800f002c028809d001206d40e3805d000e054402a83df0da617ac3f5881d107a4d3c281805a800f005c0ac800b00a200240da8015005e00d407f80070bd6066410981d5058a0d74009817c800f005c0b6800b0dea014404e83e5006a0f2c1db86ed066a15d4004809300ba00bc07f84530076005400d8007005a00e4029858700f6410401e90e1073a0fb47e38bd1037a287a016c05100161bd4003805d005e03fc01a83cb066a005c04e802d07da09fc5e8907314b500b60288007003600ec1f2802f073a129c0de8258802f1bd4005821700a202741f28015029e219c2388853033e082c1178055006a0f2c19a8067076e15d421386ed14260a9c80e801680130024026802d036600cc005809d008600b40268033001602740e3804b03aa00240d9835d02d205440368f3900721b4c2678c00806701340168033003600240d9804b03aa06ec274824a805b012c0ea8009005a002c09c80710eae1de4022815921ee36740c64045809607540168139005e01c43aa9075041e3bb47e5404388e20114036402d842e053c056803500ae00b402183e500c1015e02b81590096075409c94451b3901861e5825480af42e401a404d814a01cc02581d50066002402b80610d960132030c03300ae13bc039837d014a012c004805d08420e9c1f285f102b9015e039803301cd0136130837d09de2832025c04b009a0294a07814903d24e3a026c04d0066006c025800b019606ea02ac23502a101360258055029a1f04026405580124e1402584cd028a0154005803300ba0ea402b40558096) (q (ReplayFast.packedGroup 2 0x129c213849104a64832001c01312e2002c01a8003001a01a400c801d073e106420b84910021001e12f802f01fe007c3a481d28007004c06f800f029e004c1e5800d00d200141f282550012001c01082850005003e017800d001e02640e08021012e004c00590190151003e010802f0082005400983cb001d) (ReplayFast.packedGroup 1 0x400680050042025c958802e8003004c00180510001000e003814e8003000c00a88530026006c1e5800b07ca00340348061002e000412e80e1066a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31608 : (runProg 6 (evenMask 217) (s31608,get4 s31608 0) p31608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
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
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h18 h21 h22 h34 h36 h38 h44 h48 h56 h71 h74 h80 h82 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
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
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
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
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s31608 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1152 21),(R (R Z4886 u8 8) u48 48),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2093 121),(R Z5737 u48 48),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),Z6855,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4016 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z1381 91),(R Z5094 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2372,Z6020,Z2372,Z2372⟩,⟨(R u121 Z3138 121),Z7026,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4456 u56 56),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1531,(R Z5315 u22 22),Z1531,Z1531⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z6464 u104 104),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R (R Z3289 u48 48) u56 56),(R Z7663 u104 104),(R (R Z3289 u48 48) u56 56),(R (R Z3289 u48 48) u56 56)⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R Z4758 u8 8) u36 36),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5454 u22 22) u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6657,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3491,(R Z7804 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R Z4959 u22 22) u48 48),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u44 Z2177 44),(R Z5780 u36 36),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2946,Z6879,Z2946,Z2946⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4100,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u27 Z1398 27),Z5132,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2411,(R Z6069 u104 104),Z2411,Z2411⟩,⟨Z3181,Z7339,Z3181,Z3181⟩⟩,⟨⟨(R Z665 u69 69),Z4548,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1548,(R Z5342 u36 36),Z1548,Z1548⟩,⟨Z2644,Z6510,Z2644,Z2644⟩,⟨Z3307,Z7685,Z3307,Z3307⟩⟩,⟨⟨(R u91 Z971 91),(R Z4793 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5478 u22 22),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2799,Z6700,Z2799,Z2799⟩,⟨Z3563,Z7835,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z1245,Z5010,Z1245,Z1245⟩,⟨Z2276,(R (R Z5848 u48 48) u56 56),Z2276,Z2276⟩,⟨(R u121 Z2980 121),(R Z6974 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4216 u36 36),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1446,Z5178,Z1446,Z1446⟩,⟨Z2432,Z6092,Z2432,Z2432⟩,⟨Z3203,Z7368,Z3203,Z3203⟩⟩,⟨⟨(R Z696 u10 10),Z4628,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u91 Z1584 91),(R (R Z5375 u36 36) u48 48),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2682,Z6583,Z2682,Z2682⟩,⟨Z3341,Z7718,Z3341,Z3341⟩⟩,⟨⟨Z1008,(R Z4815 u8 8),Z1008,Z1008⟩,⟨(R u101 Z1896 101),(R (R Z5568 u48 48) u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2837,Z6767,Z2837,Z2837⟩,Z3602⟩⟩,⟨⟨⟨Z185,Z3876,Z185,Z185⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5069 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),Z5956,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3096,Z7003,Z3096,Z3096⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4332 u22 22) u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1504,(R Z5228 u48 48),Z1504,Z1504⟩,⟨Z2537,Z6270,Z2537,Z2537⟩,⟨Z3245,Z7634,Z3245,Z3245⟩⟩,⟨⟨(R u16 Z731 16),(R Z4712 u56 56),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u16 Z1625 16),(R (R Z5421 u22 22) u36 36),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2698,(R Z6612 u104 104),Z2698,Z2698⟩,⟨Z3410,(R Z7773 u104 104),Z3410,Z3410⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R Z4849 u8 8) u36 36),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1995 101),(R Z5676 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2889,Z6827,Z2889,Z2889⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1180 71),(R (R Z4890 u8 8) u56 56),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u121 Z2109 121),(R (R Z5754 u36 36) u48 48),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2933 121),(R Z6860 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4036 u8 8) u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1385 91),(R Z5099 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2377,Z6026,Z2377,Z2377⟩,⟨(R u121 Z3149 121),Z7030,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z621,(R Z4476 u36 36),Z621,Z621⟩,⟨Z1536,(R (R Z5320 u22 22) u48 48),Z1536,Z1536⟩,⟨Z2616,Z6474,Z2616,Z2616⟩,⟨Z3294,Z7673,Z3294,Z3294⟩⟩,⟨⟨(R u18 Z898 18),(R (R Z4764 u8 8) u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R Z5464 u22 22) u36 36),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2784,Z6665,Z2784,Z2784⟩,⟨Z3519,(R Z7808 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3792,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1230,Z4980,Z1230,Z1230⟩,⟨Z2214,(R Z5799 u48 48),Z2214,Z2214⟩,⟨(R u57 Z2950 57),Z6920,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z391,Z4120,Z391,Z391⟩,⟨(R u27 Z1403 27),Z5146,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2416,Z6078,Z2416,Z2416⟩,⟨Z3187,Z7344,Z3187,Z3187⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4564 u36 36) u48 48),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1552,(R Z5353 u36 36),Z1552,Z1552⟩,⟨Z2649,Z6522,Z2649,Z2649⟩,⟨Z3311,Z7699,Z3311,Z3311⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4799 u8 8) u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5485 u22 22),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2803,Z6704,Z2803,Z2803⟩,⟨Z3570,Z7840,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3841,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨Z1249,(R (R Z5017 u36 36) u56 56),Z1249,Z1249⟩,⟨(R u37 Z2290 37),(R Z5852 u48 48),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6979,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4252,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u21 Z1467 21),(R Z5187 u56 56),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6096,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3207,(R Z7374 u104 104),Z3207,Z3207⟩⟩,⟨⟨Z705,Z4648,Z705,Z705⟩,⟨(R u91 Z1591 91),(R Z5379 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2686,Z6592,Z2686,Z2686⟩,⟨Z3353,Z7722,Z3353,Z3353⟩⟩,⟨⟨Z1032,(R Z4829 u8 8),Z1032,Z1032⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5594 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2842,Z6773,Z2842,Z2842⟩,Z3615⟩⟩,⟨⟨⟨Z189,Z3882,Z189,Z189⟩,⟨(R u74 Z1345 74),(R Z5078 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2348,Z5984,Z2348,Z2348⟩,⟨(R Z3102 u108 108),Z7007,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4360 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1512,(R Z5251 u48 48),Z1512,Z1512⟩,⟨(R u34 Z2553 34),Z6285,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3257,Z7639,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z765 71),Z4728,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1636,(R (R Z5436 u22 22) u48 48),Z1636,Z1636⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6617 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3446,Z7783,Z3446,Z3446⟩⟩,⟨⟨Z1135,(R Z4857 u8 8),Z1135,Z1135⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z5690 u48 48),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2896,Z6833,Z2896,Z2896⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3747,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1193 71),(R (R Z4899 u8 8) u56 56),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u34 Z2122 34),(R (R Z5771 u36 36) u48 48),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2938 121),Z6870,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u71 Z334 71),Z4052,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u91 Z1390 91),Z5104,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2381,Z6040,Z2381,Z2381⟩,⟨Z3166,Z7034,Z3166,Z3166⟩⟩,⟨⟨Z634,(R Z4516 u36 36),Z634,Z634⟩,⟨Z1540,(R Z5326 u22 22),Z1540,Z1540⟩,⟨Z2624,Z6484,Z2624,Z2624⟩,⟨Z3299,Z7677,Z3299,Z3299⟩⟩,⟨⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R Z4776 u8 8),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z5468 u22 22) u36 36),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2791,Z6676,Z2791,Z2791⟩,⟨Z3525,(R Z7812 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1236,(R Z4987 u56 56),Z1236,Z1236⟩,⟨(R Z2221 u108 108),(R Z5813 u56 56),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2954 57),Z6926,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4156,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1423 91),(R Z5154 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2421,Z6084,Z2421,Z2421⟩,⟨Z3194,Z7350,Z3194,Z3194⟩⟩,⟨⟨(R u16 Z675 16),(R Z4580 u36 36),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u27 Z1559 27),(R Z5359 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6529,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3315,Z7703,Z3315,Z3315⟩⟩,⟨⟨(R u18 Z990 18),(R (R (R Z4803 u8 8) u22 22) u36 36),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u37 Z1885 37),(R (R Z5493 u22 22) u48 48),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2824,Z6722,Z2824,Z2824⟩,⟨Z3577,Z7846,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z175,Z3860,Z175,Z175⟩,⟨Z1253,(R Z5037 u48 48),Z1253,Z1253⟩,⟨Z2299,(R Z5864 u56 56),Z2299,Z2299⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6984 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4284,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1494 u85 85),(R Z5193 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6246,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3211,Z7384,Z3211,Z3211⟩⟩,⟨⟨(R u74 Z715 74),(R Z4668 u48 48),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1598 91),(R Z5390 u48 48),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2690,Z6598,Z2690,Z2690⟩,⟨Z3372,Z7726,Z3372,Z3372⟩⟩,⟨⟨(R Z1036 u82 82),(R Z4835 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5608 u36 36),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2853,Z6777,Z2853,Z2853⟩,Z3632⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R Z3980 u8 8),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1363 27),(R Z5084 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2355 u38 38) u48 48),(R Z5997 u104 104),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u57 Z3110 57),(R Z7012 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4384 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1521 u22 22),(R Z5281 u56 56),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u34 (R u18 Z2561 18) 34),Z6450,(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,⟨Z3262,Z7654,Z3262,Z3262⟩⟩,⟨⟨(R u16 Z778 16),(R Z4740 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1650,(R (R Z5444 u22 22) u36 36),Z1650,Z1650⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6621 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3458,Z7787,Z3458,Z3458⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z4866 u8 8) u36 36),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5703 u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2906 u104 104),Z6837,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3753,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1206,Z4924,Z1206,Z1206⟩,⟨(R u74 Z2162 74),(R (R Z5775 u36 36) u56 56),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2942 121),Z6874,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z4076,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1394,(R Z5123 u56 56),Z1394,Z1394⟩,⟨(R Z2404 u48 48),Z6065,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3175,Z7334,Z3175,Z3175⟩⟩,⟨⟨(R Z642 u5 5),Z4532,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1544,Z5337,Z1544,Z1544⟩,⟨Z2632,Z6498,Z2632,Z2632⟩,⟨Z3303,Z7681,Z3303,Z3303⟩⟩,⟨⟨(R u27 Z954 27),(R Z4787 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1813,(R (R Z5472 u22 22) u36 36),Z1813,Z1813⟩,⟨Z2795,Z6690,Z2795,Z2795⟩,⟨Z3540,(R Z7816 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3820,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1241,(R Z4992 u36 36),Z1241,Z1241⟩,⟨(R u44 Z2233 44),Z5829,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2976 121),Z6930,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4188,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1427 91),(R (R Z5174 u48 48) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2428,Z6088,Z2428,Z2428⟩,⟨Z3199,Z7364,Z3199,Z3199⟩⟩,⟨⟨(R u16 Z685 16),(R Z4608 u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1566 27),(R Z5369 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2678,(R Z6572 u104 104),Z2678,Z2678⟩,⟨Z3321,(R Z7708 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u18 Z1002 18),(R (R Z4810 u8 8) u22 22),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u101 Z1891 101),(R Z5525 u48 48),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2831 u56 56),Z6727,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3593⟩⟩,⟨⟨⟨Z180,Z3868,Z180,Z180⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5041 u48 48),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2311 101),Z5879,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,Z6989,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z510 74),Z4308,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1499 u85 85),(R Z5213 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2523 121),Z6258,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3233,Z7389,Z3233,Z3233⟩⟩,⟨⟨Z724,Z4684,Z724,Z724⟩,⟨(R u16 Z1620 16),(R Z5408 u56 56),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2694,(R Z6607 u104 104),Z2694,Z2694⟩,⟨Z3378,Z7732,Z3378,Z3378⟩⟩,⟨⟨Z1040,(R (R Z4839 u8 8) u36 36),Z1040,Z1040⟩,⟨(R u37 Z1961 37),(R Z5653 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2857,Z6823,Z2857,Z2857⟩,Z3639⟩⟩,⟨⟨⟨Z285,(R Z4000 u8 8),Z285,Z285⟩,⟨(R u27 Z1377 27),(R Z5090 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,Z6010,Z2367,Z2367⟩,⟨(R u57 Z3124 57),Z7022,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z565,Z4428,Z565,Z565⟩,⟨Z1527,(R Z5307 u56 56),Z1527,Z1527⟩,⟨(R Z2589 u82 82),Z6460,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3268,Z7658,Z3268,Z3268⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4749 u8 8),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R Z1656 u80 80),(R Z5449 u22 22),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u101 Z2738 101),(R Z6626 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3472,Z7794,Z3472,Z3472⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R Z4879 u8 8) u56 56),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u57 Z2067 57),(R Z5725 u48 48),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2911 u104 104),Z6851,(R Z2911 u104 104),(R Z2911 u104 104)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3727,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R u21 Z1161 21),(R (R Z4887 u8 8) u48 48),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u121 Z2096 121),(R Z5747 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2930 121),(R Z6857 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4020 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1382 91),(R (R Z5095 u22 22) u48 48),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2373,Z6021,Z2373,Z2373⟩,⟨(R u121 Z3142 121),Z7027,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4460,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1533,(R Z5316 u22 22),Z1533,Z1533⟩,⟨Z2594,Z6469,Z2594,Z2594⟩,⟨Z3291,(R Z7664 u104 104),Z3291,Z3291⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),(R Z4760 u8 8),(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5456 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6660,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3495,(R Z7805 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3784,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z4966,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨Z2188,(R (R Z5783 u36 36) u56 56),Z2188,Z2188⟩,⟨(R u57 Z2947 57),Z6881,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z380 71),(R Z4108 u56 56),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u27 Z1399 27),(R Z5134 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2412,(R Z6070 u104 104),Z2412,Z2412⟩,⟨Z3183,Z7340,Z3183,Z3183⟩⟩,⟨⟨(R Z666 u69 69),Z4552,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1549,(R Z5345 u48 48),Z1549,Z1549⟩,⟨Z2645,Z6513,Z2645,Z2645⟩,⟨Z3308,Z7686,Z3308,Z3308⟩⟩,⟨⟨(R u91 Z973 91),(R Z4794 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5480 u22 22),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2800,Z6701,Z2800,Z2800⟩,⟨Z3564,Z7837,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z149,Z3835,Z149,Z149⟩,⟨Z1246,Z5011,Z1246,Z1246⟩,⟨(R u37 Z2278 37),(R (R Z5849 u48 48) u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2981 121),Z6976,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4224,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1447,Z5180,Z1447,Z1447⟩,⟨Z2433,Z6093,Z2433,Z2433⟩,⟨Z3204,(R Z7371 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u74 Z702 74),(R Z4636 u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1585 91),(R Z5376 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2683,Z6584,Z2683,Z2683⟩,⟨Z3343,Z7719,Z3343,Z3343⟩⟩,⟨⟨Z1021,(R (R Z4822 u8 8) u56 56),Z1021,Z1021⟩,⟨(R u101 Z1898 101),(R Z5573 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2839,Z6768,Z2839,Z2839⟩,Z3603⟩⟩,⟨⟨⟨Z186,Z3879,Z186,Z186⟩,⟨Z1307,(R Z5073 u22 22),Z1307,Z1307⟩,⟨(R u101 Z2322 101),Z5965,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3099 u108 108),Z7004,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z4344 u22 22) u48 48),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1506,(R Z5237 u36 36),Z1506,Z1506⟩,⟨Z2541,Z6273,Z2541,Z2541⟩,⟨Z3246,(R Z7635 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z734 16),(R Z4716 u56 56),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u16 Z1626 16),(R (R Z5427 u22 22) u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2699,(R Z6613 u104 104),Z2699,Z2699⟩,⟨Z3441,(R Z7774 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4852 u8 8) u48 48),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1996 101),(R Z5680 u48 48),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2890,Z6828,Z2890,Z2890⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3743,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1182 71),(R Z4891 u8 8),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2112,(R (R Z5757 u36 36) u56 56),Z2112,Z2112⟩,⟨(R u121 Z2934 121),(R Z6861 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4040 u8 8),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1387 91),(R Z5100 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2378,Z6028,Z2378,Z2378⟩,⟨(R u121 Z3150 121),Z7031,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z624,Z4484,Z624,Z624⟩,⟨Z1537,(R Z5322 u22 22),Z1537,Z1537⟩,⟨Z2618,Z6481,Z2618,Z2618⟩,⟨Z3295,Z7674,Z3295,Z3295⟩⟩,⟨⟨(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R Z4765 u8 8),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R Z5465 u22 22) u36 36),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨Z2786,Z6666,Z2786,Z2786⟩,⟨Z3521,(R Z7809 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1231,Z4982,Z1231,Z1231⟩,⟨(R Z2217 u108 108),(R Z5807 u56 56),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2951 57),Z6921,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4132 u22 22),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u27 Z1404 27),(R (R Z5150 u36 36) u48 48),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2417,Z6079,Z2417,Z2417⟩,⟨Z3188,(R Z7345 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z671,(R Z4568 u36 36),Z671,Z671⟩,⟨Z1553,(R Z5356 u48 48),Z1553,Z1553⟩,⟨Z2651,Z6524,Z2651,Z2651⟩,⟨Z3312,Z7700,Z3312,Z3312⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4800 u8 8) u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z5488 u22 22) u48 48),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2804,Z6715,Z2804,Z2804⟩,⟨Z3572,Z7842,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3854,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1250,(R Z5022 u48 48),Z1250,Z1250⟩,⟨(R u37 Z2291 37),(R Z5853 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6980,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4256 u22 22),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1470,(R Z5188 u56 56),Z1470,Z1470⟩,⟨(R (R Z2484 u80 80) u108 108),Z6098,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3208,(R Z7375 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z706,(R Z4652 u48 48),Z706,Z706⟩,⟨(R u91 Z1592 91),(R Z5380 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2687,Z6593,Z2687,Z2687⟩,⟨Z3355,Z7723,Z3355,Z3355⟩⟩,⟨⟨Z1033,(R (R Z4831 u8 8) u48 48),Z1033,Z1033⟩,⟨(R u101 Z1939 101),Z5595,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2845,Z6774,Z2845,Z2845⟩,Z3616⟩⟩,⟨⟨⟨Z190,Z3883,Z190,Z190⟩,⟨(R u74 Z1349 74),(R Z5081 u48 48),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2350 u38 38) u48 48),Z5986,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R Z3103 u108 108),Z7008,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4364 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1513,Z5253,Z1513,Z1513⟩,⟨(R u18 Z2554 18),Z6286,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3258,Z7641,Z3258,Z3258⟩⟩,⟨⟨(R u71 Z768 71),Z4732,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1641,(R (R Z5439 u22 22) u56 56),Z1641,Z1641⟩,⟨(R u37 Z2714 37),(R Z6618 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3447,Z7784,Z3447,Z3447⟩⟩,⟨⟨Z1136,(R (R (R Z4861 u8 8) u36 36) u48 48),Z1136,Z1136⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z5691 u48 48),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2898,Z6834,Z2898,Z2898⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3749,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1194 71),(R (R Z4900 u8 8) u56 56),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z5772 u36 36) u48 48),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u121 Z2939 121),Z6871,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u71 Z335 71),Z4060,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u91 Z1391 91),(R Z5108 u48 48),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2382,Z6054,Z2382,Z2382⟩,⟨Z3172,Z7035,Z3172,Z3172⟩⟩,⟨⟨Z637,Z4520,Z637,Z637⟩,⟨Z1541,Z5328,Z1541,Z1541⟩,⟨Z2626,Z6488,Z2626,Z2626⟩,⟨Z3300,Z7678,Z3300,Z3300⟩⟩,⟨⟨Z936,(R (R Z4777 u8 8) u48 48),Z936,Z936⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R (R Z5469 u22 22) u36 36) u56 56),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2792,Z6681,Z2792,Z2792⟩,⟨Z3536,(R Z7813 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1237,Z4988,Z1237,Z1237⟩,⟨Z2222,(R Z5817 u48 48),Z2222,Z2222⟩,⟨(R u121 Z2973 121),Z6927,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4160,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1424 91),Z5159,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2424,Z6085,Z2424,Z2424⟩,⟨Z3195,Z7351,Z3195,Z3195⟩⟩,⟨⟨Z679,(R Z4584 u36 36),Z679,Z679⟩,⟨(R u27 Z1560 27),Z5360,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2675,Z6531,Z2675,Z2675⟩,⟨Z3316,Z7704,Z3316,Z3316⟩⟩,⟨⟨(R u18 Z992 18),(R (R (R Z4806 u8 8) u22 22) u48 48),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z5505 u22 22) u56 56),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R Z2827 u56 56),(R Z6723 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3579,Z7849,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z176,Z3861,Z176,Z176⟩,⟨Z1254,(R (R Z5038 u48 48) u56 56),Z1254,Z1254⟩,⟨(R u101 Z2304 101),(R Z5869 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6986,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4288 u48 48),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1495 u85 85),Z5196,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2490 57),Z6249,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3219,Z7385,Z3219,Z3219⟩⟩,⟨⟨(R u74 Z716 74),(R Z4672 u48 48),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1606,(R (R Z5399 u48 48) u56 56),Z1606,Z1606⟩,⟨Z2691,Z6600,Z2691,Z2691⟩,⟨Z3373,Z7727,Z3373,Z3373⟩⟩,⟨⟨(R Z1037 u82 82),(R Z4836 u8 8),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1958,(R Z5625 u48 48),Z1958,Z1958⟩,⟨Z2854,Z6818,Z2854,Z2854⟩,Z3633⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R Z3984 u8 8),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1367 27),Z5085,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2356,(R Z5998 u104 104),Z2356,Z2356⟩,⟨(R u57 Z3112 57),(R Z7013 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4408 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1524 u22 22),(R Z5292 u48 48),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2568,Z6451,Z2568,Z2568⟩,⟨Z3263,Z7655,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4744 u8 8) u48 48),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1653 u80 80),(R Z5445 u22 22),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u101 Z2729 101),(R Z6622 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3469,Z7788,Z3469,Z3469⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z4867 u8 8) u36 36),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),Z5705,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R Z2908 u104 104),Z6838,(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3754,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4930 u48 48),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5776 u36 36),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2943 121),Z6875,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z4080,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u27 Z1395 27),Z5127,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2406 u48 48),Z6066,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3178,(R Z7335 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R Z643 u5 5),Z4536,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1545,Z5338,Z1545,Z1545⟩,⟨Z2639,(R Z6502 u104 104),Z2639,Z2639⟩,⟨Z3304,Z7682,Z3304,Z3304⟩⟩,⟨⟨(R u91 Z964 91),(R Z4788 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1814,(R Z5473 u22 22),Z1814,Z1814⟩,⟨Z2796,Z6692,Z2796,Z2796⟩,⟨Z3545,(R Z7817 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1242,(R Z4995 u48 48),Z1242,Z1242⟩,⟨(R u44 Z2239 44),(R Z5840 u48 48),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2977 121),Z6931,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4196 u22 22),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1428 91),(R Z5175 u48 48),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2429,Z6089,Z2429,Z2429⟩,⟨Z3200,Z7365,Z3200,Z3200⟩⟩,⟨⟨(R u16 Z686 16),Z4612,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1570 27),Z5370,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2679,Z6578,Z2679,Z2679⟩,⟨Z3322,(R Z7709 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u18 Z1003 18),(R (R Z4811 u8 8) u22 22),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1892 101),Z5527,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2833,Z6728,Z2833,Z2833⟩,Z3596⟩⟩,⟨⟨⟨Z181,Z3873,Z181,Z181⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5051 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),Z5930,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u44 Z3069 44),Z6990,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4320 u22 22),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1500,(R (R Z5215 u22 22) u48 48),Z1500,Z1500⟩,⟨(R u121 Z2525 121),(R Z6261 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3234,Z7390,Z3234,Z3234⟩⟩,⟨⟨(R u16 Z725 16),Z4688,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1621,(R Z5412 u56 56),Z1621,Z1621⟩,⟨Z2695,(R Z6608 u104 104),Z2695,Z2695⟩,⟨Z3380,(R Z7770 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z1041 u82 82),(R (R Z4842 u8 8) u48 48),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z1969 37),(R Z5656 u48 48),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2858,Z6824,Z2858,Z2858⟩,Z3641⟩⟩,⟨⟨⟨Z287,(R Z4004 u8 8),Z287,Z287⟩,⟨(R u91 Z1378 91),(R Z5091 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2368,Z6014,Z2368,Z2368⟩,⟨(R u121 Z3132 121),Z7023,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4432 u36 36),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1528,(R Z5308 u56 56),Z1528,Z1528⟩,⟨(R (R Z2590 u82 82) u98 98),(R Z6461 u104 104),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3271,Z7659,Z3271,Z3271⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),(R Z4750 u8 8),(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R Z1657 u80 80),(R (R Z5450 u22 22) u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u101 Z2740 101),(R Z6628 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3475,Z7795,Z3475,Z3475⟩⟩,⟨⟨(R Z1147 u82 82),(R (R Z4883 u8 8) u48 48),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u57 Z2070 57),(R (R Z5734 u48 48) u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2918 57),Z6852,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1163 21),(R (R Z4888 u8 8) u48 48),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u121 Z2102 121),(R Z5748 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2931 121),(R Z6858 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4024 u8 8) u48 48),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z1383 91),(R Z5096 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2374,Z6022,Z2374,Z2374⟩,⟨(R u121 Z3143 121),Z7028,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4464,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1534,(R (R Z5317 u22 22) u36 36),Z1534,Z1534⟩,⟨Z2600,Z6470,Z2600,Z2600⟩,⟨Z3292,(R Z7665 u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4761 u8 8) u48 48),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R Z5457 u22 22) u48 48),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2781,Z6662,Z2781,Z2781⟩,⟨Z3496,(R Z7806 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3786,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1228,(R Z4972 u48 48),Z1228,Z1228⟩,⟨Z2196,(R (R Z5784 u36 36) u56 56),Z2196,Z2196⟩,⟨(R u57 Z2948 57),Z6882,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z382 71),Z4112,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u27 Z1400 27),(R Z5141 u48 48),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2414,(R Z6071 u104 104),Z2414,Z2414⟩,⟨Z3184,Z7341,Z3184,Z3184⟩⟩,⟨⟨(R Z668 u69 69),(R Z4556 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1550,(R Z5348 u56 56),Z1550,Z1550⟩,⟨Z2646,Z6514,Z2646,Z2646⟩,⟨Z3309,Z7687,Z3309,Z3309⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4795 u8 8) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5481 u22 22) u48 48),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2801,Z6702,Z2801,Z2801⟩,⟨Z3566,Z7838,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3837,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1247,(R (R Z5014 u36 36) u48 48),Z1247,Z1247⟩,⟨(R u37 Z2284 37),(R Z5850 u48 48),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2982 121),Z6977,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4228 u48 48),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u21 Z1455 21),Z5182,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2434,Z6094,Z2434,Z2434⟩,⟨Z3205,(R Z7372 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u74 Z703 74),Z4640,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1586 91),(R Z5377 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2684,Z6588,Z2684,Z2684⟩,⟨Z3351,Z7720,Z3351,Z3351⟩⟩,⟨⟨Z1022,(R Z4826 u8 8),Z1022,Z1022⟩,⟨(R u101 Z1899 101),Z5590,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2840,Z6770,Z2840,Z2840⟩,Z3613⟩⟩,⟨⟨⟨Z187,Z3880,Z187,Z187⟩,⟨(R u18 Z1318 18),Z5076,(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨Z2325,Z5966,Z2325,Z2325⟩,⟨Z3100,Z7005,Z3100,Z3100⟩⟩,⟨⟨(R u27 Z531 27),(R Z4348 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1507,(R Z5240 u48 48),Z1507,Z1507⟩,⟨(R u34 Z2544 34),Z6277,(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨Z3251,Z7637,Z3251,Z3251⟩⟩,⟨⟨(R u71 Z761 71),(R Z4720 u56 56),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1628,(R Z5431 u22 22),Z1628,Z1628⟩,⟨Z2700,(R Z6614 u104 104),Z2700,Z2700⟩,⟨Z3443,(R Z7775 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R Z4853 u8 8),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z5688 u48 48),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2892,Z6830,Z2892,Z2892⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1183,(R Z4892 u8 8),Z1183,Z1183⟩,⟨Z2117,(R (R Z5761 u36 36) u48 48),Z2117,Z2117⟩,⟨(R u121 Z2935 121),(R Z6862 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4044 u8 8),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1388 91),(R Z5101 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2379,Z6038,Z2379,Z2379⟩,⟨Z3155,Z7032,Z3155,Z3155⟩⟩,⟨⟨Z628,(R Z4488 u48 48),Z628,Z628⟩,⟨Z1538,(R (R Z5323 u22 22) u56 56),Z1538,Z1538⟩,⟨Z2621,Z6482,Z2621,Z2621⟩,⟨Z3297,Z7675,Z3297,Z3297⟩⟩,⟨⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R Z4769 u8 8) u22 22),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22)⟩,⟨Z1765,(R (R (R Z5466 u22 22) u36 36) u48 48),Z1765,Z1765⟩,⟨Z2788,Z6669,Z2788,Z2788⟩,⟨Z3522,(R Z7810 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3810,(R Z113 u7 7),(R Z113 u7 7)⟩,⟨Z1234,Z4983,Z1234,Z1234⟩,⟨(R Z2219 u108 108),(R Z5811 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2952 57),Z6923,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,⟨(R u91 Z1421 91),(R Z5151 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2418,Z6080,Z2418,Z2418⟩,⟨Z3192,Z7347,Z3192,Z3192⟩⟩,⟨⟨(R u16 Z673 16),(R Z4572 u36 36),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1554 27),Z5357,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2656,Z6525,Z2656,Z2656⟩,⟨Z3313,Z7701,Z3313,Z3313⟩⟩,⟨⟨Z985,(R (R Z4801 u8 8) u22 22),Z985,Z985⟩,⟨(R u37 Z1879 37),(R (R (R Z5490 u22 22) u48 48) u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2805,Z6719,Z2805,Z2805⟩,⟨Z3574,Z7843,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z172,Z3858,Z172,Z172⟩,⟨Z1251,(R Z5029 u48 48),Z1251,Z1251⟩,⟨(R u37 Z2294 37),(R Z5857 u56 56),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6981,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4272,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1476,(R Z5189 u56 56),Z1476,Z1476⟩,⟨(R (R Z2485 u80 80) u104 104),Z6100,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3209,(R Z7376 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z707,(R (R Z4660 u48 48) u56 56),Z707,Z707⟩,⟨(R u91 Z1596 91),(R Z5383 u48 48),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2688,Z6594,Z2688,Z2688⟩,⟨Z3357,Z7724,Z3357,Z3357⟩⟩,⟨⟨Z1034,(R Z4833 u8 8),Z1034,Z1034⟩,⟨(R u101 Z1940 101),(R Z5601 u48 48),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2847,Z6775,Z2847,Z2847⟩,Z3619⟩⟩,⟨⟨⟨Z191,Z3891,Z191,Z191⟩,⟨(R u74 Z1352 74),Z5082,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2351 u38 38) u48 48),Z5994,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3105,(R Z7010 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z550 91),(R Z4368 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1516,Z5255,Z1516,Z1516⟩,⟨(R u34 (R u18 Z2557 18) 34),Z6288,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,⟨Z3259,Z7642,Z3259,Z3259⟩⟩,⟨⟨(R u71 Z770 71),(R Z4735 u8 8),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1643,(R Z5441 u22 22),Z1643,Z1643⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6619 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3449,Z7785,Z3449,Z3449⟩⟩,⟨⟨Z1137,(R (R Z4862 u8 8) u36 36),Z1137,Z1137⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),Z5695,(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2900,Z6835,Z2900,Z2900⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3750,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1196 u85 85),Z4910,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R u34 Z2131 34) 44),(R (R Z5773 u36 36) u48 48),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u121 Z2940 121),Z6872,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u71 Z343 71),(R Z4064 u22 22),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u91 Z1392 91),(R Z5111 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2401,Z6056,Z2401,Z2401⟩,⟨Z3173,Z7036,Z3173,Z3173⟩⟩,⟨⟨(R Z639 u5 5),Z4524,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1542,Z5334,Z1542,Z1542⟩,⟨Z2627,Z6490,Z2627,Z2627⟩,⟨Z3301,Z7679,Z3301,Z3301⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4784 u8 8) u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1799,(R (R Z5470 u22 22) u36 36),Z1799,Z1799⟩,⟨Z2793,Z6682,Z2793,Z2793⟩,⟨Z3538,(R Z7814 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1238,Z4990,Z1238,Z1238⟩,⟨(R u44 Z2226 44),(R (R Z5819 u48 48) u56 56),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2974 121),Z6928,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4180,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1425 91),(R Z5165 u48 48),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2425,Z6086,Z2425,Z2425⟩,⟨Z3197,Z7352,Z3197,Z3197⟩⟩,⟨⟨Z680,(R Z4588 u36 36),Z680,Z680⟩,⟨(R u27 Z1564 27),(R Z5363 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2676,(R Z6569 u104 104),Z2676,Z2676⟩,⟨Z3317,(R Z7706 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u18 Z1000 18),(R (R Z4807 u8 8) u22 22),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1889 101),Z5509,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2829 u56 56),Z6725,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3589,Z7850,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z178,Z3864,Z178,Z178⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5039 u48 48),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),(R Z5870 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6987,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4300 u56 56),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1496,Z5197,Z1496,Z1496⟩,⟨(R u57 Z2493 57),Z6250,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3220,Z7386,Z3220,Z3220⟩⟩,⟨⟨Z717,Z4676,Z717,Z717⟩,⟨(R u16 Z1609 16),(R Z5400 u48 48),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2692,(R Z6605 u104 104),Z2692,Z2692⟩,⟨Z3375,Z7730,Z3375,Z3375⟩⟩,⟨⟨(R Z1038 u82 82),(R Z4837 u8 8),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z1959 37),(R (R Z5634 u48 48) u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2855,Z6820,Z2855,Z2855⟩,Z3635⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z3988 u8 8),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1368 27),(R Z5088 u22 22),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2362,(R Z6000 u104 104),Z2362,Z2362⟩,⟨(R u57 Z3116 57),(R Z7014 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4412,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1525 u22 22),(R Z5293 u48 48),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2578,Z6457,Z2578,Z2578⟩,⟨Z3264,Z7656,Z3264,Z3264⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4747 u8 8) u56 56),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1654,(R Z5446 u22 22),Z1654,Z1654⟩,⟨(R u101 Z2732 101),(R Z6624 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3470,Z7789,Z3470,Z3470⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z4869 u8 8) u48 48),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R Z5710 u36 36) u48 48),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,⟨(R Z2909 u104 104),(R Z6848 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3755,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1223 u22 22) u56 56),(R Z4945 u48 48),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z2170,(R Z5777 u36 36),Z2170,Z2170⟩,⟨(R u121 Z2944 121),Z6876,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R Z4084 u36 36),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u27 Z1396 27),(R Z5128 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2407 u48 48),Z6067,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3179,Z7337,Z3179,Z3179⟩⟩,⟨⟨Z647,(R Z4540 u56 56),Z647,Z647⟩,⟨Z1546,Z5339,Z1546,Z1546⟩,⟨Z2641,(R Z6504 u104 104),Z2641,Z2641⟩,⟨Z3305,Z7683,Z3305,Z3305⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4789 u8 8) u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1817,(R (R Z5474 u22 22) u48 48),Z1817,Z1817⟩,⟨Z2797,Z6693,Z2797,Z2797⟩,⟨Z3546,Z7833,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3824,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1243,Z4999,Z1243,Z1243⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R Z5843 u48 48) u56 56),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R u121 Z2978 121),Z6971,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4204,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1429 91),(R Z5176 u48 48),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2430,Z6090,Z2430,Z2430⟩,⟨Z3201,Z7366,Z3201,Z3201⟩⟩,⟨⟨(R u16 Z687 16),Z4616,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1571 27),Z5371,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2680,Z6580,Z2680,Z2680⟩,⟨Z3326,(R Z7710 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u18 Z1005 18),(R (R Z4812 u8 8) u22 22),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u101 Z1894 101),Z5529,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2834,Z6729,Z2834,Z2834⟩,Z3598⟩⟩,⟨⟨⟨Z183,Z3874,Z183,Z183⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5066 u48 48),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),Z5946,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3074,Z6991,Z3074,Z3074⟩⟩,⟨⟨Z512,(R Z4324 u22 22),Z512,Z512⟩,⟨Z1501,(R (R Z5218 u22 22) u56 56),Z1501,Z1501⟩,⟨(R u121 Z2529 121),(R Z6262 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3239,Z7392,Z3239,Z3239⟩⟩,⟨⟨(R u16 Z727 16),Z4700,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u16 Z1622 16),(R Z5413 u56 56),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2696,(R Z6609 u104 104),Z2696,Z2696⟩,⟨Z3403,(R Z7771 u104 104),Z3403,Z3403⟩⟩,⟨⟨(R u21 Z1057 21),(R Z4843 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1970 37),(R Z5659 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2886,Z6825,Z2886,Z2886⟩,Z3642⟩⟩,⟨⟨⟨Z289,(R Z4008 u8 8),Z289,Z289⟩,⟨(R u91 Z1379 91),(R (R Z5092 u22 22) u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2369,Z6016,Z2369,Z2369⟩,⟨(R u121 Z3136 121),Z7024,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4436,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1529,(R Z5309 u56 56),Z1529,Z1529⟩,⟨(R (R Z2591 u82 82) u98 98),(R Z6462 u104 104),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3277,(R Z7661 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R (R u16 Z800 16) u48 48),(R Z4752 u8 8),(R (R u16 Z800 16) u48 48),(R (R u16 Z800 16) u48 48)⟩,⟨(R Z1658 u80 80),(R Z5452 u22 22),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2753,Z6653,Z2753,Z2753⟩,⟨Z3488,Z7796,Z3488,Z3488⟩⟩,⟨⟨Z1148,(R (R Z4884 u8 8) u48 48),Z1148,Z1148⟩,⟨(R u57 Z2083 57),(R Z5735 u48 48),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2925 57),Z6853,(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1173 u7 7),(R Z4889 u8 8),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u121 Z2106 121),(R Z5749 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2932 121),(R Z6859 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4028 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z1384 91),(R (R Z5098 u22 22) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2376,Z6024,Z2376,Z2376⟩,⟨(R u121 Z3144 121),Z7029,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z618,Z4472,Z618,Z618⟩,⟨Z1535,(R Z5318 u22 22),Z1535,Z1535⟩,⟨Z2606,Z6473,Z2606,Z2606⟩,⟨Z3293,(R Z7666 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4762 u8 8),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R Z5462 u22 22),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2783,Z6664,Z2783,Z2783⟩,⟨Z3517,(R Z7807 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3789,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1229,Z4979,Z1229,Z1229⟩,⟨Z2207,(R Z5789 u48 48),Z2207,Z2207⟩,⟨(R u57 Z2949 57),Z6883,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u71 Z385 71),Z4116,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u27 Z1401 27),(R Z5144 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2415,(R Z6072 u104 104),Z2415,Z2415⟩,⟨Z3186,Z7342,Z3186,Z3186⟩⟩,⟨⟨(R Z669 u69 69),(R Z4560 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1551,Z5352,Z1551,Z1551⟩,⟨Z2647,Z6518,Z2647,Z2647⟩,⟨Z3310,(R Z7697 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u91 Z979 91),(R Z4796 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5484 u22 22) u56 56),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2802,Z6703,Z2802,Z2802⟩,⟨Z3568,Z7839,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3840,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1248,(R Z5015 u36 36),Z1248,Z1248⟩,⟨(R u37 Z2285 37),(R Z5851 u48 48),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2998,Z6978,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z498 74),Z4244,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u21 Z1461 21),Z5184,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2464,Z6095,Z2464,Z2464⟩,⟨Z3206,(R Z7373 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u74 Z704 74),Z4644,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1590 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2685,Z6590,Z2685,Z2685⟩,⟨Z3352,Z7721,Z3352,Z3352⟩⟩,⟨⟨Z1025,(R Z4827 u8 8),Z1025,Z1025⟩,⟨(R u101 Z1901 101),(R Z5591 u48 48),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2841,(R Z6771 u104 104),Z2841,Z2841⟩,Z3614⟩⟩,⟨⟨⟨Z188,Z3881,Z188,Z188⟩,⟨(R Z1330 u10 10),Z5077,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2329,Z5982,Z2329,Z2329⟩,⟨(R Z3101 u108 108),Z7006,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4356 u22 22) u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1510,(R Z5243 u56 56),Z1510,Z1510⟩,⟨(R u34 (R u18 Z2551 18) 34),Z6282,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨Z3252,Z7638,Z3252,Z3252⟩⟩,⟨⟨(R u71 Z764 71),Z4724,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1634,(R Z5432 u22 22),Z1634,Z1634⟩,⟨(R u37 Z2703 37),(R Z6616 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3445,Z7782,Z3445,Z3445⟩⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z4855 u8 8) u56 56),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u101 Z1998 101),(R (R Z5689 u48 48) u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2894,(R Z6831 u104 104),Z2894,Z2894⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1184 71),(R (R Z4898 u8 8) u56 56),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u44 (R u34 Z2119 34) 44),(R (R (R Z5770 u36 36) u48 48) u56 56),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u121 Z2936 121),Z6869,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4048 u8 8),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1389 91),Z5102,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2380,Z6039,Z2380,Z2380⟩,⟨Z3158,Z7033,Z3158,Z3158⟩⟩,⟨⟨Z630,Z4504,Z630,Z630⟩,⟨Z1539,(R Z5324 u22 22),Z1539,Z1539⟩,⟨Z2623,Z6483,Z2623,Z2623⟩,⟨Z3298,Z7676,Z3298,Z3298⟩⟩,⟨⟨(R u18 (R (R Z907 u2 2) u17 17) 18),(R Z4771 u8 8),(R u18 (R (R Z907 u2 2) u17 17) 18),(R u18 (R (R Z907 u2 2) u17 17) 18)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z5467 u22 22) u36 36),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2790,Z6670,Z2790,Z2790⟩,⟨Z3524,(R Z7811 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3811,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1235,(R Z4984 u48 48),Z1235,Z1235⟩,⟨(R Z2220 u108 108),(R Z5812 u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2953 57),(R Z6924 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4152 u36 36),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1422 91),(R Z5152 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2420,Z6082,Z2420,Z2420⟩,⟨Z3193,Z7349,Z3193,Z3193⟩⟩,⟨⟨(R u16 Z674 16),(R (R Z4576 u36 36) u56 56),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1558 27),Z5358,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2662,Z6526,Z2662,Z2662⟩,⟨Z3314,Z7702,Z3314,Z3314⟩⟩,⟨⟨Z989,(R (R Z4802 u8 8) u22 22),Z989,Z989⟩,⟨(R u37 Z1880 37),(R (R Z5492 u22 22) u48 48),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2806,Z6720,Z2806,Z2806⟩,⟨Z3575,Z7845,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z174,Z3859,Z174,Z174⟩,⟨Z1252,(R Z5036 u48 48),Z1252,Z1252⟩,⟨(R u37 Z2296 37),(R Z5863 u56 56),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6983,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4276 u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1483,Z5190,Z1483,Z1483⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6245,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3210,Z7383,Z3210,Z3210⟩⟩,⟨⟨(R u74 Z714 74),(R Z4664 u48 48),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1597 91),(R Z5386 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2689,Z6596,Z2689,Z2689⟩,⟨Z3359,Z7725,Z3359,Z3359⟩⟩,⟨⟨Z1035,(R (R Z4834 u8 8) u56 56),Z1035,Z1035⟩,⟨(R u101 Z1941 101),(R Z5604 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2850,Z6776,Z2850,Z2850⟩,Z3620⟩⟩,⟨⟨⟨Z247,(R Z3976 u8 8),Z247,Z247⟩,⟨(R Z1355 u82 82),Z5083,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R (R Z2353 u38 38) u48 48),Z5996,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u57 Z3106 57),(R Z7011 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4380,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1519,(R Z5269 u36 36),Z1519,Z1519⟩,⟨(R u34 (R u18 Z2560 18) 34),Z6449,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,⟨Z3260,(R Z7652 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R Z773 u80 80),(R Z4738 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1647,(R Z5443 u22 22),Z1647,Z1647⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6620 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3452,Z7786,Z3452,Z3452⟩⟩,⟨⟨Z1141,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1141,Z1141⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),Z5699,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2903,Z6836,Z2903,Z2903⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3752,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1201,(R Z4914 u48 48),Z1201,Z1201⟩,⟨(R u74 Z2150 74),(R Z5774 u36 36),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2941 121),Z6873,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u71 Z346 71),Z4072,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u91 Z1393 91),(R Z5120 u48 48),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2403 u48 48),Z6058,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3174,Z7332,Z3174,Z3174⟩⟩,⟨⟨(R Z640 u5 5),(R Z4528 u48 48),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1543,Z5335,Z1543,Z1543⟩,⟨Z2630,Z6492,Z2630,Z2630⟩,⟨Z3302,Z7680,Z3302,Z3302⟩⟩,⟨⟨(R u27 Z945 27),(R Z4786 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1811,(R (R Z5471 u22 22) u36 36),Z1811,Z1811⟩,⟨Z2794,Z6684,Z2794,Z2794⟩,⟨Z3539,(R Z7815 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3817,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1240,Z4991,Z1240,Z1240⟩,⟨(R u44 Z2227 44),(R Z5820 u48 48),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2975 121),Z6929,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4184,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1426 91),(R Z5173 u48 48),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2427,Z6087,Z2427,Z2427⟩,⟨Z3198,(R Z7362 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z681,(R Z4596 u48 48),Z681,Z681⟩,⟨(R u27 Z1565 27),(R Z5366 u48 48),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2677,(R Z6570 u104 104),Z2677,Z2677⟩,⟨Z3319,(R Z7707 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u18 Z1001 18),(R (R (R Z4809 u8 8) u22 22) u56 56),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1890 101),Z5510,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2830 u56 56),Z6726,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3591,Z7851,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z179,Z3866,Z179,Z179⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5040 u48 48),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),(R Z5871 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6988,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4304,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1498 u85 85),(R Z5201 u48 48),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2516 121),Z6257,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3231,Z7387,Z3231,Z3231⟩⟩,⟨⟨(R Z721 u80 80),(R Z4680 u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u16 Z1614 16),(R Z5404 u56 56),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2693,(R Z6606 u104 104),Z2693,Z2693⟩,⟨Z3376,Z7731,Z3376,Z3376⟩⟩,⟨⟨(R Z1039 u82 82),(R Z4838 u8 8),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u37 Z1960 37),(R Z5636 u48 48),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2856,(R Z6821 u104 104),Z2856,Z2856⟩,Z3637⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R Z3992 u8 8) u22 22),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨(R u27 Z1369 27),(R Z5089 u22 22),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2365,Z6006,Z2365,Z2365⟩,⟨(R u57 Z3118 57),(R Z7015 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z560,Z4416,Z560,Z560⟩,⟨(R Z1526 u22 22),(R (R Z5294 u48 48) u56 56),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2588 u98 98),Z6458,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3265,Z7657,Z3265,Z3265⟩⟩,⟨⟨(R u16 Z789 16),(R Z4748 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1655 u80 80),(R (R Z5447 u22 22) u48 48),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u101 Z2734 101),(R Z6625 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3471,Z7792,Z3471,Z3471⟩⟩,⟨⟨(R Z1145 u85 85),(R (R Z4876 u8 8) u48 48),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R Z5713 u36 36) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨(R Z2910 u104 104),Z6850,(R Z2910 u104 104),(R Z2910 u104 104)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3756,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z4949,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u44 Z2175 44),(R (R Z5779 u36 36) u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2945 121),Z6878,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),(R Z4096 u48 48),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u27 Z1397 27),(R Z5131 u48 48),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2409,Z6068,Z2409,Z2409⟩,⟨Z3180,Z7338,Z3180,Z3180⟩⟩,⟨⟨Z648,Z4544,Z648,Z648⟩,⟨Z1547,Z5341,Z1547,Z1547⟩,⟨Z2642,Z6509,Z2642,Z2642⟩,⟨Z3306,Z7684,Z3306,Z3306⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4792 u8 8) u48 48),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1854,(R Z5475 u22 22),Z1854,Z1854⟩,⟨Z2798,Z6698,Z2798,Z2798⟩,⟨Z3550,Z7834,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1244,(R Z5005 u48 48),Z1244,Z1244⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R Z5847 u48 48) u56 56),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R u121 Z2979 121),Z6973,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4212,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1430 91),(R Z5177 u48 48),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2431,Z6091,Z2431,Z2431⟩,⟨Z3202,Z7367,Z3202,Z3202⟩⟩,⟨⟨Z691,(R Z4624 u48 48),Z691,Z691⟩,⟨(R u91 Z1580 91),(R Z5374 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2681,Z6582,Z2681,Z2681⟩,⟨Z3339,(R Z7711 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z1006,(R Z4813 u8 8),Z1006,Z1006⟩,⟨(R u101 Z1895 101),(R Z5545 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2836,Z6730,Z2836,Z2836⟩,Z3599⟩⟩,⟨⟨⟨Z184,Z3875,Z184,Z184⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5067,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),Z5954,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3089,(R Z7001 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u27 Z518 27),(R Z4328 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1503,(R Z5221 u22 22),Z1503,Z1503⟩,⟨(R u121 Z2532 121),Z6269,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3240,Z7395,Z3240,Z3240⟩⟩,⟨⟨(R u16 Z728 16),Z4704,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u16 Z1623 16),(R Z5420 u22 22),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2697,(R Z6610 u104 104),Z2697,Z2697⟩,⟨Z3408,(R Z7772 u104 104),Z3408,Z3408⟩⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R Z4845 u8 8) u56 56),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u37 Z1972 37),(R Z5673 u48 48),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2887,Z6826,Z2887,Z2887⟩,Z3644⟩⟩,⟨⟨⟨Z293,(R (R Z4012 u8 8) u36 36),Z293,Z293⟩,⟨(R u91 Z1380 91),(R Z5093 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2371,Z6018,Z2371,Z2371⟩,⟨(R u121 Z3137 121),Z7025,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z4444 u48 48),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1530,(R Z5313 u22 22),Z1530,Z1530⟩,⟨(R (R Z2592 u82 82) u98 98),(R Z6463 u104 104),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨(R (R Z3288 u48 48) u56 56),(R Z7662 u104 104),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R Z4753 u8 8) u22 22),(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5453 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6654,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3489,(R Z7803 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u21 Z1149 21),(R (R (R Z4885 u8 8) u48 48) u56 56),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2086 u33 33),(R Z5736 u48 48),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 Z2928 57),Z6854,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31608 ok31608)
