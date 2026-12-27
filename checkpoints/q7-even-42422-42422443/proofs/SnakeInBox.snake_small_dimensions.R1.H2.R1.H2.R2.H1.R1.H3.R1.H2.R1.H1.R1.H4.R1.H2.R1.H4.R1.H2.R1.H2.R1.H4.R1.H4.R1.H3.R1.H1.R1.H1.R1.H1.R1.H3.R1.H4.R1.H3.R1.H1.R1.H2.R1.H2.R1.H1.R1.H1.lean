import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s26610 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307491728326696) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 9297996777246626889772) (lf 95119098552453) (lf 95119098552453)) (node (lf 1744981) (lf 7231862345302922264590) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 900803497552822404) (lf 126457260564582) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228243471) (lf 9298167936022699835476) (lf 4228243471) (lf 4228243471)) (node (lf 1135030266232520916) (lf 8117414157129253093408) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023611969)) (node (node (lf 10805780617) (lf 105564391079976) (lf 10805780617) (lf 10805780617)) (node (lf 94905178124558541550665754) (lf 12013797408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1062975421309026468) (lf 3309885)) (node (node (lf 86441664369572064459407374) (lf 8265105198911463276568) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 8781650052977196253192) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 3359103))) (node (node (node (lf 1204363) (lf 1008900883859898412) (lf 1204363) (lf 1204363)) (node (lf 11342766243) (lf 1026930677881012270) (lf 11342766243) (lf 11342766243)) (node (lf 135254360342678) (lf 8707745986390446866446) (lf 135254360342678) (lf 135254360342678)) (lf 17114816731)) (node (node (lf 94568470126730) (lf 1035951072684589152) (lf 94568470126730) (lf 94568470126730)) (node (lf 1482805) (lf 9298240000213807661152) (lf 1482805) (lf 1482805)) (node (lf 123710025162911) (lf 7231970443788607258660) (lf 123710025162911) (lf 123710025162911)) (lf 3383707)) (node (node (lf 120409073901723) (lf 136351119769646) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860077) (lf 15839158380) (lf 68723570860077) (lf 68723570860077)) (lf 8121098343) (lf 3293511)) (node (node (lf 7010483411371519295630) (lf 8264916056523206393896) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1859779) (lf 8117288045344570212364) (lf 1859779) (lf 1859779)) (lf 1974385) (lf 12080734260))) (node (node (node (lf 13221568645) (lf 1116999922052169780) (lf 13221568645) (lf 13221568645)) (node (lf 92919873962120) (lf 1135017070146060352) (lf 92919873962120) (lf 92919873962120)) (node (lf 1794139) (lf 8707601877799440515098) (lf 1794139) (lf 1794139)) (lf 139104664527069)) (node (node (lf 14295441555) (lf 1144040762276560998) (lf 14295441555) (lf 14295441555)) (node (lf 1564851) (lf 806222407751811080) (lf 1564851) (lf 1564851)) (node (lf 70925010329633) (lf 129755526299716) (lf 70925010329633) (lf 70925010329633)) (lf 3260687)) (node (node (lf 51131384569869) (lf 16913072252) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 1112519964743286878) (lf 139101174472885) (lf 139101174472885)) (lf 909419) (lf 3277149)) (node (node (lf 10625756967207516209176) (lf 1035937876733116456) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 13490487432) (lf 9396289548) (lf 13490487432) (lf 13490487432)) (lf 2023635) (lf 16107266160))) (node (node (node (lf 10134560903) (lf 963877535526600768) (lf 10134560903) (lf 10134560903)) (node (lf 7315234829) (lf 1117010368754810966) (lf 7315234829) (lf 7315234829)) (node (lf 68725987057693) (lf 8707854079378573721626) (lf 68725987057693) (lf 68725987057693)) (lf 140204578824415)) (node (node (lf 2080579607) (lf 123155503644696) (lf 2080579607) (lf 2080579607)) (node (lf 8120705081) (lf 1071933685114978316) (lf 8120705081) (lf 8120705081)) (node (lf 15504007331) (lf 882808889648119868) (lf 15504007331) (lf 15504007331)) (lf 3326245)) (node (node (lf 14832378013) (lf 136354743648356) (lf 14832378013) (lf 14832378013)) (node (lf 4362592287) (lf 90169080578056) (lf 4362592287) (lf 4362592287)) (lf 13429788193594314358828) (lf 3342701)) (node (node (lf 11208532131) (lf 8486529186987256873000) (lf 11208532131) (lf 11208532131)) (node (lf 7449731087) (lf 6936669404126758780942) (lf 7449731087) (lf 7449731087)) (lf 16712114389) (lf 963856091493089308)))) (node (node (node (node (lf 286727) (lf 1080971124227833896) (lf 286727) (lf 286727)) (node (lf 99517413499013) (lf 9371810775139363586092) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510330785989) (lf 103363622961166) (lf 121510330785989) (lf 121510330785989)) (lf 136905708437688)) (node (node (lf 900812294652502148) (lf 138551888470140) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131404458745999) (lf 9150593984532266614870) (lf 131404458745999) (lf 131404458745999)) (node (lf 1135030266232471708) (lf 882793496485330976) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926889525345)) (node (node (lf 828750302635278472) (lf 126455112319016) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126004373065261234) (lf 12013830180) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1892455) (lf 3440961)) (node (node (lf 122606352326811) (lf 9150620972045170425880) (lf 122606352326811) (lf 122606352326811)) (node (lf 96718788228421268288241696) (lf 78074720927756) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 140203907735787) (lf 3211649))) (node (node (node (lf 1597587) (lf 1116987274916986924) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 9150611976940543574062) (lf 11745419427) (lf 11745419427)) (node (lf 5839167513) (lf 8781641049076476379150) (lf 5839167513) (lf 5839167513)) (lf 2072701)) (node (node (lf 9961593105864873598982) (lf 1135030260728823904) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 103916265447589) (lf 9372081019704308629600) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699579551) (lf 8707745998485074772004) (lf 140202699579551) (lf 140202699579551)) (lf 3260681)) (node (node (lf 8043618171440365453450) (lf 138550545711156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 16577839214) (lf 68723839311917) (lf 68723839311917)) (lf 7584129065) (lf 3244363)) (node (node (lf 8191210140627843072142) (lf 9150359772062875484200) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 178127595151364) (lf 720652914783420428) (lf 178127595151364) (lf 178127595151364)) (lf 8657969261) (lf 12886040640))) (node (node (node (lf 1351813) (lf 878307492936286266) (lf 1351813) (lf 1351813)) (node (lf 7181033517) (lf 8855446067257749012544) (lf 7181033517) (lf 7181033517)) (node (lf 14967087323) (lf 122056126218266) (lf 14967087323) (lf 14967087323)) (lf 1139548161054703836)) (node (node (lf 10537345157) (lf 1135039060579942512) (lf 10537345157) (lf 10537345157)) (node (lf 1564823) (lf 9127780360) (lf 1564823) (lf 1564823)) (node (lf 8657838113) (lf 129757136912476) (lf 8657838113) (lf 8657838113)) (lf 3277083)) (node (node (lf 10805813403) (lf 131955623329876) (lf 10805813403) (lf 10805813403)) (node (lf 103915996946589) (lf 78074452492296) (lf 103915996946589) (lf 103915996946589)) (lf 16040943843) (lf 3211615)) (node (node (lf 106113677910169) (lf 1144024267790204968) (lf 106113677910169) (lf 106113677910169)) (node (lf 181426532859982) (lf 8117450174931155845132) (lf 181426532859982) (lf 181426532859982)) (lf 2056371) (lf 16912572540))) (node (node (node (lf 747680011046158471) (lf 1035935129564659776) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 59927477723149) (lf 1117018065336205412) (lf 59927477723149) (lf 59927477723149)) (node (lf 12839492374438441861148) (lf 8781713113267584204826) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1148555360443547838)) (node (node (lf 10671562903) (lf 94568469331996) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 1112477078420455438) (lf 12416622745) (lf 12416622745)) (node (lf 7315693605) (lf 8707854102468317904964) (lf 7315693605) (lf 7315693605)) (lf 3326251)) (node (node (lf 12684861581) (lf 139654083887216) (lf 12684861581) (lf 12684861581)) (node (lf 8523341883) (lf 120955406614536) (lf 8523341883) (lf 8523341883)) (lf 139104127639781) (lf 3285391)) (node (node (lf 1351717) (lf 9150620980841263448104) (lf 1351717) (lf 1351717)) (node (lf 1966280) (lf 8707556835206096961550) (lf 1966280) (lf 1966280)) (lf 16980549813) (lf 1135014318951071772)))) (node (node (node (node (lf 1138821) (lf 1144021519011135528) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 8855401020266358947884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14832804037) (lf 129751902421006) (lf 14832804037) (lf 14832804037)) (lf 8523849851)) (node (node (lf 1155085) (lf 1117009265149542484) (lf 1155085) (lf 1155085)) (node (lf 130854635823246) (lf 9371981935014948159574) (lf 130854635823246) (lf 130854635823246)) (node (lf 69825498701855) (lf 1062937481580478496) (lf 69825498701855) (lf 69825498701855)) (lf 70926621089857)) (node (node (lf 32437673615379) (lf 13423181868) (lf 32437673615379) (lf 32437673615379)) (node (lf 1548349) (lf 16577429564) (lf 1548349) (lf 1548349)) (lf 135255904018658) (lf 3227973)) (node (node (lf 122606352326799) (lf 6862963500321660567580) (lf 122606352326799) (lf 122606352326799)) (node (lf 869299194305118368) (lf 8117261023746805940236) (lf 869299194305118368) (lf 869299194305118368)) (lf 140203907735727) (lf 10470121500))) (node (node (node (lf 2483101701) (lf 1144021519279570988) (lf 2483101701) (lf 2483101701)) (node (lf 15503515783) (lf 8265006135112823734324) (lf 15503515783) (lf 15503515783)) (node (lf 8120967253) (lf 1062927585975828494) (lf 8120967253) (lf 8120967253)) (lf 70926889492541)) (node (node (lf 783713206178758790) (lf 1035953271707844708) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16443220149) (lf 9298240002412830916708) (lf 16443220149) (lf 16443220149)) (node (lf 1144037465621446814) (lf 107764756545596) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3195149)) (node (node (lf 33537319477275) (lf 123158187999296) (lf 33537319477275) (lf 33537319477275)) (node (lf 95509714830349899919622172) (lf 2023552) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1621357445350457384) (lf 3162451)) (node (node (lf 35736342749213) (lf 900818892795314216) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907571875973) (lf 8781388846397831544844) (lf 125907571875973) (lf 125907571875973)) (lf 111830139851395718072385586) (lf 14228217940))) (node (node (node (lf 1006706695) (lf 1080966174479351866) (lf 1006706695) (lf 1006706695)) (node (lf 1342130966965370924) (lf 9150620994035402981440) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14967070931) (lf 7231970438291049119770) (lf 14967070931) (lf 14967070931)) (lf 9335178535360133824700)) (node (node (lf 14295670937) (lf 1144050654123114616) (lf 14295670937) (lf 14295670937)) (node (lf 2023575) (lf 9395658764) (lf 2023575) (lf 2023575)) (node (lf 15101304993) (lf 130856782774366) (lf 15101304993) (lf 15101304993)) (lf 3490079)) (node (node (lf 10537361549) (lf 131955757547606) (lf 10537361549) (lf 10537361549)) (node (lf 7084401006900703232156) (lf 84671522357256) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 59930565189677) (lf 3514795)) (node (node (lf 123708011454621) (lf 9150539916047970631720) (lf 123708011454621) (lf 123708011454621)) (node (lf 1794187) (lf 8707854071681992327180) (lf 1794187) (lf 1794187)) (lf 9224480056518695862450) (lf 702645114081869848))) (node (node (node (lf 9740061028098481635332) (lf 1116999922857476160) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 1135043458961997944) (lf 130304812884109) (lf 130304812884109)) (node (lf 139103322218715) (lf 8781388857392947822624) (lf 139103322218715) (lf 139103322218715)) (lf 70927023841393)) (node (node (lf 14429642899) (lf 125354795368476) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 12013649934) (lf 16711688377) (lf 16711688377)) (node (lf 130307497681061) (lf 999906878006476868) (lf 130307497681061) (lf 130307497681061)) (lf 3359031)) (node (node (lf 8117414157133615939724) (lf 900814493674995736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953575583) (lf 9127854088) (lf 12953575583) (lf 12953575583)) (lf 132507057823917) (lf 3506547)) (node (node (lf 55528894341157) (lf 900815594528817196) (lf 55528894341157) (lf 55528894341157)) (node (lf 12470404365078758055954) (lf 6936696425724523053070) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 2023543) (lf 1008893187278503966)))) (node (node (node (node (lf 1138823) (lf 864785695783780396) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 9371972904725949218860) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 8117414147233648443406) (lf 1761367) (lf 1761367)) (lf 16980599019)) (node (node (lf 1206988891270258692) (lf 1080981571400237142) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1482931) (lf 9150621011627589025888) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424395685918) (lf 122056797306916) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 116061638501487749844697152)) (node (node (lf 10404369013426366930962) (lf 136350985551916) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311931) (lf 16577691740) (lf 68723839311931) (lf 68723839311931)) (lf 1108016365720846502) (lf 3162439)) (node (node (lf 122606218076303) (lf 1117002669220626460) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115624272032) (lf 693631317019148300) (lf 106115624272032) (lf 106115624272032)) (lf 1080995317913796782) (lf 13087604776))) (node (node (node (lf 4630814725) (lf 1135014320159031342) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 9298023806540972556346) (lf 92919941079177) (lf 92919941079177)) (node (lf 1549304248956272724) (lf 8707583863400931000346) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 114852675792889672658419772)) (node (node (lf 10403111059) (lf 1144039662764933220) (lf 10403111059) (lf 10403111059)) (node (lf 1564857) (lf 9372063014101892137072) (lf 1564857) (lf 1564857)) (node (lf 70925010329693) (lf 130854501072956) (lf 70925010329693) (lf 70925010329693)) (lf 3326221)) (node (node (lf 51131384569883) (lf 139650862661696) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021045) (lf 1071977669606621276) (lf 139100906021045) (lf 139100906021045)) (lf 1925227) (lf 3277145)) (node (node (lf 35736342732825) (lf 8265006128515753967656) (lf 35736342732825) (lf 35736342732825)) (node (lf 179227241136206) (lf 120955675049996) (lf 179227241136206) (lf 179227241136206)) (lf 2007251) (lf 15033524320))) (node (node (node (lf 122887) (lf 1135009370007896122) (lf 122887) (lf 122887)) (node (lf 3020201997) (lf 9298276011418640646208) (lf 3020201997) (lf 3020201997)) (node (lf 16846119067) (lf 8191237158922709663770) (lf 16846119067) (lf 16846119067)) (lf 70927023726687)) (node (node (lf 954862087519273106) (lf 92369177608216) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 3825639449) (lf 1062926485121556492) (lf 3825639449) (lf 3825639449)) (node (lf 15504023779) (lf 15972958318) (lf 15504023779) (lf 15504023779)) (lf 3178789)) (node (node (lf 121506572230797) (lf 138553498501216) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298010295745849426076) (lf 8781343808202534502408) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13429788193594314408036) (lf 3195245)) (node (node (lf 1008911880453079196) (lf 8486511172588747358248) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 909391) (lf 8781650055176219508748) (lf 909391) (lf 909391)) (lf 8389566517) (lf 1080971123154092056))) (node (node (node (lf 110512261111943) (lf 1144021520621748288) (lf 110512261111943) (lf 110512261111943)) (node (lf 129754989961356) (lf 8855401042256591503444) (lf 129754989961356) (lf 129754989961356)) (node (lf 139103322218709) (lf 122056528871456) (lf 139103322218709) (lf 139103322218709)) (lf 70927023808609)) (node (node (lf 1677910025) (lf 131951999451166) (lf 1677910025) (lf 1677910025)) (node (lf 9150449853405299277976) (lf 12013748250) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307497435301) (lf 8781713149551467921500) (lf 130307497435301) (lf 130307497435301)) (lf 3522871)) (node (node (lf 52229017165839) (lf 1117002668952191000) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325179) (lf 8707854069482969071624) (lf 17114325179) (lf 17114325179)) (lf 1080994218402152620) (lf 3187075)) (node (node (lf 125905424130211) (lf 7084387488397454164012) (lf 125905424130211) (lf 125905424130211)) (node (lf 14698602707) (lf 8707583856803861233678) (lf 14698602707) (lf 14698602707)) (lf 2040055) (lf 1134993976845107230))))) (node (node (node (node (node (lf 155653) (lf 109964250382376) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 8412580083304722071596) (lf 125905692598437) (lf 125905692598437)) (node (lf 6241820755) (lf 8117306060842591354894) (lf 6241820755) (lf 6241820755)) (lf 1056889)) (node (node (lf 900812293645844612) (lf 131954818703472) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468943) (lf 8412724221582542372950) (lf 7449468943) (lf 7449468943)) (node (lf 1008927827197329564) (lf 8781496943784004911136) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70926889590897)) (node (node (lf 12416458905) (lf 116559507521576) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 16577200160) (lf 105016045559963) (lf 105016045559963)) (lf 1099004218327990436) (lf 3350935)) (node (node (lf 88521357615255) (lf 9150548914451132366872) (lf 88521357615255) (lf 88521357615255)) (node (lf 70922862567457) (lf 8781713103371979554824) (lf 70922862567457) (lf 70922862567457)) (lf 110621361578709332567834702) (lf 3383707))) (node (node (node (lf 1335435) (lf 1008913530458210348) (lf 1335435) (lf 1335435)) (node (lf 11745435815) (lf 1035937877135769646) (lf 11745435815) (lf 11745435815)) (node (lf 135254830145686) (lf 8781532962685419290638) (lf 135254830145686) (lf 135254830145686)) (lf 17114816699)) (node (node (lf 1171471) (lf 1080987068958376032) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 9372026976508780085344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202833862815) (lf 8781496945983028166692) (lf 140202833862815) (lf 140202833862815)) (lf 3178761)) (node (node (lf 6862900449933387776138) (lf 139649654702126) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860061) (lf 16577822828) (lf 68723570860061) (lf 68723570860061)) (lf 7584145449) (lf 3342663)) (node (node (lf 8191075032088930599054) (lf 8412490009113151242280) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 8191075021639542636556) (lf 1613893) (lf 1613893)) (lf 7584211053) (lf 13087703092))) (node (node (node (lf 1155205) (lf 1135014320561684532) (lf 1155205) (lf 1155205)) (node (lf 101166412513416) (lf 8486457142587358347328) (lf 101166412513416) (lf 101166412513416)) (node (lf 6376104027) (lf 103364428267546) (lf 6376104027) (lf 6376104027)) (lf 139104664527037)) (node (node (lf 12147990675) (lf 1117024658312331376) (lf 12147990675) (lf 12147990675)) (node (lf 1466535) (lf 1112467182413004808) (lf 1466535) (lf 1466535)) (node (lf 8657838173) (lf 130855037943876) (lf 8657838173) (lf 8657838173)) (lf 3326223)) (node (node (lf 10478020867438799962124) (lf 17047289982) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 106115557073053) (lf 135805658988654) (lf 106115557073053) (lf 106115557073053)) (lf 16040960235) (lf 3293533)) (node (node (lf 88521357631641) (lf 1080973873006903336) (lf 88521357631641) (lf 88521357631641)) (node (lf 745551) (lf 7231970430594467725324) (lf 745551) (lf 745551)) (lf 2023603) (lf 16107724912))) (node (node (node (lf 11208302727) (lf 1008911878976176192) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 1144031966519083094) (lf 33538124849165) (lf 33538124849165)) (node (lf 68725718556701) (lf 8781641055673546145818) (lf 68725718556701) (lf 68725718556701)) (lf 140203773386943)) (node (node (lf 5838675991) (lf 126454038577176) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 1112519959240359948) (lf 8120639513) (lf 8120639513)) (node (lf 8634112179769926238370) (lf 8707854098070271393852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162411)) (node (node (lf 103914654638221) (lf 136354877866086) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523358271) (lf 8781388844198808289288) (lf 8523358271) (lf 8523358271)) (lf 132507057873125) (lf 3162479)) (node (node (lf 15235063971) (lf 8855464068462118993960) (lf 15235063971) (lf 15235063971)) (node (lf 16175079625) (lf 7231817309306648477710) (lf 16175079625) (lf 16175079625)) (lf 16712114357) (lf 1008892087766876188)))) (node (node (node (node (lf 286739) (lf 1116985075893731368) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 963880282963492908) (lf 125906229502117) (lf 125906229502117)) (node (lf 14832804051) (lf 107761669537806) (lf 14832804051) (lf 14832804051)) (lf 136905708437688)) (node (node (lf 1155211) (lf 139651400097918) (lf 1155211) (lf 1155211)) (node (lf 104465350049934) (lf 9371954913417183887446) (lf 104465350049934) (lf 104465350049934)) (node (lf 1826911) (lf 8707854082677108604960) (lf 1826911) (lf 1826911)) (lf 70926889525313)) (node (node (lf 1269787) (lf 131952670539816) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 16577232932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 843875) (lf 3547567)) (node (node (lf 88521357582479) (lf 9372062965723380514840) (lf 88521357582479) (lf 88521357582479)) (node (lf 11806492703664705568800) (lf 5903651734897633214476) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 132507192090799) (lf 3309953))) (node (node (node (lf 1597603) (lf 1116999921515298860) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 7084387492795500675124) (lf 15503515811) (lf 15503515811)) (node (lf 8120967255) (lf 8707863079980758712334) (lf 8120967255) (lf 8120967255)) (lf 70926889607277)) (node (node (lf 86871016292486) (lf 1135030264486920288) (lf 86871016292486) (lf 86871016292486)) (node (lf 12685090997) (lf 8855473108646722584676) (lf 12685090997) (lf 12685090997)) (node (lf 1144037465621479638) (lf 8781532974780047196196) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3293449)) (node (node (lf 8043618172539877081226) (lf 105565599039546) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311901) (lf 1048627) (lf 68723839311901) (lf 68723839311901)) (lf 8120999977) (lf 3260747)) (node (node (lf 8191210140077751713934) (lf 9297933724652820332584) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1459221260487139332) (lf 90169349013516) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 1657395039200723052) (lf 13087801408))) (node (node (node (lf 1613957) (lf 109964250529850) (lf 1613957) (lf 1613957)) (node (lf 7181131821) (lf 9150593972437638709312) (lf 7181131821) (lf 7181131821)) (node (lf 14832853203) (lf 129752707727386) (lf 14832853203) (lf 14832853203)) (lf 1139548161054703804)) (node (node (lf 12147990681) (lf 1144046259834699888) (lf 12147990681) (lf 12147990681)) (node (lf 2023615) (lf 16577003528) (lf 2023615) (lf 2023615)) (node (lf 15101321437) (lf 130856648556636) (lf 15101321437) (lf 15101321437)) (lf 3326235)) (node (node (lf 88521223397517) (lf 136353669906516) (lf 88521223397517) (lf 88521223397517)) (node (lf 139100905971885) (lf 8117206978352254140424) (lf 139100905971885) (lf 139100905971885)) (lf 16846282987) (lf 3244383)) (node (node (lf 123705863954585) (lf 7896161319033439420456) (lf 123705863954585) (lf 123705863954585)) (node (lf 1794243) (lf 8707745985290935238668) (lf 1794243) (lf 1794243)) (lf 1859795) (lf 16913031292))) (node (node (node (lf 1122313) (lf 1080969473014235200) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 1080990367828803686) (lf 103915460010125) (lf 103915460010125)) (node (lf 12839492372788973043740) (lf 1071941382300352538) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1148553160883421374)) (node (node (lf 10268893319) (lf 105563585773596) (lf 10268893319) (lf 10268893319)) (node (lf 16711622837) (lf 738668407637180430) (lf 16711622837) (lf 16711622837)) (node (lf 6778560549) (lf 8781641078763290329156) (lf 6778560549) (lf 6778560549)) (lf 3440943)) (node (node (lf 14832345229) (lf 138555109113976) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 122054918258696) (lf 8523341855) (lf 8523341855)) (lf 130307900350637) (lf 3309935)) (node (node (lf 29140078370853) (lf 9150666016837537234984) (lf 29140078370853) (lf 29140078370853)) (node (lf 1966304) (lf 8781343811501069385742) (lf 1966304) (lf 1966304)) (lf 16443547861) (lf 864777999202385950)))) (node (node (node (node (lf 1204357) (lf 878300894926897196) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 9150593961442522431532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16443482325) (lf 130851414065166) (lf 16443482325) (lf 16443482325)) (lf 8389615675)) (node (node (lf 147336437276676) (lf 1117009268907638868) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071961176664227982) (lf 9150666042126304673878) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 69825364418591) (lf 103365099356196) (lf 69825364418591) (lf 69825364418591)) (lf 70926620958785)) (node (node (lf 10404224882845128286226) (lf 117659287601196) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738222026805) (lf 13154803780) (lf 35738222026805) (lf 35738222026805)) (lf 1108016365720846502) (lf 3260741)) (node (node (lf 122608365609119) (lf 9150359765465805717532) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115624304824) (lf 8191048000041778364428) (lf 106115624304824) (lf 106115624304824)) (lf 140203773485231) (lf 13087506460))) (node (node (node (lf 4630585349) (lf 878307492130979886) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 9298023803242437673012) (lf 1384489) (lf 1384489)) (node (lf 6510256153) (lf 87971265249306) (lf 6510256153) (lf 6510256153)) (lf 70926889361469)) (node (node (lf 1237139) (lf 1080989267981631588) (lf 1237139) (lf 1237139)) (node (lf 9002857885867424759972) (lf 9150666050922397696102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1144036915530088606) (lf 120958896275516) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3244301)) (node (node (lf 51129505521691) (lf 131954281152576) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115557187765) (lf 1112519962998456388) (lf 106115557187765) (lf 106115557187765)) (lf 1621361843396968488) (lf 3195219)) (node (node (lf 53328528793629) (lf 900822191330246696) (lf 53328528793629) (lf 53328528793629)) (node (lf 954873085387358340) (lf 738667313292935180) (lf 954873085387358340) (lf 954873085387358340)) (lf 2023669) (lf 14228676692))) (node (node (node (lf 1543577607) (lf 1080971125435793466) (lf 1543577607) (lf 1543577607)) (node (lf 1342130966965354530) (lf 9150666030031676768320) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 16846151899) (lf 8117414153830718210074) (lf 16846151899) (lf 16846151899)) (lf 1139544861982818492)) (node (node (lf 14295670941) (lf 1144050657881211000) (lf 14295670941) (lf 14295670941)) (node (lf 9076653869361316282518) (lf 12013633548) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709958095008) (lf 14899216478) (lf 123709958095008) (lf 123709958095008)) (lf 3178785)) (node (node (lf 12684861595) (lf 136353804124246) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401697964) (lf 6936669400828223897608) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 68726792478765) (lf 3178857)) (node (node (lf 123708011454617) (lf 8265105207707556298792) (lf 123708011454617) (lf 123708011454617)) (node (lf 1925259) (lf 8781641047976964751372) (lf 1925259) (lf 1925259)) (lf 8389599349) (lf 878307490654584856))) (node (node (node (lf 1188972293469052934) (lf 1135012668542779456) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 103365704188044) (lf 1144050658216755320) (lf 103365704188044) (lf 103365704188044)) (node (lf 123709890977949) (lf 103364830920736) (lf 123709890977949) (lf 123709890977949)) (lf 70927023841377)) (node (node (lf 10671546503) (lf 136349911810076) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 9530433550) (lf 12416524441) (lf 12416524441)) (node (lf 125909316706469) (lf 1071964472044535876) (lf 125909316706469) (lf 125909316706469)) (lf 3408183)) (node (node (lf 1302559) (lf 963880281621315608) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 8117414143935113560072) (lf 17114341567) (lf 17114341567)) (lf 139104396091565) (lf 3539315)) (node (node (lf 88255274378863047984037892) (lf 6862999537914772619308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430150867) (lf 7231844330904412749838) (lf 14430150867) (lf 14430150867)) (lf 991351) (lf 1080971123556745246)))) (node (node (node (node (lf 1204359) (lf 878307491996762156) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 9298276000423524368428) (lf 3154452519) (lf 3154452519)) (node (lf 778327) (lf 8781496933888400261134) (lf 778327) (lf 778327)) (lf 16980599003)) (node (node (lf 774704907278172292) (lf 1117010368419266646) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1532083) (lf 9298194964217533874272) (lf 1532083) (lf 1532083)) (node (lf 140202833862875) (lf 129753378816036) (lf 140202833862875) (lf 140202833862875)) (lf 3162371)) (node (node (lf 102815008792731) (lf 138550008840236) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504365) (lf 14899634270) (lf 33539064504365) (lf 33539064504365)) (lf 7584145509) (lf 3211591)) (node (node (lf 122608365592731) (lf 8265105201110486532124) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115490054304) (lf 6051252709085342334988) (lf 106115490054304) (lf 106115490054304)) (lf 1144046262788374702) (lf 11543863340))) (node (node (node (lf 9463472261) (lf 1008913530995081268) (lf 9463472261) (lf 9463472261)) (node (lf 101716168319113) (lf 1035937877941076026) (lf 101716168319113) (lf 101716168319113)) (node (lf 1549291054145634328) (lf 90170288537626) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 139105067180253)) (node (node (lf 14161240211) (lf 1080990367493259366) (lf 14161240211) (lf 14161240211)) (node (lf 1515687) (lf 9372081028500401651824) (lf 1515687) (lf 1515687)) (node (lf 53332690051105) (lf 12617515068) (lf 53332690051105) (lf 53332690051105)) (lf 3162383)) (node (node (lf 33537319477261) (lf 14362935382) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021037) (lf 1112519964609069148) (lf 139100906021037) (lf 139100906021037)) (lf 7449976939) (lf 3178845)) (node (node (lf 53330676293657) (lf 954873083440300072) (lf 53330676293657) (lf 53330676293657)) (node (lf 179226167328774) (lf 122055186694156) (lf 179226167328774) (lf 179226167328774)) (lf 2007219) (lf 15033983072))) (node (node (node (lf 188423) (lf 1144021520219095098) (lf 188423) (lf 188423)) (node (lf 7315234853) (lf 9372062987713613070400) (lf 7315234853) (lf 7315234853)) (node (lf 9224371956933029675162) (lf 8781532969282489057306) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70927023595583)) (node (node (lf 954862087250788484) (lf 94568200896536) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8120639541) (lf 1062926485860220940) (lf 8120639541) (lf 8120639541)) (node (lf 15772459235) (lf 8117450201319434911804) (lf 15772459235) (lf 15772459235)) (lf 3195173)) (node (node (lf 121508719730843) (lf 139653010145376) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808193998979228) (lf 87970057289736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13429734148749317144620) (lf 3244397)) (node (node (lf 1008911880453079192) (lf 9150593959243499175976) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 647183) (lf 8781713105571002810380) (lf 647183) (lf 647183)) (lf 7852564533) (lf 1116999920173121560))) (node (node (node (lf 110511187370117) (lf 116561655914580) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062952877763625100) (lf 9150548947436481200212) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709890928797) (lf 129753110380576) (lf 123709890928797) (lf 123709890928797)) (lf 70927023808577)) (node (node (lf 2214797321) (lf 136350046027806) (lf 2214797321) (lf 2214797321)) (node (lf 1531963) (lf 16577151002) (lf 1531963) (lf 1531963)) (node (lf 134705543946405) (lf 8781713150650979549278) (lf 134705543946405) (lf 134705543946405)) (lf 3359035)) (node (node (lf 17044242358287) (lf 7896161310237346398232) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 8781641045777941495816) (lf 12819226783) (lf 12819226783)) (lf 1135039063399415980) (lf 3219847)) (node (node (lf 99517413499043) (lf 8264979109117012951084) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430134419) (lf 8781370833098833657870) (lf 14430134419) (lf 14430134419)) (lf 2089207) (lf 1144001176099864606))))) (node (node (node (node (node (lf 286725) (lf 1008913530189774888) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 9150449846254446313516) (lf 125906229469349) (lf 125906229469349)) (node (lf 6241820741) (lf 8191093037137563779086) (lf 6241820741) (lf 6241820741)) (lf 16712122612)) (node (node (lf 7379454317793297612932) (lf 136352864755832) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142328850567594819598) (lf 8486511197877514797142) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1135030266232520860) (lf 8117450185926272122912) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70926889590881)) (node (node (lf 12416393353) (lf 117659019165736) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 98417029152800) (lf 138001394393243) (lf 138001394393243)) (lf 9003074083391570215076) (lf 3375425)) (node (node (lf 88521357615247) (lf 8486511163792654336024) (lf 88521357615247) (lf 88521357615247)) (node (lf 11806208975238779568160) (lf 1062924287440945160) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 110620845065368920025317422) (lf 3441023))) (node (node (node (lf 1597579) (lf 1026927928967725100) (lf 1597579) (lf 1597579)) (node (lf 11342766215) (lf 1117002670428586030) (lf 11342766215) (lf 11342766215)) (node (lf 6510272597) (lf 882783600880680974) (lf 6510272597) (lf 6510272597)) (lf 16846250171)) (node (node (lf 1216014782356905990) (lf 1117015862219309152) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11363716799950966136882) (lf 9298276029010826690656) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122610245099679) (lf 8117450188125295378468) (lf 122610245099679) (lf 122610245099679)) (lf 3211529)) (node (node (lf 8043492070650799079562) (lf 102266661453876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738221977645) (lf 15972810803) (lf 35738221977645) (lf 35738221977645)) (lf 8121016361) (lf 3162443)) (node (node (lf 8191210140627843104918) (lf 8486276985408123666472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 178127595274309) (lf 8707583855704349605900) (lf 178127595274309) (lf 178127595274309)) (lf 70926084202605) (lf 12483387450))) (node (node (node (lf 11074117765) (lf 1144021519816441908) (lf 11074117765) (lf 11074117765)) (node (lf 101166412497032) (lf 8486466149786613104704) (lf 101166412497032) (lf 101166412497032)) (node (lf 6241869851) (lf 107762474844186) (lf 6241869851) (lf 6241869851)) (lf 139104664395965)) (node (node (lf 14295474323) (lf 1117024662070427760) (lf 14295474323) (lf 14295474323)) (node (lf 1466519) (lf 9127223304) (lf 1466519) (lf 1466519)) (node (lf 6510321697) (lf 13154385988) (lf 6510321697) (lf 6510321697)) (lf 3162395)) (node (node (lf 10478164998020239958042) (lf 117661971955796) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139101174472877) (lf 76974940848136) (lf 139101174472877) (lf 139101174472877)) (lf 15906726115) (lf 3342685)) (node (node (lf 106113677910173) (lf 1117002670025932840) (lf 106113677910173) (lf 106113677910173)) (node (lf 876623) (lf 8117414146134136815628) (lf 876623) (lf 876623)) (lf 2056419) (lf 16644137080))) (node (node (node (lf 10134610055) (lf 1008913531800387648) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723173) (lf 1117015866312949856) (lf 59927477723173) (lf 59927477723173)) (node (lf 12839492374438441861204) (lf 990876589007536154) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1148555360443678942)) (node (node (lf 5838725143) (lf 131951596797976) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 693632411363393550) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 8781641074365243818044) (lf 1876069) (lf 1876069)) (lf 3195179)) (node (node (lf 121506840682637) (lf 136355548954736) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228341807) (lf 103363220307976) (lf 4228341807) (lf 4228341807)) (lf 139104396091627) (lf 3211631)) (node (node (lf 15235080355) (lf 9150611973642008690728) (lf 15235080355) (lf 15235080355)) (node (lf 16107962568) (lf 8117261024846317568014) (lf 16107962568) (lf 16107962568)) (lf 16980549861) (lf 1116978478823964700)))) (node (node (node (node (lf 1161947396767268868) (lf 1116999921246863400) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 6641602578041397330052) (lf 1117002670294368300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295916741) (lf 120955809267726) (lf 14295916741) (lf 14295916741)) (lf 16712122552)) (node (node (lf 1171595) (lf 1008922877850550356) (lf 1171595) (lf 1171595)) (node (lf 130854635823270) (lf 8855473100950141190230) (lf 130854635823270) (lf 130854635823270)) (node (lf 69825498701911) (lf 8781641058972081029152) (lf 69825498701911) (lf 69825498701911)) (lf 70926889394241)) (node (node (lf 32437673631771) (lf 136350717116456) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126003273486450842) (lf 882803944261713956) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 909415) (lf 3178821)) (node (node (lf 122606352326807) (lf 6862900449926877265948) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115691421857) (lf 84671790792716) (lf 106115691421857) (lf 106115691421857)) (lf 140203907735783) (lf 10201686040))) (node (node (node (lf 7158066364012550996100) (lf 1135014320024813612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419399) (lf 8264979113515059462196) (lf 11745419399) (lf 11745419399)) (node (lf 6510272537) (lf 8781650056275731136526) (lf 6510272537) (lf 6510272537)) (lf 68727732019293)) (node (node (lf 95667109314694) (lf 1144037459983581280) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416622757) (lf 9150621013826612281444) (lf 12416622757) (lf 12416622757)) (node (lf 1008928926708973726) (lf 8781641061171104284708) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3326217)) (node (node (lf 1286173) (lf 138550948364346) (lf 1286173) (lf 1286173)) (node (lf 68723570810925) (lf 1466496) (lf 68723570810925) (lf 68723570810925)) (lf 8121098281) (lf 3293515)) (node (node (lf 1318945) (lf 6641611585233067819048) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 7231862344203410636812) (lf 125908377215173) (lf 125908377215173)) (lf 16175194349) (lf 1638539))) (node (node (node (lf 13221798021) (lf 1008908580441292858) (lf 13221798021) (lf 13221798021)) (node (lf 1342104577880981538) (lf 9298167925027583557696) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16846135515) (lf 130852219371546) (lf 16846135515) (lf 16846135515)) (lf 1139548161054572732)) (node (node (lf 14295474329) (lf 1135043454868357240) (lf 14295474329) (lf 14295474329)) (node (lf 1368215) (lf 1112519958971924488) (lf 1368215) (lf 1368215)) (node (lf 123710025212065) (lf 14764998748) (lf 123710025212065) (lf 123710025212065)) (lf 3375389)) (node (node (lf 103914654638235) (lf 123159664394326) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100905971869) (lf 8781289765007005958152) (lf 139100905971869) (lf 139100905971869)) (lf 1126030764565946594) (lf 3277151)) (node (node (lf 123708011454623) (lf 8265096200508301541416) (lf 123708011454623) (lf 123708011454623)) (node (lf 1925315) (lf 8781532961585907662860) (lf 1925315) (lf 1925315)) (lf 1859763) (lf 17046790270))) (node (node (node (lf 1188963496369373188) (lf 1080971125838446656) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884133) (lf 1117019164847833190) (lf 130304812884133) (lf 130304812884133)) (node (lf 12839492374438441811996) (lf 90170691190816) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9408965512754617893054)) (node (node (lf 14429659287) (lf 116558702215196) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 738668412200583182) (lf 12953526441) (lf 12953526441)) (node (lf 59930162274341) (lf 990899678751719492) (lf 59930162274341) (lf 59930162274341)) (lf 3375413)) (node (node (lf 14832607389) (lf 139654620758136) (lf 14832607389) (lf 14832607389)) (node (lf 12953575611) (lf 129751499767816) (lf 12953575611) (lf 12953575611)) (lf 139104127639725) (lf 3408241)) (node (node (lf 55528357437477) (lf 9298275998224501112872) (lf 55528357437477) (lf 55528357437477)) (node (lf 16107962568) (lf 693632416530776078) (lf 16107962568) (lf 16107962568)) (lf 16443547829) (lf 878307491057238046)))) (node (node (node (node (lf 1335429) (lf 837764098019508268) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 8486529189186280128556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16443416773) (lf 9530507278) (lf 16443416773) (lf 16443416773)) (lf 8523833403)) (node (node (lf 147337511018500) (lf 1008923973604081750) (lf 147337511018500) (lf 147337511018500)) (node (lf 434227) (lf 9372062999808240975958) (lf 434227) (lf 434227)) (node (lf 105785658228184424664186958) (lf 107763145932836) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926084087873)) (node (node (lf 10404368998033204142098) (lf 123156845821996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026797) (lf 16577495108) (lf 35738222026797) (lf 35738222026797)) (lf 135255434215590) (lf 3293509)) (node (node (lf 87421577519247) (lf 9150449837458353291292) (lf 87421577519247) (lf 87421577519247)) (node (lf 869299194305118368) (lf 8707556834106585333772) (lf 869299194305118368) (lf 869299194305118368)) (lf 140203773452463) (lf 10604339230))) (node (node (node (lf 2483134469) (lf 1080971124630487086) (lf 2483134469) (lf 2483134469)) (node (lf 2751766537) (lf 9298167918430513791028) (lf 2751766537) (lf 2751766537)) (node (lf 8120868889) (lf 6936696432321592819738) (lf 8120868889) (lf 8120868889)) (lf 68727329366109)) (node (node (lf 1269907) (lf 1117018065000661092) (lf 1269907) (lf 1269907)) (node (lf 93696104730989123072213014) (lf 9372081023002843512934) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1843297) (lf 122058407919676) (lf 1843297) (lf 1843297)) (lf 3260685)) (node (node (lf 33537051025421) (lf 136352327729216) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187741) (lf 135802840416324) (lf 106115557187741) (lf 106115557187741)) (lf 1621361844068073512) (lf 3211609)) (node (node (lf 35736342749209) (lf 8412553059507934543912) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026930679425286276) (lf 103363488743436) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2056437) (lf 14362435670))) (node (node (node (lf 2617319431) (lf 1116994971498381370) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 9298239982621621616704) (lf 1417261) (lf 1417261)) (node (lf 14967070875) (lf 8707709964190497603610) (lf 14967070875) (lf 14967070875)) (lf 2089087)) (node (node (lf 810733705035399300) (lf 1144052853146370172) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1515577) (lf 9396215820) (lf 1515577) (lf 1515577)) (node (lf 6913040483) (lf 130857722298476) (lf 6913040483) (lf 6913040483)) (lf 3211553)) (node (node (lf 14832345243) (lf 131956428636256) (lf 14832345243) (lf 14832345243)) (node (lf 9298023808194401697948) (lf 8117261021547782684680) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 62129722662957) (lf 3309929)) (node (node (lf 864779649745649816) (lf 8486466136592473571368) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 128657491771530) (lf 990868892426141708) (lf 128657491771530) (lf 128657491771530)) (lf 8121131061) (lf 109964250251288))) (node (node (node (lf 1188972293469052932) (lf 1135014321366990912) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 129754989961380) (lf 1144052857240010876) (lf 129754989961380) (lf 129754989961380)) (node (lf 139103053766869) (lf 107762877497376) (lf 139103053766869) (lf 139103053766869)) (lf 70927023841345)) (node (node (lf 14429708439) (lf 13423067166) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 16577052686) (lf 16711622825) (lf 16711622825)) (node (lf 134706081079493) (lf 8707863122861712195676) (lf 134706081079493) (lf 134706081079493)) (lf 3424567)) (node (node (lf 18144022454287) (lf 1008916277895102488) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325103) (lf 8781532959386884407304) (lf 12819325103) (lf 12819325103)) (lf 139104127590573) (lf 3252619)) (node (node (lf 88255274414894044026257412) (lf 7084360466799689891884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14698586323) (lf 8117288046444081840142) (lf 14698586323) (lf 14698586323)) (lf 974951) (lf 1116979578335592478)))) (node (node (node (node (lf 1335431) (lf 109962706640940) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 9372062976718496792620) (lf 6912548903) (lf 6912548903)) (node (lf 135254830145746) (lf 8117450176030667472910) (lf 135254830145746) (lf 135254830145746)) (lf 16980598971)) (node (node (lf 85771370446980) (lf 1144031962425442390) (lf 85771370446980) (lf 85771370446980)) (node (lf 1466531) (lf 9371981940512506298464) (lf 1466531) (lf 1466531)) (node (lf 123710025195679) (lf 130852890460196) (lf 123710025195679) (lf 123710025195679)) (lf 3252619)) (node (node (lf 120407194837147) (lf 139649520484396) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504349) (lf 16577708126) (lf 33539064504349) (lf 33539064504349)) (lf 8121016421) (lf 3227975)) (node (node (lf 122606218043535) (lf 9150593952646429409308) (lf 122606218043535) (lf 122606218043535)) (node (lf 1614019) (lf 87970325725196) (lf 1614019) (lf 1614019)) (lf 1144046262788341934) (lf 13087637548))) (node (node (node (lf 1122437) (lf 1026927929504596020) (lf 1122437) (lf 1122437)) (node (lf 828755251310133384) (lf 9298167921729048674362) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1549304248956272664) (lf 7231862351899992031258) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 139105067180221)) (node (node (lf 10537345171) (lf 1117019164512288870) (lf 10537345171) (lf 10537345171)) (node (lf 1515671) (lf 135800021213210) (lf 1515671) (lf 1515671)) (node (lf 8657838175) (lf 120959433146436) (lf 8657838175) (lf 8657838175)) (lf 3211535)) (node (node (lf 51129505521677) (lf 15436677222) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557138605) (lf 135804451029084) (lf 106115557138605) (lf 106115557138605)) (lf 7315742819) (lf 3195229)) (node (node (lf 10625756950164884652056) (lf 963880282695057448) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 179227241070598) (lf 129751768203276) (lf 179227241070598) (lf 179227241070598)) (lf 2056439) (lf 15301959780))) (node (node (node (lf 319495) (lf 109964048818240) (lf 319495) (lf 319495)) (node (lf 4094009357) (lf 1008923977697722454) (lf 4094009357) (lf 4094009357)) (node (lf 1810525) (lf 882790197950447642) (lf 1810525) (lf 1810525)) (lf 115457138711704186634747998)) (node (node (lf 954862087519223940) (lf 13423018008) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 4362543145) (lf 1112518859728715788) (lf 4362543145) (lf 4362543145)) (node (lf 15369789603) (lf 8707746011679214305340) (lf 15369789603) (lf 15369789603)) (lf 3227941)) (node (node (lf 10805813389) (lf 126459138850916) (lf 10805813389) (lf 10805813389)) (node (lf 4362592315) (lf 6936696422425988169736) (lf 4362592315) (lf 4362592315)) (lf 13429788193594314407980) (lf 3260781)) (node (node (lf 1008911880453062808) (lf 9298167911833444024360) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7449862223) (lf 1071933685718958092) (lf 7449862223) (lf 7449862223)) (lf 16980582645) (lf 878307490923020316))) (node (node (node (lf 110512261243017) (lf 117661167542358) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 9371909876321398472788) (lf 1433647) (lf 1433647)) (node (lf 139103322218653) (lf 130852622024736) (lf 139103322218653) (lf 139103322218653)) (lf 70927023743073)) (node (node (lf 10805780631) (lf 138549069316126) (lf 10805780631) (lf 10805780631)) (node (lf 4094124059) (lf 1112511164086730778) (lf 4094124059) (lf 4094124059)) (node (lf 1099008066820260036) (lf 1062971566440939614) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3506491)) (node (node (lf 34636696870927) (lf 8265096191712208519192) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 990866693402886152) (lf 17114325167) (lf 17114325167)) (lf 1135037413930598572) (lf 3391869)) (node (node (lf 125905692565667) (lf 8412553061706957799468) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698569875) (lf 720654014295048206) (lf 14698569875) (lf 14698569875)) (lf 2023655) (lf 1144021518340046878))))) (node (node (node (node (node (lf 155655) (lf 1035935127954047016) (lf 155655) (lf 155655)) (node (lf 125905424130181) (lf 9298023798844391161900) (lf 125905424130181) (lf 125905424130181)) (node (lf 7852499029) (lf 8707601871202370748430) (lf 7852499029) (lf 7852499029)) (lf 136905708437688)) (node (node (lf 900812294652502150) (lf 136352865214584) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384938639) (lf 8855446079352376918102) (lf 131403384938639) (lf 131403384938639)) (node (lf 1135028616763703452) (lf 8191237162221244547104) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889590849)) (node (node (lf 101715631349897) (lf 125355600674856) (lf 101715631349897) (lf 101715631349897)) (node (lf 855787295844221082) (lf 135800424497184) (lf 855787295844221082) (lf 855787295844221082)) (lf 1099008066820014244) (lf 3408193)) (node (node (lf 105014166282395) (lf 9150593950447406153752) (lf 105014166282395) (lf 105014166282395)) (node (lf 11806492703664705601592) (lf 1071931486695702536) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 110621361574202983892762670) (lf 3178881))) (node (node (node (lf 1335443) (lf 1035935128222482476) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 8486529190285791756334) (lf 15503532199) (lf 15503532199)) (node (lf 8120885333) (lf 8191345238716696985614) (lf 8120885333) (lf 8120885333)) (lf 16846119099)) (node (node (lf 1216014783430647814) (lf 1117015865977405536) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11363716797751741530148) (lf 9372063005305799114848) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 140202699612319) (lf 8191237164420267802660) (lf 140202699612319) (lf 140202699612319)) (lf 3227913)) (node (node (lf 8043618172539944263818) (lf 105565196386356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311925) (lf 15973376110) (lf 68723839311925) (lf 68723839311925)) (lf 8121098341) (lf 3195211)) (node (node (lf 8191210140627843104910) (lf 8855211866882985787432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521409540) (lf 8781370831999322030092) (lf 178126521409540) (lf 178126521409540)) (lf 8657969263) (lf 13087752250))) (node (node (node (lf 13221601413) (lf 864793392365174842) (lf 13221601413) (lf 13221601413)) (node (lf 3959808045) (lf 8486511185782886891584) (lf 3959808045) (lf 3959808045)) (node (lf 6376087579) (lf 120956614574106) (lf 6376087579) (lf 6376087579)) (lf 139104127525053)) (node (node (lf 14295670931) (lf 1135039056821846128) (lf 14295670931) (lf 14295670931)) (node (lf 1564839) (lf 12013600776) (lf 1564839) (lf 1564839)) (node (lf 70925010313249) (lf 122060555403356) (lf 70925010313249) (lf 70925010313249)) (lf 3195163)) (node (node (lf 10478164998020239958028) (lf 123159530176596) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 139101174472861) (lf 8781280757807751200776) (lf 139101174472861) (lf 139101174472861)) (lf 16846266603) (lf 3162463)) (node (node (lf 123705863954589) (lf 1135017068535447592) (lf 123705863954589) (lf 123705863954589)) (node (lf 876635) (lf 8781496932788888633356) (lf 876635) (lf 876635)) (lf 2056403) (lf 16644595832))) (node (node (node (lf 11208351879) (lf 1026927930309902400) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 1080989268317175908) (lf 59926403915789) (lf 59926403915789)) (node (lf 12839366271999406669852) (lf 8781650062872800903194) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1148555360443678910)) (node (node (lf 10268893331) (lf 136349643374616) (lf 10268893331) (lf 10268893331)) (node (lf 12416622761) (lf 693632415926796302) (lf 12416622761) (lf 12416622761)) (node (lf 7315693637) (lf 8191345268403510935620) (lf 7315693637) (lf 7315693637)) (lf 3309867)) (node (node (lf 121508719763613) (lf 138554572243056) (lf 121508719763613) (lf 121508719763613)) (node (lf 4228341791) (lf 107761266884616) (lf 4228341791) (lf 4228341791)) (lf 132507057873069) (lf 3244399)) (node (node (lf 1017911383462019235) (lf 8855473075661373751336) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1835208) (lf 8191048001141289992206) (lf 1835208) (lf 1835208)) (lf 16980549845) (lf 1116999920441557020)))) (node (node (node (node (lf 1106053) (lf 1135014319756378152) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 8265105209906579554348) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 134705007206597) (lf 122055320911886) (lf 134705007206597) (lf 134705007206597)) (lf 2056315)) (node (node (lf 1269899) (lf 1080980471888609364) (lf 1269899) (lf 1269899)) (node (lf 130853629116558) (lf 9150621006130030886998) (lf 130853629116558) (lf 130853629116558)) (node (lf 53332690001951) (lf 990879887542419488) (lf 53332690001951) (lf 53332690001951)) (lf 70926621089889)) (node (node (lf 50031738724379) (lf 105564659515436) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078618) (lf 12617932860) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 843815) (lf 3195205)) (node (node (lf 105014166282383) (lf 900812294920142876) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557171361) (lf 6936669403027247153164) (lf 106115557171361) (lf 106115557171361)) (lf 132507192058031) (lf 13087473688))) (node (node (node (lf 872488965) (lf 1144008872681259052) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 9297996781644673400884) (lf 15503581351) (lf 15503581351)) (node (lf 8120885273) (lf 999877191192526862) (lf 8120885273) (lf 8120885273)) (lf 70926889492573)) (node (node (lf 95668115988618) (lf 1144037463741677664) (lf 95668115988618) (lf 95668115988618)) (node (lf 12685058213) (lf 9150666049822886068324) (lf 12685058213) (lf 12685058213)) (node (lf 1144037465621479582) (lf 8781650068370359042084) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3178765)) (node (node (lf 18143888236557) (lf 13423345728) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570745373) (lf 1048695) (lf 68723570745373) (lf 68723570745373)) (lf 1621361844068073572) (lf 3342667)) (node (node (lf 18144022470681) (lf 8412499016312405999656) (lf 18144022470681) (lf 18144022470681)) (node (lf 117111478853765) (lf 8707601870102859120652) (lf 117111478853765) (lf 117111478853765)) (lf 16175186156) (lf 1638595))) (node (node (node (lf 1105927) (lf 1008913531397734458) (lf 1105927) (lf 1105927)) (node (lf 1342130966160048162) (lf 9371954901322555981888) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14832853147) (lf 10335813658) (lf 14832853147) (lf 14832853147)) (lf 1139548160517701820)) (node (node (lf 14295441541) (lf 1135043458626453624) (lf 14295441541) (lf 14295441541)) (node (lf 2023591) (lf 135798813884424) (lf 2023591) (lf 2023591)) (node (lf 15101321377) (lf 129757271130206) (lf 15101321377) (lf 15101321377)) (lf 3490077)) (node (node (lf 121506840682651) (lf 126458199326806) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100905906333) (lf 639585922467348488) (lf 139100905906333) (lf 139100905906333)) (lf 1941613) (lf 3318163)) (node (node (lf 123705863938201) (lf 8486457129393218813992) (lf 123705863938201) (lf 123705863938201)) (node (lf 1925339) (lf 8191345237617185357836) (lf 1925339) (lf 1925339)) (lf 1728691) (lf 17047249022))) (node (node (node (lf 1188972292462395396) (lf 1116998270033264704) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739076749) (lf 1117024662405972080) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709890978005) (lf 7231862355198526914592) (lf 123709890978005) (lf 123709890978005)) (lf 70927023841401)) (node (node (lf 10671546515) (lf 117658213859356) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 9529876494) (lf 12953526425) (lf 12953526425)) (node (lf 130307497681093) (lf 8781650085962545086532) (lf 130307497681093) (lf 130307497681093)) (lf 3391797)) (node (node (lf 121508719730829) (lf 139654889193596) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575599) (lf 130851011411976) (lf 12953575599) (lf 12953575599)) (lf 139104396091621) (lf 3391859)) (node (node (lf 55528894308389) (lf 9372080988917983051816) (lf 55528894308389) (lf 55528894308389)) (node (lf 5839167571) (lf 87970459942926) (lf 5839167571) (lf 5839167571)) (lf 16443416757) (lf 963857191004717086)))) (node (node (node (node (lf 1597573) (lf 878304193461829676) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 9298185928430976794668) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1098999269653364932) (lf 7231970431693979353102) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17114833147)) (node (node (lf 147337511141389) (lf 1008923977362178134) (lf 147337511141389) (lf 147337511141389)) (node (lf 483379) (lf 9150612004428334268512) (lf 483379) (lf 483379)) (node (lf 105784551419033653416149022) (lf 120957285662756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 116061638510497148659695712)) (node (node (lf 10404369013426501156891) (lf 131952938975276) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026781) (lf 14765416540) (lf 35738222026781) (lf 35738222026781)) (lf 135255904018598) (lf 3342661)) (node (node (lf 105014032031887) (lf 1035937875927810076) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115624304800) (lf 8781343810401557757964) (lf 106115624304800) (lf 106115624304800)) (lf 1144046262788374758) (lf 13087522846))) (node (node (node (lf 4630618117) (lf 1116999921649516590) (lf 4630618117) (lf 4630618117)) (node (lf 3825541129) (lf 8265006138411358617658) (lf 3825541129) (lf 3825541129)) (node (lf 8120967193) (lf 8117288053041151606810) (lf 8120967193) (lf 8120967193)) (lf 68726792364093)) (node (node (lf 1728659) (lf 1135032463510175844) (lf 1728659) (lf 1728659)) (node (lf 1515699) (lf 9298276037806919712880) (lf 1515699) (lf 1515699)) (node (lf 6510338141) (lf 129754989428796) (lf 6510338141) (lf 6510338141)) (lf 3293453)) (node (node (lf 51129237069837) (lf 138551351017536) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399665325) (lf 1112518865097424988) (lf 103916399665325) (lf 103916399665325)) (lf 1621361844068057128) (lf 3227993)) (node (node (lf 53330676293663) (lf 8486340035802906968104) (lf 53330676293663) (lf 53330676293663)) (node (lf 1026937276495052932) (lf 107761535320076) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007267) (lf 14362894422))) (node (node (node (lf 73735) (lf 1116999922454822970) (lf 73735) (lf 73735)) (node (lf 4094009381) (lf 9372026958916594040896) (lf 4094009381) (lf 4094009381)) (node (lf 14698569883) (lf 8117450182627737239578) (lf 14698569883) (lf 14698569883)) (lf 70927023824991)) (node (node (lf 954848893111255172) (lf 1144052856904466556) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4362543157) (lf 16577036300) (lf 4362543157) (lf 4362543157)) (node (lf 7181492323) (lf 15838740588) (lf 7181492323) (lf 7181492323)) (lf 3277089)) (node (node (lf 103914386186381) (lf 136354475212896) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401632412) (lf 8191047997842755108872) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 68726792429613) (lf 3178861)) (node (node (lf 1008894837821505688) (lf 9150548923247225389096) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 778319) (lf 8707863078881247084556) (lf 778319) (lf 778319)) (lf 8389566549) (lf 1008913529116033048))) (node (node (node (lf 92919001325703) (lf 1144019867797536832) (lf 92919001325703) (lf 92919001325703)) (node (lf 129753983254668) (lf 8265105231896812109908) (lf 129753983254668) (lf 129753983254668)) (node (lf 121510733455517) (lf 120957017227296) (lf 121510733455517) (lf 121510733455517)) (lf 70927023808625)) (node (node (lf 1253401) (lf 123155906297886) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 1112511163281424398) (lf 16711622809) (lf 16711622809)) (node (lf 134706081079461) (lf 8781650099156684619868) (lf 134706081079461) (lf 134706081079461)) (lf 3506487)) (node (node (lf 52229017165851) (lf 1035937875659374616) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325087) (lf 882780302345797640) (lf 12819325087) (lf 12819325087)) (lf 1135039063399416036) (lf 3449251)) (node (node (lf 95119098552483) (lf 9297969755648862617644) (lf 95119098552483) (lf 95119098552483)) (node (lf 14295916691) (lf 8191075022739054264334) (lf 14295916691) (lf 14295916691)) (lf 974935) (lf 1116999920575774750)))) (node (node (node (node (lf 1597575) (lf 954857688331354156) (lf 1597575) (lf 1597575)) (node (lf 6912598055) (lf 9372080991117006307372) (lf 6912598055) (lf 6912598055)) (node (lf 1108007568553951382) (lf 8191237152325639897102) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114816747)) (node (node (lf 94567463469188) (lf 1026943873429831776) (lf 94567463469188) (lf 94567463469188)) (node (lf 1466515) (lf 9150666047623862812768) (lf 1466515) (lf 1466515)) (node (lf 140202833862871) (lf 11006902308) (lf 140202833862871) (lf 140202833862871)) (lf 3318163)) (node (node (lf 102815008776339) (lf 123156980039726) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860085) (lf 15838576691) (lf 68723570860085) (lf 68723570860085)) (lf 6913040425) (lf 3260743)) (node (node (lf 122608365592719) (lf 9371954882630858309662) (lf 122608365592719) (lf 122608365592719)) (node (lf 1728707) (lf 6936696424625011425292) (lf 1728707) (lf 1728707)) (lf 1144045712696983726) (lf 11678081070))) (node (node (node (lf 11074084997) (lf 1080971125033140276) (lf 11074084997) (lf 11074084997)) (node (lf 101166412513444) (lf 1117002671636545600) (lf 101166412513444) (lf 101166412513444)) (node (lf 1549304248956256280) (lf 8191093043734633545754) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 139105067049149)) (node (node (lf 12147957907) (lf 1135033563021803622) (lf 12147957907) (lf 12147957907)) (node (lf 2023609) (lf 135805524607027) (lf 2023609) (lf 2023609)) (node (lf 6510338081) (lf 122058944790596) (lf 6510338081) (lf 6510338081)) (lf 3244303)) (node (node (lf 51131384602653) (lf 16644636792) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557138589) (lf 1071978769118249054) (lf 106115557138589) (lf 106115557138589)) (lf 893035) (lf 3244381)) (node (node (lf 10625756967207516225564) (lf 1026930677478359080) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13490495625) (lf 130851279847436) (lf 13490495625) (lf 13490495625)) (lf 2023651) (lf 15436636262))) (node (node (node (lf 9597689991) (lf 109964250579008) (lf 9597689991) (lf 9597689991)) (node (lf 7315365933) (lf 1035945575461994582) (lf 7315365933) (lf 7315365933)) (node (lf 68725718605853) (lf 8191345245313766752282) (lf 68725718605853) (lf 68725718605853)) (lf 115457138711701987074490430)) (node (node (lf 954862087519273092) (lf 117657945423896) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4362543129) (lf 1071955127001006092) (lf 4362543129) (lf 4362543129)) (node (lf 15772475619) (lf 8781532987974186729532) (lf 15772475619) (lf 15772475619)) (lf 3309861)) (node (node (lf 12684894365) (lf 131956697071716) (lf 12684894365) (lf 12684894365)) (node (lf 4362592303) (lf 8117288043145546956808) (lf 4362592303) (lf 4362592303)) (lf 13429788191944845590572) (lf 3309933)) (node (node (lf 303139) (lf 9371954888128416448552) (lf 303139) (lf 303139)) (node (lf 6375989263) (lf 84671925010446) (lf 6375989263) (lf 6375989263)) (lf 16712114405) (lf 954848892238331932))) (node (node (node (lf 756688309476966532) (lf 125357748936804) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3154436111) (lf 9150593983432754987092) (lf 3154436111) (lf 3154436111)) (node (lf 139103053717661) (lf 10738466848) (lf 139103053717661) (lf 139103053717661)) (lf 70927023743041)) (node (node (lf 10268893321) (lf 139648580960286) (lf 10268893321) (lf 10268893321)) (node (lf 8254873627) (lf 135800021843994) (lf 8254873627) (lf 8254873627)) (node (lf 1099008066820260004) (lf 1071978765695696990) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178813)) (node (node (lf 52228882915343) (lf 9150539907251877609496) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 8707863076682223829000) (lf 17114325151) (lf 17114325151)) (lf 1135039063399366828) (lf 3416479)) (node (node (lf 99517413531813) (lf 8855274919476792344620) (lf 99517413531813) (lf 99517413531813)) (node (lf 8043744303020015894674) (lf 90169483231246) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023639) (lf 878296496611885096))))))
set_option maxRecDepth 524288 in
private def p26610 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x91c3d247098e121e523c6c08d06de36723c2c2bb07311e06047808b0cbf197c5c68777827a311a180c297021a0c02387c29706011c260d68d9b0cba18a406583631afa21ac1f1885c8deb023c04682bd057206821b1c08f011a0d8a32fc12f02662ee232ec0cb0d161f041c5c3e30f590bfe047808d05fe31240ba8c0e85ff023c046817702f22f7a16cc1a710dd0a062fc898284ff111c0bf811484330b241cc41c783a20e5a0bdcdc90129032e0468c15165e2cac047817b0f2a0bfc10c879f050209fc141838b0f22071c6cd81a30f9a122c250865f0f6a1e043c287830eee1c1437a80cb0f1a038c15a82e305b21f146c387a08197023c04680e9019606843d0837706e21e9468087a8871705ec3ca82ff011e313c0458bc1025e04dc63f84d119990a3e3bd870e843305ec3ca82ff011e313c0458bc1011a0dec14582cd034206ac0e384cd12fe1e420bec7190ead05ee0478c4f011a30540bf8cd302ea31fc0bd817d165e022c5e08b2b0cba133466681370f22073c0e8878d0f520b7c1c587090e0a1ddc3c186f50f020ad410c827f0f3e0a3c145858106fa197c3e6465d811e313c0468c1502fe334c0ba8c7f02e60f446e784af1b321e9417e815f19750bfe046808f0f620bfc3d4836386e20e6415e81a085ff364c0468c150f6231fc3c8808f0346122c5978c4f07a206dc3e684ab06c603d40d0837706f61e943cf82ff05fa0a0c123865d19761e6c3c083490f061e843828d008f63373c0e18b310f721e3421b84330f8a1ec42f086049ba300dc6e580929b9f364c3c84dc787e610826c9c08f189e022c5e083d1025a04d409781371b2632ec63f8ccd0c8e358c2418dc719ae331420082611b9b02546e5c3a71b931ae438187169b8f022c5e083d1006e358c6624dc586f60a2c16681a09b871c743ba86be9b27023c627808b17820f44096848512ff04dc66644a987b6016404b8d11014906ee0468d92836f06b404780250046004400c808d036e068c254837f034225fc3dc81bb0f1906de3ca81b70f7137063ca81b50f1920be3c186fa903320644174da18f2236843ca4dbf8bd203726dec5fb0b1a09126ddc7a90f8a19ec3e64819903219ec4144db9844e1452303c5f90c0d36de2fc8d229b6b17942b786489b670dc41cc4db184460a2a6d7c5f905ea348a6d6c5c70c9936ae1be859890c7179443148a9811622a26d4c2ed1b4f0dcc1c94d9986f23662152c295054936963d486910f81368e2fd86170cc936860d887a8918f231c343868310d5231e463869110e5367e3e486870f5136761cc82bb0515366e047808d0946068a6ccc08f0536188c1874d978ae6193a6cac5e50c99364e2c8828e9b17023c14d8d8a9b23185c32548a98ae609e2431c56f0c95069e0d388a90d0e218a0d3c6850d2621ca0d1c1a30592069a36ac1bd0d621dec36a4d8f8bca15bc27e85c50c9136362f4864c9b170db41834d898bf2177c6c282bb0c0d361e2fc85e305d6181a6c2c4d90a29360e38386ef8efe1bba378c6230cd11a8635086f105693606117858f0a2d35fe38283849afb35f4345867110ed35f6439867f11a9342614d8d089af70a6c2fd86230ba135e614c82b29aef022c0118011042608441a582789aeb33043178cbc9ae7096412d8bbc91a32334468867510dd34263118d089ae3326c1308baa9adf1a344664d6d84c214fc2ae42918c2e199a147c28f058e0a42329c44f0249193e32985b50c9d35ae14d861d061935a62fc85df1305359e2e284fe93970a6c183460b8bf2182a283c5e70ca114062fc89ca873714042db8506872f0e6c15c83968c170bd42f0860a9547293c5518691154d35965298ab70cea2ae26b1c1611ac310442414d5f8bd613f26aec3730cd1356e17982429ab301146a0415d82ba35526abc0cd1aab022c021809c9aa70bbc0e481088eab1c54298869f8d3e1d5204fc08b04de011404f4d518eb61c463ba87109a9f0b1c1c94d4d808605ac04e4d4b85e2183239ac70f0ef61cd2375c04707690a1614282b50dd61ddc37a4d478bf2351a6a4c08b008e027a6a3c2f50c19274e17682f303b527462da85c7082d091611385168483090415d824493070bd4305497f81d2039c25683d1005925f64be897f130610944c349cd85ee18324e5c2f70c1526064c089d713b610944e849819302274c21389cc930310ac21889ca92fb25ec4c0842712f925ee215843112f5351604680ac9a87177c3024d418116027a371c7790dc534fe2738033075134f604a869d8d661a7438883a89a77139c2ad4d398d6a34de3b487409a6b13b401c83a89a6700c411a806e8dcf1a7c3734d318a860f52697c10101a934b638a8d2b8e9e1b7a694c5ad0a8615e2372c77b0dc9349e22a83d48dbb00d436e80949a4b015c0374d238bba1822690c08301020bcc11f4d1f85de0e6268ec77f0edd1c663bc87188db71b6c3bd86a49a370ad437687830de1346637187790d5d345e02c80a69a2b16b41f44d1386fe185c0644d118d5e343e3bc86ba9a1b1de43624d0b8ebe1d3c35b46dd83e61acc3ba86dc819317ec2518668817b02f4064802c9a130de41874d0786f2188c185420783f2081c01645958bf6165428cc22f0a3127ae4f58ab30a5227a24f5c51b0a3e27aa682c0ed083d340e2fa85f7151d340616b8313070d08060fb82010059) (q (ReplayFast.packedGroup 6 0x379e2028dd09a9b022c6a64de1873a37842404de5881e10246ec4de3873a378a6a9c0e91aa5378e02583b69bc3103c2048dda9bbf12ac2ff80f50841352e111828c8da7023443584ad01560fcc6a5430985360c22362c6c50ef21b4a6eec05f1a891bd622486f49bb737641ea4dc78bfe371a6ecc54b0a9217426ebc449099a05842424dd5889236442574dd3898611926e7c4d107cd372607b80d69b8b198c2574dc1807e041c11d80889b77162c1ea4db1899a358a6d2c61d0611367e1d085d09b3b0bbc1c84d9b897211a26c9c1010101362e1ce83bf0df535f617e83308d731c0c35c4d6f8ed21b5a39ec77b0e79352e03284209a4717fc2104d019a6e11a24c1c449095d25fe2f3864a90ef022c43b48d5827e11a2468c08f119b02d432948c7811a21de02f80aa90e7059404e486f805e0252435c5ff0bf612ca42ac5ff0bf612aa3fcc2c30b9a144a3aac75507511fd6017806e8d931da436447cd8ebe02523e4cd0b012d1ec62ae87918cd21d0a3c0c29f053a00b23afcd0b0ab91bee025841107651bc60c5818f05a519a63a7875e8c130bcc0844337879e12b219ac58907a90c1e078841e85ef17ec1bc86f085b317ec33442b385360cdc1598307009207ec05a802c85430bd412141f5811e0a6c19a41cd83760044010812d039a07d4155835501aa366417b82d9019507d615081f50376032c30486fb021a0b646cc884710b21a1c42a42d991a20b64439866f10ed18260e6812d002200842fc86090562178406e42d98cf61a1c46a42a1839a06ec096808b036607d4150878d05b21e4415887808f3f231c43788cd0d16230a3c0c0cb0c0e1e023c8c08f00220084046835501aa0ddc07e81aa85b3022c0d981f505421e340e6812d0376023c0c982d90b7616d4158830f06a90b6630382d88d77029403686bb0ef21a8a16cc7910195069e16c81a71ade22923c8c1bb0f011e365ce813718ed0a8609683d1090a132c1e8812d090e104c0dd808f011a032c3c681ab05960dfc150478d819606ec16886090f011e0e15e82b903551e066cf87c48df71fac3fc86870fe91bd6266848483eb04b40e681bb0df607d41ad808f011a2f7c0d98c330022008406a810116a2014407b825501160ccc5c641f5811e04b40d98c33011a2f7c0458b8d039a1bec1578c3b04b207d407b810116a21b7e0288333812a1ac43bd86a500d90a863048dba83eb023c0dd812d036630cc0fa8c49099e07720fac12d039a023c0458b8d0df60ccc62286f5187609640ef80950d6e1ae43a787030dbe1c5c3c082a109d607d23c0c0110042037420083a68deb023c09681cd01162e340468bdf07be1bd462386fb088606ec157835b04aa09b404a8c4b0e5f1ae429f87030e131cbc1e446fb8116023c5c681b3186600440108035005e30ec5a882af1a5d0cce199808f01162e34096808d17be0f7c37a8c470886025435c87030e5e1bec625853f07911bee199808f0dea311c1e9802500221bec1da8577096e0f8c3dc46fb8116023c5c680950d6e1d3c36f81b31866004401084e509f230ec0ef86dd03ea08d41508d2f16a11bd604781b318660f4436643338116023c5c683d304aa098412c87091895073609681b307a2023c1998c33039a1b362688484866706cc0458333173a04d4639433387a204b40458333090e12140dd80110042023426680cb0d9a30245888cb502fe104c6cf87950f8a072c30482eb01a91b360dd808f0116023409a8ad317122eec17e817f0d9a0cac3fc833510b11b3604787eb108e0cd61bb830686670ccc09c813717690cce5dc813519650736047808b0f1906ee19a87c9037607440e981cd0f020ccc3ca44618df61e0c366814486671e44047808b0022008419987a5021a2e3406a82af067a30ec12c879a86670044010833283771f24065833507a2023c00880210f721ec4339868905e21f343e08d9906e606ec3d283930f3e21ac242879108c2311c12386f50f36072419e80d490d70d0c123879a86670ccc06a46a78eea1a9a3d8c7c50d0a1ee23d6c5f91a9518362fc860c8f1b310c5c68141188d1e066c587a5011e07440e687910f2a0c8c0868c4286c70a2c1178596866b06cc0478c3301960d8c1cb878d066a0e641b686f58f2a1e7c3d2810d048e1e441a1879a866b0cd437a82f10f5a1f2237acd9906e6366c3c08794866b06cc0468bef011e30cc19a817f18f21bd46cc83730f0306cc0478c3301162e740118011011a1e9417e810d18e61e441a1833f0f36091c12c879f18da36c410641b78022006417782ed00fd06ce0d981b7035a0cd61b18794836706dc19a81ad002200843d8879103661e043e487b908f20e5c1a080dc8f6306dc19a81ad0f921d661a383968deb0f4425787b109550bfe3bd8758836f0cd43e482ff035a1bd40db80cb1b6e36ea1c5c08f011a371217fc1b70f52032c19a83d107160bfc25987cd0cf617fc6e087c510ba1f221c5c7fb0ff219ec3fa85f910ba37020dbc1ad0716366c0db438b90d60cd43e480cb0bf621741c58da50f8921ae6e087a887170e2c0db485d85ee348a3dac4d91abd0cd63da83350f711ed626480ca8f63023c046837101ea06820dbc1b70f5119761b98398866b0cd432e87a88f5b1f1433787cc8e1330ec27c857c866b06b43c683970e120bfc26587810f3e1e441a183350f36) (ReplayFast.packedGroup 6 0x26a772c653025212140c387029dc7106c76c4a5f8a1a297a770c2ed047d3b7e06a85ef01ad3b760c888c69db702b437888c69db30f6428683b89daf151c76ac5450ba13b4e06a80d71da317bc6bc4ecf8af60f54314844108d53b361de827d0a121662765c71d0e7d3b2620d83ba9d8f008406b4ec5986a17442a383d49d870b241484ec18e4a1d2275fc39d07a93af61ec850d077a1c6c75dc5410e493a161ec8e848efb0f7c3be4eb980960ed2751c3df1d453ade05b83fe81bf0ef46e18d1681b3037c00980d89d6b096404a4e2d805e08d47448e2d0fe93ace27784f5075a30d42438eb18ad20f52757c25910dd3ab622b85d09d57385c04a4e118c8218ec61a8e110ba13aa60c28e529d4f0124108802701ad3a961ba87029d0f1af435f8e15051e1a9c743886e9d4705fc0524ea189f238c274fc42d08cd3a7620d893a8edf1adc35786e71a1e1dba74dc6bd1c2a025a006c00d1d331abc04c4e97809a13e46f6477f87c21dfa74ac0ab00ca0b4a749c3f3083d3a4622184669cd3110c7344e8f8d72024a746ce8b074d3a162758e849d171c643864e8989d60ea2743c0371a3a07b41d44e8587521434386871907793a0e24b8e818e9a1c7a73fc71b1cfb38540494e7b8bce193273cc7190d4539de02180dc9ceb189c1854e7381de03cc0164e719a1e0292360c6c90d820292737c6bd014939b600d80809cd7077c1274e69896e119a733c3b31ccb17ac27f4e638a7e1c92730c6a30e320eea72fc6f30ead397600780aa9caf395c1274e5b8e76119a72cce2300fd395e37487089cab011c04e4e53829238d2728c4430e11393e01b8e4d880a0e9a725c40d0ba139261e384688ef705243bd4e4789e613ec2e84e458ed61612721c4450de5390628683bc9c7f0ef471ec5851c771dac3904e3980a201b271bc2fb04a538d605a81249c6700bc0494e078202381a718c04b082237b26dcc037074d369620d877092f714fc37948cd80a202923c5c0fd02060b4a3bfc0510506029a3bec051014d1dee05a80d68ef3112c22684f30ba11dd63118379061109fe0bf827f000e02923b9c02701a91dc602c83ba8edf029c004824e8ed310641dd4763886e25ea151c29505450a9e14a82a68ea30524466470385363692374c7030dd11b8638186e08d971c0c36546c38e061b0a1f8c77b07e11c963bd87248d9f1d44367474f8efe1dba3a3c77f0ef91ce63a7878a8e031d3c38047378ed21ce2399c7750e6d1c763ba871c8e531de439446f38ef21bca006c77900191cc63bc87628e5b1de43a345b18ee616c2395c7710b610fc639983f08e531cc41f843c98e560f22393c72907911c9639383c88def1cb41e446f38e4a0f2215ac6f705691a6e37982b4801b1a6c006414b8296027268bc3db1a2d361602083b490bb17e442e4d818bfa36e2183c3fb060d0a462fd82909abb17f46c04d438bfa3612682c5fb1ab9194e0478652939b17e44e64d038bf2350a122c5fd0489049e04781268247023c0914129811e04a2095c08f025502c604680b08ccb17ec332430f85360c3a186c29b061919b62fd866c8ccf17ec3334125811e04921ffc39f07fd028604580a08137022c04d46058bf21812335c5fb0cd514562fe85148a3317f428c45118bfa1442289c5fd0a25145e2fe851689c70e8427143b5873a0ed20f3c29d03cd02be04680ae81570234055409d811602723fcc5ff1a0910762ff841c883f17fc20f44238bfe108a1dbc39d076d170e2e187f88be717cc68146eb873a1baa717c40109051d363b4874c9c5b0a3c35243b7809a103c27d83b6986b113461a48cd811a2332715c41b07920eec393877b0e351dae3a7876a9c53058408081dc8d631dec3584e27806e099c2768d3c8d631ac47124e2380c2388a712c2610129388e03182d290e7022c439452f8a1a14ba710c3a91aa2156a70fc08b02ca00ec04e4e1d885201b237dc39d0df51ab638186ac8113180c5324087810e003c0444e1b8bca192a70cc63708d1347602b87f4838303ec26281c09903015c5c84217856a16c468e86f2841f085c00a820e815b023403382870159317e1fa845a98a706541694c3588961742385c00b02311be632789368daf0ad438586f88d8f1dec36346a98d521b5a5e2c279042d0ece1ce83b2973f023422a819918bd2e3e61a8b9f171e04cc5e24c35986a04bc09e8c52986b320409b8c349c2f1a9470ac77b0d61384e10182409c230e7c1ea4ce1873a01341da4cdb99b618bc6704d078536341a707c86510f219e443847418e821da43894e0d8892120a62fc125003602aa5e7cc5f179e04e45c94c5f826a050462f48cd830a2332705c62105b127be31b855c93db27b44ee867913dd382602f8e07807a01fa6ddc08d1b750c2e14d8377061530de358877b0d4a2e4607d806c97172e2c09d8131027e2e425c5cc37028204e45c54c37974204d461b4e05927224c433c89349c07131c2344dbb815602bc00f8dba9c030a6c1854dff8ba237641d083d4884317fc1cf84209bfb0ab41064dfb8476041403f476f8ede16c26facdf5023137e60218151016a03726fbc01d04211b463a886d09beb002c1294df3800a094a6f8c0af0156164c03a4d7d826235f2354c7690d5137be01b84e71a7937b61ce83b69bd713142334de981f601ca03ac01f07a901ce03a800100e5))) (q (q (ReplayFast.packedGroup 6 0x3d6c391504580ae106c74183baa08711140998114a08304fc25d84431c3140fe09d8098a07b34343718117049a05cc7c847718e32343c02c8771014a10647f84e2d80a238b281dc3cf0aca121a1dec057077940e626583e6a06f2e443528e15051e024c1d38e2f825a38ba791c02f027a3c8a3a0c3a70e82119281ac0f5083d40ce2348e8f9d1e1d127f7cfef013140c609b8de6a05f1cfc38883a4a05b04f4815cfef012d40a630189a8a04f011c6f6502580663bca811c3731b3913561848128842f135410b5021825e3f2a479c0ed1a4523be16482b9021123b647988ed084e23ba787c00f1e1d0cce028802f0665407e0138212a03b3c3c03f4f6d807a3db403f501b862a249a80cc0411bd9405e1ed8770a02b05fc466501384c60262808c1650141403e0b680d8a01b11e42f38648980f128c600c37f0cd5033e0678c0109ce301a067c4eb09d23082060c0cf018200b2805c41f12f940267238ffd809a37b271bcffd138a14844e049f780a238dc03749f584c2097c5da435782ce0d5a4f9c9f3140e27dc1898a0093e727cc4fc831f13e927ce18c832713e52c2e11a8b0a81cf03ac073802ca00f0584208804b01b9401601b80949cef0a6414f8e7684ff343468783df04fd400e27383a89ddf00dc7775001879e17f42fd859e94cb09a41338c9294bb32dc1318c9a92eb2454489842b123125ce4b98a5d12ea10ac4bc4a5d885e10b4532497394ba25cc21b8a609fff0adc30340a980b20f6c0544ffd8a5a148c5364dcd806e37327fdc3cf1ff317f42fd85969fef01440374f7f8092035253fc0b301a929de1e583d1058a01a43c0497d92fa1d8c534ca69085a10a453f4a6994f610cc5444763886a1d8c2178a7694cf012406c80d705323dfa4dfc9bf14d2299c2958a6e94d314a42968a68937f270c4e28527137d3fd620d8bba9fe706644634ff182e612b27afcf5f0d693fbe69c84669fdb11142344feb880a11927f4c05907793f9e1bd828c9fcb03cc07480809fc700dc7384fe19a6e11b27efc72d0e191d7e3af80989fbb11540c484ac9fb70f5c20d8f2e9fb310147ebc3a70e82119a7eac18501553f4e0828fd1855603527e7c53f04a53f3602b83ba9f9700dc0494fc99b0e08327e3c66b0cca0ae42da86069f8b185c24f8d048c3700b43c0822905a5186630c861b07a93f0e007801d04293f06144818f015d3efe0b284829f7b00d42748d0a8c2b13441f543958c2a1c3a19fc1d1067e0e527ddc37d0b220a427dcc5b50b72127c20f82c905b13ede2c6866a9f6b0cd43334fb38a8615ea7d8c61705b1366e2218d9a9f5f11241ea4fad806a099c04a4fab8a621a7c3904fa98906122422086291f4f1bcc3ab855c866f0cdc255837f0ccd3e962a185769e933d2471a4fa3879e15e27d0c14f089e120a7cfc04302d6026a7cec4151c953e6e0a88e349f3300bc738c13d012538de73886a2800b1b9470a853f04c21c9404a8441000a38dc0944df3826e1114233410f8dca385429f82610e4a025c04a810f1be53e5e1e48d3708c93e560a481891c693b562bf85790c323b52006c25903be00327c9ce6908863cfa7c8c27d015d3e3e0ba80a48dc31b843b04f8d9c8214ec7b141f383be07ca7c5c02f1a17156c68580949f131c346878f529f0f11540d44f85806639327c1c5430b353e0636187089eff02cc1694e459c8a1bda7bec3090c4a0f527bdcec1092d3de63798f609eef106c24b4d2d9a5a07ca7bac0331ee710147b8cdeb0e820e9a75dc3d91d753dbe0ce80aa9edb006c06d4f6b88a611447a04e5f9cbe156a7b4c45307a93d9e01c84ed07553d962228dea9ea701641ed80a49cb710147a980031cb53d8e38e87269ec31cec6f54dc980660e9c6e4806c9ebf34dc6f54dc9880237227aecdeb0e761cfc6868711022a000c1d34f5b8d863c0a7acc87706f637727abc19f10ed3d4e7a983a69eab056404e4f538e823a427a8c62f098e11b268bc2831a2d3d3e166828c9e9b121424185e70c3217427a5c62306f2199a7a4c37702513d1e39b871e9e8b1aa40de4f4388b2115c7a0c4ef09ea174279fcd3707913cf67488f030d861d1279dc6031ac937ae2028dea9e7300f42088e3101ae03742f681051af11b7627286dc9e6f0b4c0828e089e6b03d42114735874e1cd421d4e5b888a3c6425d8d0d1cb53cce2f284fe9e630f743794f2f825e111c0bb84970e921d2c363871d022a001c1dd4f2d8d3a0262795c13d1bcd0a1e143828905a53ca62058ed687f70fec6914e9189763a42793c1551e4b02d40944f239c663202730cc8100ae0f5c20d8e609e430f54094862506113c7e22484809c671a9470a8e329e3b098435c80949e370ae40d24f1982ee111c08a4f178a82093a78ac06500ce0b4a789c04d08b2115c7238dec9c830f647204c53832e314a381c0b50e0638d2788ced707a91c0e09481970e051b162228175022a1b140de4c3780a230da360c44502ea1b0408a4f0f803a084a786cdd91a4d3c2e70b8c809e131a8c6878f029e0f03fc1694f0584aa093a781c3df02f20292780c05907b605d40978eff814a34440494efd8c82104c2434efb8a86349e0478d268e071c0c2434ef9890e04a477bc3770e053bd611a8d249de703ec71c4ef1806e139c777c69d01253bb61308dee9dd712e42324ee980760272773c26f008a) (ReplayFast.packedGroup 6 0x3cc23fcc3f30ff2035278cc6c71e3145be0138f7ea2db14ec1ec86f2a2d711147ba466b86e619aa8b4c4191f9941ce09c90729fc33f8438951678c4a0c3288fc13105fa447a8b2c16b0905458e0f184e2a2c314ec2ae515f81ba009c10a4f2582a23c928a1c105228545761a48212a2b7000c68690429ee3101422281331ee13d3e1648f4ea2b313b4696515785320a741095155853e0a6406d515385320a742dd85cd09fa084a8a8c03d01fe02cc06b514f847608e4169514d882617428a5c1530251452620d8496a28f0024764514581d20b4a8a1c2ad1efd0dde1bb8354a2831c64720411f81de047a89fc16d09053d76202844502663d7289ec44502721b227cfc3750519067601f805f033a3e7a6fdc03f00be37ec6294dfd807e08ec6fe5099855e403a7cfcdfb05a53be6222913c8dc314fc0f986e10abd37e66fc8151089e3e7c84c8ef8a27b04cc233513ba1761cec8205139889e121a24bc177088e125a3d8d0410c6e1ec289bc0b502a63dfa093c44f024d3dee22184bb1ef542d622a90b4a26b3d341ea411f86ee047c0d2513382a24292837c44f20dd3c9e2278f26837f131c1c181bea263023402f803f0f0144be02f83c0a25b0a6414e82148177446c09480bb1dad25764ae895f225714844b04f6f80ca3dba894c445026e11a281dc0b1003604aa646c57f207615f2641cc83028232326e5cdcb0131328e12c825d1945449e222844316ad44960808e08a24713ac0ef8d2c9e2f077c78b4e91827a3a42890c4470de5447e2238177022d447614c829b06b1446e14f829b025144662028dcca22f06640554a918cb2106c5485115847601fa889c0b502a6012415780dc9d5b1164756511183322342837c08d11a20554837443f8c0610fa887c191015d38f62868e3ca21b005c015820c9af317b46bc510b8b6a17142814e958de23a52884c0671a89046e1a9811b06b5441e32381670de944162f28502a20703fc7044d2d807234b2329c1490ca5003601a800c8d8304cc36046c582661b12797c3d71e5d41161eb90449eb70f6c7ad4fbd84ce3ef2742c0391d0941260198b90830711140c140239a06008a6d2c3db1b4940fe017903e8ec703dc3b14fd3807a3f4a53bc2c314ed0cfe172833e9d1300e47444fe9807a41222eac3db1fd10a9e2ea82a6872b1784303436986d20e52880c047076543fe0768dc6860f17fc18350fd8b5a3eca87dc2af041d43e64b689390d0e25ba68ccd1904a543de07481a8a1eb113c0a78484a1e7191c87350f18886125a7f1c13d1ebf3d7c7f14dc980923722877c03d02021dea6d5cdab0b2d43b622490eb899a120a826c049209938be6dc8e2f1f9523460aa88d0a1d30efc6c250e7889e056c24350e5829a0c0c0c38122a1c7134c1f350e1897e106c1eb8496a1bf16b486ec4cb07d5436e02f8d93807a364a86cc4cf07d53f9e4638fe71bb9387670e83baa1af101473450d587820f9a869c47107a943460288f02a19f110c23450cd80d60f02865c3d51b3f0e7c6cf5067a0ce1aca864c03304c2025435987111a7d3c260288f091721431e7a781a49df305ac05a844f1df23e6a862c151173d430e2f08604a183029c35150bf8e3242f602b8e409bb70e74204846f1bb542ee22183d70de53e5622a8f94a17319542cb50b780ae3b2275ec0571d7939d602b86af0e323b22090c1211ce934b669683a8a16b02d409550b387be0292858c4011b7142be1f9841ca15b017c4638041077e0f9c0e580809e63110c79850ab8a76168c2ad50a9877e0fa27f2c05f118e3f946ee50a786763a92852c0b502453b261eb8ec8971f164c1ea4b8b97162e3a851c2af04290a962ec82a4a14317a46bc509f85e236da84ec5dd0c091c3e309870ea1370d546c1c375061d0e266c183888e170dd42cd402380460044128cd871a8e084a126c6e31a1a094412683c70e1538ce1be8fb08bc70f44047808b02e2034c240406f805e0144719806e85d70bac2f18d78814f0f6c05350998696121a3f7c3d109a2120a248c6470af5123624684910fdd425e1cf88f2a12b1eec3dc802c9b4f0bc46d34fe586f602040418fe5020a088c16950938c0a351c6c385e11ed942464ab842d11cd423e2f08500a11b24fc845c9cd1a8e021a844c423057a1832843cd47139a01fa842c343072d3dde2218f76a10704f404b50818a821612322c6450ba141fe22484cb095d41f60ef8252a0f7054404d501587be4052835c04520d541e60b48d54a0ef05446aa5075808a09ac6a05073888a0bf40c1800b207941c61e6859ea0df065c05a8f20a0db011404e506b84d6026a834c2ed0731419e3538de8a0cb05cc0575063899e0f9a830c0591c81417e2a08e42a0bb193c4a0505b88f2037266ecbcb04ba3372329c0b51ca6115c32990599dbe105c06b4d178e461b0c68b4df7801e37da77ac0311de90ef61ec83bc9c7b0f6471e83bca0af0f8c4ab505589b21442829c0431a81414673c80709d6b00d475a493d87c624f2827c03b1a81349602b8d251cf239020c1c2fd0272046205cc0b903060492826c2af0419412e0a98b9ea09302cc07f80da9d9b34e404b42db89ee13c42e842a785b60a9a3b8c3db0ee11bde2a18faf1c160f52053c0591a1e1c6476680a68d9314fc12f82fd07921bdc36486e70232002c7e7504784e202827adcda500b2)) (q (ReplayFast.packedGroup 6 0x262835c15720d5138611584e10a2949e60ba8f529c93025c35b86b50cd234dc724855ea03318dc13480970d6e1ad43348d3708d2488c1e384012032157a8efc16d016a477c7934e8387be106c74190169c47181430685b70576144a26ac0b52286023c8ec927913a200fc71184d501a203fc169914f03c2084c01685eb1b3d135605a89d11dbe44dc20b83f509a947662d991d8a4f3173c2dd8416a4ef13e48744a5ba4ee296c525867f154d296e33e869514b549de348868f0cee293a851c049214549d607480eb015549ce3378936a4e347044ad526f8a8a138a936c39d1f5d49ae6a2837b015549a624d83d4a16704dc0494df580a205d436080030d751ba602890b28d971b2c3748df4a4cf017c16182c124cb0a346a2526385360a7c0c28149024549862dd85cf05320a7c20b80dc9a5f00f4697525f8c8e463292ec29d05320124109525b846a2b1a929c26d24a5058e0b19046a4b30b0414541118a863eba006c1110019495e16182b70486495614e829909f2084a929c29b0532191c0b38358a4a30964584521b811a486a927c04d04da4932921c2b7058a0a6414f9242a4970a6c14c8927924e24ac18f89369cef104473b511b82da492a7c3c2c1058a0a6c14f81231f0e446a926c29d053213e410a524b8c8e447273bc16b1ced49267958b12a437017c90d524788aa04aa920c15b2481491615b82c50211490e08480d4a483113c88d51b181ae0ba406e4f459e8a01ca82fcd0d04be46c482f514b816a0c148a55223827e488a78ecf1d0ec1137e26f8512a47f04bc62b45838cb2160c390523d873a05b437d8eb31c6141367858e248ee71dcc826523b85de042291cce171f95481e90386b2a46f3c2c04c523585f604aa919c3d9083642dc32c92318e3e1d3424a522f89d6143411a83bca16b066485a5229806248a2916c0b5229548ae22281331c053e3602b83d91f1948a611a8d24a44f110c7b1cf63216d3a2e69f8e8b217948967458d3ea36b18bc8da4fab8a1a168c11a84e9077b3eac1de505180ae08d48288e4082fb39040be855aa44718dc23652218886411290fced723b514d634f8534a43b054472a521b873a01043c052199caa00f404080cd2201404e09a803520252a664e68a98a42f136c2a685b509fd238e21788e2a033139480c5215883643847408ed8a42701041df8fe48243096c1308bac823f047c0908f20a423204c0f78824a41f171c32540ed81da108a8fac25d04b2328224bc41b02ee125c22381310e921d2c363871d23ea0452906c3e31509470e12f91c2a4172754546852d151d44161d083cd0af644142bc52098a1a180c2d38ab2a40f1c441d552058af615fc2a285029fb712fc7ed51e3827a478a901c12f18c53b4e0748ed2a40318ec320856d219527f617e89fca37f06148df4dad8b7236b2881c41b07713cde8818f368b071dac2c151ff81d206928cfc647233d191631f8644a2bf16dc2a64e37881602dc06b4ce3855e338a537ce3714de29ac29289c299c701248af42538bd6105c2e585028227044c08b800b078e094a62acc55026a05046304c5598aa04dc67151fd874e100487551fb9f0e04a21a4c34901b538be1e284cb0d5e1c34717515f87520e9c272840122bd47e626591a2a3ef180c4b051f5800e3b228f9c61b045a0b4a8f8c25d197502a60b980a8a3630bf41e143c5899646c21e1c3c3078a37d28f7c4790aed43ae224816121d547b63198d9aa3d7106c545c4bd0cb22a2a8f4c3cf090d479e61b8092a3cb0f7c35d4e0d899638328f1c12f18c1478605a814901a9322e114904c9873322c09b8c38a3bf0ce406e51dd8e2e1ab45c851db8c8e15f28ecc5c1082d32363238c8ca3af05e47a951d586e6166a8e9c1531c69474614c829d0419473e07f8e58a39b23440b98f52a39705d48e141f3846a07ca8e4c3c107d13bde4688f271dee44e28c4c0db053246228e3c6ad1c7147160ef8fcea3870bf47e7800b0225470632a8e050cf61a044ab51bf829a07528dec0370a76139c2d18e209c7b168c71e4e999d323e128b9c4ed22e546ee1ef86f2a2c318bc8b043c9879234dc23551b98b8e19228dbc5a91a7502a613e80a8a36b14ec2d285588d77014435d459d8bf616728d9c2ab05a545be157916f209946c62248770a2c316948b04a3f8cea19bc51f51af83ba427c24451ad8cd235b28d5c4e51a79461e2739186a3530984437445f8e2a1c3438b86690de61ae42af845f0131469e38d8da48edf1dbc04a51a59d5a04aa8b8c6bf0e3a369274cd1710e19093617e8135049a3a628d1ce15051e38ba701c62f1c05468601b8481090a10040968dcaa33f113c0ad8484a33b00f47f25137855e44da381c155089e1c0a70ec0571c3944e60aa91389e3f132c78f517b897e4522867c4bb219d400e26689829db7017c8bd8eda829f00dc8014127829e049a8cdc16109114666317875ea2430f5c89051978742078c0165195845e145a8c9c5e50a0946463148d6ca31f0aa417c518d82ce12228c4c2e505a5052e8c4814aa31702dc20b4dc5899a11246e247918f2215828c4c00f1fa9461e29f8e20a30b02ac00d80d505ca07528c1c2ad01b1460669184b2a2ff1434665517d8c6e04e4234517b807e041c88a5179844608fa8bbc36f072545d61b7828ca2e70ea46a8855ea2e31c6485b4f318a76) (ReplayFast.packedGroup 6 0x47c669928716e21b7c60a806f0da208d42868c9f19b21cd474b46df899e06447b780af07d61fc444a8d228913047c669928716e2063c2678f95189e111409b8b2d1662153c7c68cd90912327c11a806f182a1c143bd4489823e334c9438b71005e133c7ca8c4f026e2cb459887350ef630541ed84891f9a227420c87630dbd1dee26781911f824624056878a8e6b2cc40658b2d023e334c1f0928716e2133c1ce83ad081a10546ec83d508a617440f184e30a121b4460a87058ff60faa368c02f1cfe17521f0c04b073a0ecc1da840d082a37647b48e468383150c75f4181892e2f0408f8cd3165a032c598818119ae07041c3c04b073a0efc87483b30bd63dac2068f1083832f0424b8ccd1e462dc20c0cccd023e2cbc59583e116e23e6435a8d371ade1acc353802f027a131407d8ef3172237a40e081bd00aa014c11b83610d420ad438286d1070e060431b912887c3153c666813d00960e7406583bf07c2327c13384c507664a2c200915907a91c962cd8597045e14521f0c3bf199a04f4025839d023e334c59680cb166213147f290e9076630542f584f3081a174480c845319760f548a585390a96313c1f08cd8892f047c66980cb04ff11247188411073a44fc78f8ebf0bca18642b4864a831704bc13f86af2041047e08f8bc10316110c6a68ccc84970efc68a418b823e2f040ae8c7f03161d241eb8d4d20ee333462784bb2291062e08f8bc10316092c662873d023e2f0424b8ee91a9a04b486b8ccc892f092c662828f16e2015c7408f8502e605dc66688d1189d092e08f8bc102ba31fc25f811f17820f5c90e9079189e125c65d418b82ba31fa08fc3d70916032c598841b031631fc25f855116e200f41258cc51eb63cbc60a8c4f118e377402f80b502e6065c79a81951e7a1edc666861b1e4e05547e9811e8aa300bc730424b80962cb459883bf24261bec1d98c15049633320c5c551198a062c85b8b71077e28aa0c5c41b0aa233140c58ccd096e1c7c39b871b0e7a385424484011cd210ec09b814101ee313c65d91371d6a327a244c7230d5a1c6c70a804b07660efc5b88057005e01b485980f70ef6313a0c5c39d09162cb40658b31082238c40b084d1201612242418b710c32112c0c580571c8e1c8c64f86ad1a6515461eb80370e6a33340b084d103161c6c70a828f234602546dc83a90882100439284890aa242848f8418b965a2cc485b8da516e2062c60a4735806e0e8c20d84051bce12dc7278735026e1c3407b8c4f0e323974456518983b602ac057801b001e08b40329299231142c61b88392a143191c66b5063a1623e826b9c173118e30526b8c267240d28ae83190db19a622b66d28c1487ef0fdc1fa8128913b098466b48958b8e114494f84ae8fe31fc425647fb8322443c7b78dc70da61fc62588453253d123e17390a0865b0a6417382d286430cb41908a2a891b1234456889509261fc2246c48d113a123c3fd4a2f9ae635c218ac31506520c9451752d985760b340844a5d94ba2ed2962c39d09de3b1229ac5350e414ad62008464a52b09749624abb8caa2aea92bc67b25294416026925694d30e7488247638ec629a27a4c0b51e9149560269254a49b01349264dc5a436484a0c9c1931b890fee07a92b481e303c41fd4f21811e3c82759c39d1d653d361e78f4ca5af187c1ea52d58d3e1aaa969c4c52055456e0ba8deb898a10142228deb1fae456c39d52d1816a3d2426a52cf8c064232966c3a307814b2e1e09038a0a300c48284c37986e3e62125c4011d2104660498097088a000c392824b02314b26227804b082223446b181cb0ef5037e2cd859704fa142406f4e43815a3f0474a43e187c2390c3578e710002000c36052c7881a37624c9c60313254b161308cb6a587172c27f52c182ba134a95fcdab05154af62cb8dab1c154aee12a8dcca35f274473d5159888240aa36dc03100ae03ec03886db03e5388601c84ed04b614fc0ef8d3522b2388438687190a4617520c7cd032186378a0c5c4d10202231c6ee8e091c52062c0c782ed229e45e2805c4d102c2120c225810122a246bc80552b9877e0f9a830c02f04c21b7a68bcd1720c14ade2b78f329cbb061472e8652a56b12847494e6d802639b2959c29905ce1bc2958c61d061d4abe080815f03a94ab666085a919894aae6c380d4a553418471dce3b254f168c286853b07b21612952c5a90d314a8e22284b7254305fc741515da2ba084294fc59114cb0df43334a5d94ca297294ed26b05194a6e2e78d22a5330dbc1bd81daa52f43e455dd2991aca2aec94b52998cee19fc3388a5895771a4433d8abaa52f19dc3378a5495771a1c55d52958cde19e4526529385da45da903c037240e0262948c26719294a3e01e8652a08f05a48234df9882237e2946c6b30e22393a7efc44f02aa120a79ec41b096e393c7ef90f09d233a4409e8f3d0e8a000435c8e70a29711648a54e819d923a048704f39808202d40aa84111e72477e8ef90e6a51701046c283b30bd64a2626d84fe9b6311246d8513f899644fa1ffc5d1081a0ffa943c3bf20c54a162b883e8a5070efc81c526da22e066485a80671f3e02ba8eecf85006601448ee4de59bca49b28fcc44923f1108626584491ede02346ee85910b1612ac2108faea503132c224864702da121293fc4cf24fb16b41f5527b805e)))) (q (q (q (ReplayFast.packedGroup 6 0x159e65d8567031e2aec78cc5a70c062ae2532c56d0c9d262e4c48ebd1971262622e927d1976063c65b864f0c0618bc5524979835a34045da845d03660e745888dc516ca03ec05580af00ce29941ea897924d20df41f58591051925e67b784511a46114c5888dc50156019c05784b119760e5c4bc8cb9051a23bc28b818f0c0614344c449799976063c301898b148e25e24c5c3e30b2e350c8138d571cf62aec4c54a65815e06b46808bb508ba06cc1ce90531ede2c4458783cf1e32164c69185b90b960fcc8138489196e15343288dbb171e32ec1cb818f0b523cea2c9c3cf0966164c5324f19879e171c30f91809e23445c0cc90b508aa019c0578f9f06ea0c24773c54b07a934066808ee71961340609e8d0116ca231c7f981731bd6310a773cb111b8a3c8c5b24ed58b5e0fa275ac4c30c5e44a26cdc62f1b353a9e20a90089cff13ac11a8d2c9cbb290c7ad8cb48e0705643818e2f9a2a32e26b8ce15234640842278c42998b49f465c8d171812436c76e81588e6b2ed401987351ae238bc6214735976a00cc04a82551f9604b46048e5d196a3314351870d1c723fdc1d383a901ee08cc20084e503da1cd2662cd0f202a33143744e5d94863022717cc090d5e1acc6878711202a47f465a4d718d661c4471784d11ae138be359871120c635c26fdcd0f0de602942208ff0999b110c25d8551208a2ed40bb8ccc9ae742dc20d84bd0c061c7c39187370d5a10e42008e971dea324a6b8cf851965359e0bc91e49ac33404698cd4d176934060198551190232d43528cd91c2a3e646594cd999b232c426584491a022ed4689c41122c9340666c8cb1099611240178c810d4a3854049812d1ac1336602b84cb089200cc6a68cd8878b0f143514cd9a06e2ed266bc03300ae1b4c63984cb089240da369c4cb0892064486e910f20fe1b4c7dd8f1e998b05cc4688c429487112471747359d4e324a398cf5b18111c0e65a841b02b2231c6ee83e91e6a357452f45858e6a2d9208ac1b316222c3c4638ff307d605cc62185851bd60454659870d1a9a11245da814f1b7232dc200863b1e3d1616096812f1dd22ed208ac7311a1a16847f98c431bba09f446381731bd632cc2108cb907b2390428680070b0a0f1c08a4159996a056438d87031989056665a83bf19621cf41478a43176a3ba409690d71966387c0ac8c73148a310a521ccb508360efc6588e4f1b7232cc200900b18e612fc7978ef718851c0e65a8b11161e0efc6588a43176a00dc381871b051e393c1d483a7029e32cc2728401196e402c2a185ad24fa31cc2bc8577036611c49004a43997612f45218cd382ba31ca521cee9025a290c666d07718851c0e6d28c091d92013c055841b07ae0ee4284870304aa4a542a185ad24fa165c689857a8e070efc6588da518123b2402780ad24d602ac000870324fa0fac65b85a1230d1c0e1eb8173077e32c479e8cb30122106c5888b0f096a13446398cbb1e5e180c62187031e6e37ec837860b04e620aa662cee319711a76019869d10dd037e02c83db01bd123e3028d030bba15da0ffc1ff091d327e110802c89bb13740164c8d8c3e199263fc16d1919313e20284c31fad305620d84bd08712dc62768d70966302346984b2f98da31ec7738b9c965b02ac03284229657325c11a8b688e9305dc88f84470d8e1d248704aab80723f62523cd572201291625f8a43888e05dc1eb91491d021d240038f18946b0e741e04a2b882a409a4f3c5b51acd079e26e81e693cb28d41898a4c8943128479a49e38b96171422d46db846a1b6a0f9c03103e50cfe19f80da88db1014817846c93c334d44f08713078e34024f0c03922e522b629f889d87ae489a44ac5cb0b6e105a3fdc0e9094606923f8ca471486109452247918a46279203ac0751a891dee3bd879113c614744f347918a561494555477b8a5a148429389e08e8b01ac08446d189b23602362c043013a05a413a8d40892f1b2c3b0411f873a3dac78840cb80de047c6698b2d01962cc40ae8c7f092e33343688cc5098a1b145b8838721d20efc8278cd709ca44041f4907904aa10042d08cbb244618dc3c846c58d8a327c0188497199a01bc83b8c4f088a41e465d86d1198a395409680431a8209540ae8c7f01f613140ef82fd046a1d1460a903d0d46015c038474582ea3d12362c497199a01bc83b8c4f088a41e465d86d1198a395409680431a8209540ae8c7f098a027c66b86370a7e0bf423486a98d961d120dec1330d8a05d400181bd0d523bca0cdc4551f363c940cd906b1ef91c1620684151da91b4624b8ccd00de057463f86d1025a0544627870516e2456c6b98dea8e6b05cc4634705892e333403786d102a2313c222812d02ba3dd463f46d19aaa01ba24bcd4d00dd12267b5856b1d7d060611a912280df01bc6628bc1023e334c59680cb1662060466684490996122424b8b7100be377493590dd1ede10842d7863b1e3e12148d0840b082603346e382551dae3824255857d229e442c94f463b8c76159432090ca892f01bc6628181199a047c6698489099611245e0803723461a9408f8cd319021b7c63f4489982a2f0408f8cd303023334224806f1c5e33120c0cbc100de33149468bc1030201bc7e58cc48303047c669813d18fe04dc7ca8c4e80df125c6668bc1023e334c0c08c7f1f2a313c09b848919ae) (ReplayFast.packedGroup 6 0x13040f681f11359260e49185ad0b860adc16181e9047e16ec30382c1051a377492d890892472c8412d806e8d9317342dd829d05320834107804d09f9064626681911305130615b85bb0c0e26bc5148525144d0ef614680ae8527023402f803d0f7e1e0203ac1770cb213044cf406f852601bc16182c1144a01bc5e789f115a61684563892300ea027c1de4075958e01bc1498bcf13e22b4c03a8b0916423eac593407596422c9c04685cd0b920b0c160804520ea0a342a6809d161e02bc03a812d088204741ec86c915f1248e491891f1641248e2dd82c3056e027c2e182430196181c4918b08979f150459349f1852601bc16182c113e228961468ddc93e32b1c4f8806f0b420b0c15b8243144a0ef6584925b164e28841de4a25964e2894590855b176b42fc3ab4a25805e495469e8b1293e30a4c03785bb05860b0415b84e50b86032c30392670486248c5849157001e4992491d25b1442180c4f4491f89ca0b0c15b84e909ce2c2458990e904862ed2149c06f050601bc1498af1164e4aa4590429380de0b0c16082930b9216ec15b85c30cce032c3038283123d24860668086923f27c41f1891f124219e44914a2382d23ba2510c50d164d0a0e593828315e127c651189f1144a15c428e8a2097930a6414f8d2e9783139492e492d84ee0d4a037c5ad00de2c8204ac603121901be04a806f056e0b0c12185cd0b7624b483a84ff1612496c2748906925b032c2e485bb05820adc14d82990726192c58786311252492a04ac06f0b9a16ec15b85ad012a2c8430380cb09fa2c4c27391f6812b413c2e685bb21d20efc27f8203148e021a037c5a10b5a2f040378ad3164224b404a86b30e221adc334814f0a7e2c4c2ad84e521d124b659082b70b76181c2e4803716260efc37d860312592f0615b82c3048616b42d08b2115a62b1c43786b70d6619a43888d3f162614fc7de855b161213945dac04d22ad242648689090a3a241a530ca8907c62982496c649162e18bc538492992520c4c496411f89ea047a414c95712b219bc4ad482184c22eda40fc81f104210c4414417b806e05ec1d54b658ac64a22588c45524592aee1df839a955b48141cd4a65a3d2124252ec66f123927ae5dc8259192d26264c48bc893c32f043178bbc9333478c61c49978bfa159a4c7c3d1079600b24c5c3d1090d262691f8c8486cf2d1411a8baa86030d9c18047318e6226623f7c1e30ba11e465e78cb4849b0974126477b8fbe1f9421387e08ed30784108432f865e32da39ac73519b632da39ac6330c6233a2398c98f0a4a265a378cffd0781161627286f10b091c9e12f8bc28e0719bc4ef4123a3f6048a378c52b0a4e20222c2c80d118a14a445a45678ef627ac55787911559099609f82650c6e2782235c2690c6e3922112c067015505661128c9e822b435c7658ec880f311ac6588079196604546398b11161e058437d8e31082213443f78d6323363acc2268e1a80f3159c0ac8cb500f22d944568cb68acf11ac6588159196a01e45b28d73197511ae03c8b6502b232d42358e99196511ae08a8c7309a20f9c1d180790781056603c8b65022a31cc0ac8cb102ba2ed4235811518e605745da815919623e54621807916ca40c439a8cb288d711ac66b8cb288d704546398f95188605745da8137088a0564658807916ca00cc6278cba82b304546398db1196605745da807916ca00bc7ca8c4321661abc2678719217a32e40ac898884731da47ee4159898632ea03cc079022a31cc2678159089204040b090eb198a1b340eb8413031a192c6e38617095505662c28bb500f204546399287196200dc6598405074e1c4c38b87111a6e1ae403c811518e64a1c65884050b0a2ed401b84cf1dba30247ca8c43088a04dc1ed8cc50e4e11ac04c8553196d01e603c811518e604040ac808680f304546398b11161e01e411d823902b21c0c37885668e0705644638567981232ec08a8c730ace32dc6e78cb30c9e18bc845860314e101e603c811518e605646c9407980be302403c8061196a1614211841b0ace09ec52e8a0a8b0b045466943e182024a3a08ac585176a04546588b11161e0f8465a855116ca484c39843e187c232cc9418cd916c904561f08cb3022a35845b2411587c232cc698898b18122c4458781150e06056465b8fe51c4e00fc649411587c232cc4c58c09099635c438d811493170f8465985851cba2ed22c2c3e11a9a32ca1f0c58513160efc65883e11e562ed21f0c58513160efc65883e118123ba483b812d22b6310a4c5c3e118122d9407d83db1bea310c4bc9077176925e60178c368b0b0f846048567196e32ec317845d20b912ee0bc84bb08863a0a2b3cd171c5d0f861f08cb50886159c5da813d12f22d947cc86b51a6e161465b8e03197516161f085850ace2ed44bc8b651f321abc38c8d15217a32e24bcc3e10b0a2c44587919c8b0b32d4666815916c9159e1f08cb51622159c6588dc5199a2d922b3c3e1196a41dc6aa8c43025a396a1f0c1b307c232c44bc812d0ace310c2228f750b0a37aa2b3c567222d25e66808d551769159e00f8f1087c306b422e8d01176a414c0d98b11161e0e746e28b65098a3c44621844512f2262c24e84a319760e5c1ea8a650ace32e40e0818f196e09d430185a907c20f8c6b2456788ba299465d82550ace32dc8b0916d0ead)) (q (ReplayFast.packedGroup 6 0x201a6b0d07904e934f600b8d4106860272698c017003e421a697c5e509f91f761ce8017073e00a4080905886471f74424832310e91b8604684531dcd082612d86e083f707ec104802c80c301846914219857a0862696cf470875346e2dc920e9a23133471449838a86260a680c48101a61212674c0d9231603523b9c049055e09b40af87728e83110c25c874099b7144466cc22f1a86165a66bc45305b5334e16385151b5513761d084dc999b198c2cd4cc581b60d241754cb9869e324a659d0b7238e1c8a3b6c3d91c7d0bce179876c993f185c2ee864a992711fc73d48398bbe13f241bc8390d0e20da642cdfd004e450a639c3ad0bd611bc621c3f5082d30e61b8836f015d038607083610d4107fe1a581fe8e1f1124242446188c21c3a61bd2d71f6902c678a80b0982b008400880d498130b9419e8392845f165c117859a979f13e42bc4bc18816104c6ff4b2799d213a46524b219bba088c7f34b1b84aa413c5174b1784be01e2504c041076528165028a08961f10143a047cd806e14fc3e6476d84461db23bcce311ac60edc3bc47ef8c8e1fba584c26d243d299671889b11c8d289e2268619090d269e4c5923c8fdf12444d38a648c7b18f43218e9709f210343f78a2696032a7c550868714912be671d8ee295e3180c60a4ad38a2e35741188d44958f1024554cc352269293e8618603097a415a2c1c0571d920f5c2868582943f2a9c5548687149d287661a84091bb23afa50dc2bd057206a2503c35313e601e2502ca1b140e19bc5024a1b8cf619d450d4a09943e28243438a1c94fb191c53243498692035a53dc04b0822477a53ccf6b038129be2869055156528a617282ed0425289e13690a2944b18f43218d9e944316b42bd4a15888618bc775497f8c3225fa4f8c2c70572090a4f7c0370c8e12442bb825523551296252903493d3150c2d6848e9387110c8dd49b58a7e46ea4d9c155089e23447a481a88c27184c18049b1816e01240b682af081603724d7c45107a926b60ad90e7134f0f3c77e8f28934b49ac0d249a38b5a47224cfc4092589260e2d6859a92c718dc7c284051fc1257629f825f13dd253e23d847708fe3782491c0351d563bd20bec53b0b4605f248fc26710dd238e2078dda8e0b13e43828e96913b00dc09b84451fad202e31b90328bb30a541b08d1b0bb11dfe17886068edb0dec8a245d98bb20c9c1514755869a36323a3c34107251c266468da30af51b761e384b71fd51b2625e92328d3b15041ec87088b9f029c35745cd8c6e11b22d5cd110dd10a4e2218e808507258c471894e82c73aec38d41238c06106c11a89d6814b16ec15b86070b9a058c58482c30a2a0a0c03780a515a6027c59084fd123e2572052c5ab158e16ec15b86070b9a058c58482c30a2a01bc052913105261f1c29087c2814b0a0c58980370b9e2c0416082c505360a7c5788f0100b22be405281230d7a04b473e45cf8d922c5c1418b1300de17242dd82c1056e173c162823d099e032c16c86071636107c20b841b080a29e453e867714f518e6286841b241516ae1418b1302c62c2416182b700d618e4590809f15a61b7458085ab24a62c3c12e824317821a722d5c163161218e4590809f15a60a0c0b18b09009216aa36ec163161218e4590809f15a60a0c589829b0dba2c5c7938af9025e408435986a71a3a3bbc1198bc08dbb058c58486391642027c5698283249118e60b18b09009218e2364c06f0c2918e60b18b09050601ac2a784de8b8747e435245ab962e2c4c6f3812d24c1137e16182b70486454a141c16316120a0c8828b21158e013429f82b70586090c8ab806f07d20fac1d684c10c2a133c58b889d1635130614c829f248a036a141c3bf00de0fa2052c3db05360a7c78180a524f22be40b992471635058e0b1806f215207a403785cd0b760b0c15b823f0a2a140c141423d80de0faa0b1c2c303d20adc11e816300de17342dd85cf058a496c26084ff0a0615d42b5839d09be350c1d686071a4626040658603101627a44eb8a210836165c9348b1a89bf16ec2e684ff0a9e0b0c15b823d00de0a6c14c84df14de170c2c089b11366270c4e389c50bb2184c18f86830b5618e43a3876c89bf16ec7ff44c1858607a415b823d00de17342dd82c3056e181c28a856682c7173416185150b760adc0f482c3047e17340b184ff00de0a0e303856682c70adc0f482c3047e01bc2e685bb02c62b4c92882830982137c2818b130af213ac2a18a211429137e03785bb056e0efc3038a6e898317341618514850707a40b18ad324a2077c15b82c3047e496c36e806f134e0b0c2bc89a30a86137c28d89a482c7413c92d8d491626077c15b81e9058608fc03785cd0b760b0414d83a309d6140c4da8d2d0af2091c2a1828d135d01be03782550506058c928924d04ba0b0c16082b7053a0a6c14c8079162616b401b828d164e13041218ac7041a083c00784e50ade0ea41a9911d0e1a0e640e28d0f01621dfc57844c1850616b40b1806f04aa49449268b13006e168401f91d1225a288411984e50ea90a0e0b1806f04c22c820b1c163050601bc12a82c3056e2b4c58486c9209e090a141c16315a6027c584416382c601bc12b8b0e82c7248c5698163056e248c16085ad00de0954161828d0b8607a411f829b05320e641a9856f0982260c14144c18532) (ReplayFast.packedGroup 6 0x363c6b486491c5e21b22aac1c70b0a21d4012864f069e155440d4585838e0094065839d0b0a0e6c4338b270c5e33022c2c585019618a40e385db9bd621c4342886507c6217a2c2c39d004a0e8441c80cb004a0e7439a802b002e351c8ae4121873a032c0128d750241157640080ca8a43351c4044505873e1612090c793038e0094065839d0056005c09085050c9e0d341a78521042a17946c788cb0c911486012864f069e0e7429087270f39148601281690c9d141609083698196288445580cb038e37ac128c3e31c75048609081eb139a0e741cf82510547178420b4251802e00a4662415787420e740ab41eb804a0e841ce88390056005c12841218056005c0908ee71b0e08520abc5df0a090486090882d004a1552090c793004a032c1ce802b002e193c2ee86490c3a0d341a7886902ae085409081eb104a05a439341eb869a0d3c01580170bba055c10a839d03d6148440941eb8cfe0d341a7802b002e17740ab821506220e7416b85db03d6155440b8daf0ffe07b465282a30a7e1bb42ae882f0eba0da469b8fec8aab0e7400b85219a821c9a0f5c39d198104863c980250c9e0d341a7802b002e17740ab82150c92185c1ce8831108a048445c85550a41055e1d0839d09f904862ee80250c92185c3c9864f069a21141a7883100561804065839d002e1a5c3c48cc11b5e1cf47e48811024207ac0ab8c3d1fda3292434c5dd004a1924015864f069e185c065839d002e1a044188cc11b5e3f246a081208fd301bc3228c9e8fcf032c1e5801700521fa424386870fce423c9554823885222623eec82119811efe80680dc8e4f0484393465d86de4752290c1f119510d1e2f380dc838f0094065839d002e00a40e38d3d0f5a330432e83470f7e0cf41a2852107961b341f387dd14691efe01281c7073a330469e87be868f0e741a1834703a22084415882d0d0a208a32ec025073a33040e38d3d0cba0d0c3df465d804a0e7466087ad038e34f4065865d0f7f20843ce465d867a0d1400b80290f8e1f2c33787cf01aa0bbc32e479989460bda393cbcb04b232a22c7c3a110d1071e0128b130b5e1e642c8917705e2071c44383a1118214541ce82790e4e39720e3c3970196005c04e8873038e193c2c747998742230428a8b13004a16bc44383cd0b3e369c3cc87be910f0e846c088870b5d2c4e012839d255a1f0a393ccdd04c21c9a2c7c58f162622bc33788aa962719e434288d68b1f233c4698673114d14661d0858f0a3120f60868c5083db48440f581ed107929a653488d70d0222aa534c68d0cea22ba510c68d0d26233a17ac2f5119e1a4c45548bf9f2a3112458c8d30cea233a148c37f0521209e06582f50d0e19d460388d2901b32c41c18c74900f35a477548018d0e1f1a247c68510c90bd6343868d114d00961d082f5091e201c45f85730ade200445880250a5622046c0880290030e841ce802b002e22f445a882b1b02203410881ed1929009624788bf0ade15cc03782f5079a0e840158017004a22c429588010bf6185c7088a251b1a085441388698b1a1442413c39d002e209c6a08bac900301bc06588690cf619e44008a21074217f428a8a2511830aec6a74869874223046c0881090030e844348d81100122c62b7806f01960e8445885fd0a2214542c68a2505760b1c45c83930cf6219a45fc3a105ea123c40388bf0b5a144245fc0cb117a22fc342888114430f8c45048078742201c28a82bb0c19201e17a87be8b0b127c20e448f879a123c1ce80cb0f862c4c59982f50742201c6f58df5144a39f45108d810b0a29a44334a21917a149c4584807873a032c3e185a71986334c59982f50742288415d82ed0a2a201c45e4cd3879a0e846694a21873a2c4c065801700520e641c98a251442380c60483430a43074c06a42f59e223d1417a8f3d01963c445998f4505ea359428483cd073a3a042908b131cb621c445a8dab0b320bb41c982231442080c11f4e8181963c447a282f50c062312599c3cd1ff22cca6b2cd651d56231217ace8105ea0bc4436852310013d1678883cd091e3d127b4c51b0a3e20227a2cf1114d23cf628e851b118929a61c080cb1e7629a217ac2f51d0129a61ce839f118a37ac45a8df50aea2c4c58a8a689e77180c0654f158bf6185c6cf4da990e214744334887a52636a483845258a4a221a788c5ad1cb520ce41b88329cb70e742868cc29ae3396c40747999ae21e62775c3a1073a00ac00b8fc90bbe140a5e1c87f0a3a221a5d6d1f5175a2f0a599c3a10a220e74599850d0b4e22ea773c02b002e361c75dcd6904193aae29288089d030f346db86070bbe15da73ec3cd0742009470886171b2938fe71f88be9cbb20ac41385250ffd396e4008687101938fe45e868710d138ee42f88870d0e2222717c6171be92eb612b8bac9bd737ac46488c50d0e21b2701ce03114e22ac34188a29c07380c464868f119d380e34486851189232e30b8df5119619ec4624dff90761a044224df59bea19fc34888d29bfb37f433f868b11ad37f64658675119137d643c867710e137ae6f588750d0621c26f5c6910d16233a6f0c691114d376e06587c70d061f2a534ca690c2e0b6a510c3cd144a2882479c6c70dca470a089c2fd02251e3e1cf87c7086e10ac3c788f30f6d35ce2238e829ae314943e34d658a42148c40648078a5a))) (q (q (ReplayFast.packedGroup 6 0x20d43f9850506be22642fb80e5028e22cc6b485df101214046bd82dd04361f6442981b5052e0c640708d7e828f032c3458d471012361c16e821b107e07bc2ec41298ae20baa086c39d073e11ec151402581961a1c1c08017005204b419581291bd60bd419c8369028e03543ed8edf01ae0ac40dc885706ba04343fb837f09463edc012410d873a0e7c086846108ba105a0a3c12d019604a417a833906d20cac34381570fee06c40a3836101a2210416b82a50dde1c1c1c2414783620cac09680170052037444982b108c6215c1ae810d08c104a60968017005204a48478d8701b904a6096801700524aaa012ce3f025217d409680cb05ea0ce41b483811bd610041958687004a0e841cf845d082635ec42b829706ba056c06887db05be06e4230810d0fee209c1fd8591113620cc071821f056a1b3c0a382471b99056e195812d002e00a442080d505ae0a94376882f0c261fdc0abc37f03961fea094c5f501960ce417a83811bd61a1c1ce839f082e27442f78fb9253e210444d8833052a0b5c152835f043e1bb435080e50fee03261bf80c8824334c451a402582520094090812d002e00a406e908f01a905160a288c90d2a22aa0a2c68b0d1a228a094cd87004b1f1c0f580250196071c6f5825105e900960ab8029024204b41e581af0252071c01280cb07420e74438815b1bd621d41918cc10b1e18ac31786851c7e21940a287ed06fe128c16c85b509fa36a20adc1c703d621c20abc1c70196055c43888790cde21d40ad8317038e055c0ad8871019621e433788750602048409680170052416a0adc0cb038e055c43888790cde059443a41578196180c0658339038e0c04090812d004a0d1c0ab815b0625055e090812d002e00a40ab4347824204b401280170052055c32741af824204b40e380250196005c01481af06020de41a3833886f3032c0e381af060204840968025002e00a443888790cde21d41a3c61d03da1efa180c5211c1d06be0e380cb07420e7c6bd81af06020bd4438848f10e90c06090812d004a005c01481ed068d06be090812d06d234220a2c849025a0f2c1ce810d0602314462b86fd06aa121c3678145035e03443e942b187420e7c68382b11af50da61e5802902521e64092433991621a1c33d88d683d70ce40b2c02503da048409681c701960e7400b81650c9e0d2c157836901361c9c33d881a82cb1eac14c85e91e2a00a409683cb02520e7400b867b0a42216c23c80d706d207ac0b287fc86d30a642f48f15073a005c1a582af01361c9c4184339824204b40e380cb002e00a406e80d50bce43fc18b847906721a4c348852111460d362fd861700de367a19cc8610856219218bc121062704b400b802901ba179c10ac39d073e105a0f5c3171079055e23c80dd019604840e3887102ae11e401281ed025a005c01481eb01ad07b62f4861d0672192a0f5c157025a0f2c1ce80290252215c18b815b18a204343fb8165839620320adc39d002e0d2c157809b02c9055e09680170052148445385fb0c2e0c4c0378d9f0bce36fa090c1eb02ae15540908793038e009406583a1073a07b427e85b50bca37ac17a82151162163c94f8e3f106e0d346b882031056091c42b877506f2056c187434d87c6149210ac025073a032c0f581ed074213f42f285550d0e0da20f6c1ed03d6055c2aa81210f26071c06583a10056005c1098d81042a1a1c1a68e3f0a3a22da1a6c6930742360423e87350a3a228210ac1ed02ae00ac00b82150aaa04843c9802501960f2c1ce834d08fa11fc1a7880d1f7e09e21a6c3a102ae005c0f6802b042636040f588bd0aaa071c0658deb05ea0f8c5e141ed8aaa07ac0f642eb87420e7441c41eb83d6055a0f8c02b002e3aec10a415782421e4c0ab81f102da0baa0f8c1570aaa07b60908793004a032c3e386870f96032c23e834d0bd2364429041658e4e20aa0abc55502421e4c01280cb073a055c0f681f1198217244678557105605b40b245c983e2032c2aa86870f9507c60f6855502421e4c065847d03e20c4c6f088a286271a5434988c483e3032c2aa81ed0f26048423e85210bf611fc0ab802507420e741cf806f0c8a17243498841062607c4415816584f6059440643138a420e746508383062631bc42b8fa11a0d172644688a7086a109c3eb9097112d148629088af0cf6229a290c6930d02234a0f6c55502421e4c01280cb0a4211f42ee81ed0b92327c14088050d0220422e4c5f902420e841cf86450b0b0adc6db41ed8a4217743c9812108fa055c2728555004a032c1ce85850b922c34325834f03d916162ee85f907420e741cf86451b3e327c30e8dff03de3284189884f0d02216a290c1570a42210c44485851a8e203a2c2c121004a0e740f78ca901960f2c2d490c311920f8c240452182ae15540908793004a032c1ce868d0a421fa466086310ffe161441d47ff87c61eba2c2c39d0b091fa6345839d107e0c9c2c2c1ef02da3282290c55501961a2c290855501961a346a3880507c6200a0abc55502421e4c01280cb0b0a0e841ce847d02ae464c39ac89f0d2622d20abc3a1073e17e40ab889f0d2a1a0445987e9117116162aa80cb0b0a22dc345868d1166227c1f1887e8b0b0e74012839a8aab071c3d541218f26071c01280cb073a00ac00b81210b0a21d4327834d069e155410682150bca) (ReplayFast.packedGroup 6 0x25923c9c2c71a8636aa3c8c4f91a511e3e2a1826d179d1e3667d8f9518d11e067ce8eb682331b1c70a813702311ac609b8b50879b00bc35840b1879a02c23bbc2af02be3dfa3a7c21b0a251cd60a080788e4f452c7ce911286573a5c20a840d1dae13e41954707827a04ec67246fda53a35122c7c58f00f11bde08091368ddf04b47e546eda26e01e2370c0f112f91b062098f288d4326c4889914b229918f62088a7b1ded18ae208846314c90db6323816d04da0abc1ac835b06da0c3a311c6031525187633080de8c3710bc49f459d888a45f2009c013203d101e2a3859c8807101c201874e87f30fe420e46198c062212309c44d0671183e2028c0c8bef05048f645f5889221546f245ef9bb20ce22f0c2fd2079176e206834c87fb0ff44c745d9996e060c5f445d7a306299a190c4e70641172628490b88b3b114c19c45958c6e32ea180c1390601163e13690fa8b1b114c2a583388b0b05445f542dd81160b72271c4e318691576065838300f1155643b8ddd1eb2431a295c4431f02475a292c4411cc5148631b88d48a3b100450a451982a2141605a8f4906bd12be6e18f52894b409c5158e4a892704fc0998b52891f034410941fb86f2116a00bc01703f5121e00b86e088ff005c7584463802e289a230c0171551107e00b8c3687f7005c4bf43ef802e434a1eac0171ce50f3600b91f28337005c0cd4159802e0562073c01701cd0f2e00b8b30876f005c77d43a9802e49a2088c01702210e9600b91308743005c762439f802e2e3a060c01701810e7600b86f6870b005c3c04379802e18621b4c0171f5d0d8600b861a86bf005c790434d802e3c321a3c0171d9d0d0600b8d26866b005c19a4207802e081a19cc01707a902f600b80bc8403005c100402d802e00b219bc13718650cae136863d0af90ca61bf8323894e0852190c40507490c7617d8b10862f111c950430d8c4e0c32189c017076e02341da83b309e6253c4718ac68603150422282fd0d961a7217ac5fd0b390bae12a81f285bf1ab477a42dd8df605ac7598e3085af050470c42118422083c0f185ef0ba10b260a490a4856b399c6c242b382fe0f7c09b8efe856312d42d083ea854b11140868f60824304c409042a3802e02d40218f25024a3d240d48a1b01d203cc76f82b301a90a5e33a867b12d50a5602c83db0d82000c780428194363b4c0d44251a1e63bda123c0171e96044417b423185ce08146bc421b802e08ac118802c842b005c70592d705b107c64af852b12c907be2218e2a836304bc74d9278804b00940978776804b1e34619401f846a326200bc7af002e0f8c00f40178196005c01287ab0f8606c434887c70bba161478a41b18196005c3d587c30cfe1f3a014c1351865007e065801700521eac00f87ba805300942ee802880570d3c6cb40298f76005c3d580250d2a1a043e1834d0f9d007e34987c6802f07c400f82e50726009400f82e503621f3c0f882470f66034414082510f26005c04e83cb073e0b241b88f492302075c3cb841f08f207bc3db401f83e2009412387b30bce09443c980170056007c01487a3042a11e484a821b06da1e9c18e8078843707c401282470f66179c0658393056e0bc478a87c70cf21f3a0f8c281004a091c3d985e7002e094404e802b003e00a41a08345071a1e7410d9095042a191c51781f10f1d086e00b802904360352140c025048e1ecc2f38251002e02741d0839d073e0e5c1a2879d05020a541cc82cb0ba219144e84295868a0d0415f82ed144a44345174281856e0b041cc4251804a091c1ce839f0f66179c23f8416848f00941d0802b002e0e7c00f80290196091c2fd861704a2425414087c3014a1a3c2e885dd0f8d0a0601286170bf60e841cf806f0ba217743c74251804a091c7e287b70c2e17ec1d0839f014a17442ee84270f8d091e06580250f9e09443e18677048d094612887ff0f75094606580250cf2091e84f87c6843f328c12b8bb0843b097403c421b83a6347a10bc0371e5907be249879083d70af41668242838f348c07a84ae837f17b428140e5827203920dcc3cf066d06d61cf89ae83630dcc3a341af8bf2265a0cec329064105961eb917a82b7112489f4157806e0ea20a3c3bf141105161fc84a48253067c0ce412184be472a081c10323090436686907281cb1b8c82f40e38266456a05dc3cf0175038609f81be804b1f2c065802501c200ac00b801f00521f1c342909481c31ebc1f180e101961a0c3e140e1804a376c46240258f5a0384012812110bd038606585db004b032c01286750f9500960658381004a38ec01280cb05ea0e041f18dea804b00940908888804b032c346855d01c200945348145253e16d4140810c804b0384012855d01ca04a40a383e30a32222c282929f0b6a183c31185010502200c43d887f0faa21f4425888105ba08742eb80e30bee0fbc14b835d042d051e09480cb0d160e846fe88b30b2a22ec6a38f688253032c34585df0a0204a46fe888f0fb2141441140e18aba032c07081471a8e055c6fe83e31115055e065868b079a301c09081571b1204a42cc41579106200c43f858d0a3e22020a3c0cb0d1a051a070c55d01961a34070814794d205146a3810d821a227c094c129100d0436402858f0a3e2282072c39d073e178408687e7082d03863ff855d01961a2c1d0839f1bfa)) (q (ReplayFast.packedGroup 6 0x1afe35f871d216d234e26180ca87c305cc1f08c5c90db12dc22192a31d0621b461e48758c5e21d4274909d1561233e27a84151bc5233630190569197143452f8a6d085e25da434ce871486233466781730f9e21a2464d22918d906de268844910aa06da462c5af21b91aee01786ba9183361c86180d887db13441f6426984d2026245ecee9209e0efc0a390e90406248221fc4c9087d22ee70d88b9a52e067465d4537806214da433c44f10cd22de265870e8a5f169c29748b5899638341fd870e91671f3c63c44ada20211ec72a4291852212b2458c6030836254a457caa7114a1992185cf4b0616400a0dbc4d10892437488386f5101e06dc31d4291852212aa29bc603046a13a403892d50a6d0636265844920fe12ac0c68dc71a46223468d8f1e90bf023c42f463180f218c406548ab9fa61f5a21dc4050875200e0a98802914f0164611462b82da18aa451ca1519a1228622a8338913f18a41ad41038156003c081489b825e2d42282c44f02aa1412249c49316e62d7c0988b5489270d642498b5c913304d45a848979e9e1fa21c0c38103a9224e2758c4087870bf412f83c2911f180c32c869689ab14fc26a4191811a1124887839f032122360b390ec8d7b04c40ba8f8f11e61af2445d1210ead222685b841b1a59049e0c48126907705b453e44d58266111412f84d48c4b35846a44359827e04e461943518c4a0d62174c35105d20772184c3090c4a20ea2cac62f0b292126130902a8d53394c2209001256a3c4a321c26910911486119916e89ab1354290451988aa146226ac2fd0d510d66313833886070abc136911302a6200c26a88951d5a0c0c321835890070abc401488780be02347ab8ddd1aaa0a346a58e09045202f2322c16708921bd426688550c89220e062802c910310448cd487f807e453c03f46318c6218cc664487d88be3d9a05fc3f30901004e05f801290f73b7c62180d690f327348494877939a361c6a38d03203921d630184e9155d07661ed913c829b05340ec4873880a2032438c8e512a210bc21489650c162522436c17307c121a64688c4a90cf055442d486580663c22430c2610ff1217e05a91970d411f4e16887d290b738d47a491510351215e1eb8f62870b0b141618069070917262e4849490a71014427ce8d1b491b7602c83d71b4a07bc76586dc90973cd459647f99cea21ba0b1c1631dc50c1e18387f901b921260a08ecd05ad21162dc92c2908703ec19946cb8d961c8a355c4430f6d1186209840b08c1194669586ab00e5141e328850709f637b2420c1010eed20fe6388cad027a2ec210fc21f19462f1a089c25d0225199664686650c420ce22d5c5ab10dd20f66d18528900f296c403883d0d261a0455c483d900e296c52b867914a520ee40089cb011e0ce241cd0c31d2d20de1448ccc8cfb20dc33e89650cf225a241bc95b12ae19dc4aa470ba2ce1c2a350d2410d4100960488024843f0c4410f47efa2361fba383c70719051dd668187748657493c1954835874a3b6a123cd99048d0ca604583350b220ca405748338b0229ba31dc06f0c75108621090dc82530e94094483189b2336a3f7c16d0fdd20be046894e8337023c0cd428b859e0b2c14582f4905b0f540d540c38186004a415c5b70b8a1932413c2bf059e090a063c0c70025209602f80ab24d6023401f82bd05a249d41ea81f71cb1208e0098f7e9037246452e891a8d230aa41a9468b8e6610e2343c60314b11a0e34386830d161a444b54683926a1a0c49b481788a2335a3bacd871a8e083a344c6890ee91f7e70291c124e21a4c4b6468f92ca25a433789668cfb1a3c33e896c8fa31f943ef84350fa10e4601f83911b3a4452294c529102e1a4433f896c902f259433d89688d0f259c4b2868712651dd6347869514b11c2e3ba870b1395204e5808813154a1a4452648138d161a243418a4a902343e414b92731269203e0eb90b103b91c0e4f6870313b50dfe1bf8214901b00dc6e5432590120c923ccc941127e19bc4a14327943e495c552867514950c9665d831fa38243e218dc31f0636406a18fc925064a24aa18cc31913ca28f218cc319064e0c7c51b4319945a0c645184529926624d433b893883e31e640f8852d0a522582404c92712520c6419389248b3701248ab8213004e078406a91431e0d0dee1bf837b0b35201665d8809100a2f52404c141026a3192403ca5b15462a7c33d8a48900b04e45cc43158fca1f8421787d0833b0c544f9819d14660c6c51c431587020c544f94803816a012496880dc85bb39dc16e48018c4e0c223ffc7750e160c223e3c7c713711ff6021907a8ff70dfc7d847f78f1603623e3c9dd0cea277a198c6330f8d038631980e1070605cc91a83308fe7419c73847ed80a234ca3f4c9a501551f9e01c8f708fb700f43d340fd80920abc0af80fd14fd1f66885879305b233623ebc159047d1f5622281371fdd194e22783ca830f00fc08090ef0292194c0c384d48fa700f48e747cf80b21f3a011c02311090b260c282c88f9f45c475147cb806a3c023e3c4c322511f0e1eb841b096e43c23dfcf9d1bd91eee1eb91028f6f04f49694503a216278c22d85b90a051ece33084d28f5f02dc05a845a8f57185c32647a7811e02d401647a3a57e16623c8c26f0f211e7611a8c9a8f33242c483852712191e5e301893f20ae) (ReplayFast.packedGroup 6 0x3cec2ae863109924a92090ccc900a2412443286a5198e1b1c372828f1a6a325c83a819b00f20484623409b80ee00c430e809b024a25247744125898a3ba409681690b9a01e204dc03123ba01dc30e8b6d0086477426283a30146038c5a88151013609945b0826b03360492132c04302a2026c12a8d3504ca1c5438680790dce14fc0ef89c31f9e0c745b5461d87462ee45de84c523ba10145a280e3171a0c8438687131a6e488c03c861d1006110422a89b5177518765dc80e3171a10142628bab0c3a00e422a884f177518765de8bab1a6a099438a80790dce48b417d8a2f2389039e25d8bd8806301dc68b81b30c3a332c5dc8cbd00623ba43508147077e4ae42c6900d1e76422c53881690c6100c630e8b690062137466340318c3a01dc5dc8cbd1a2e332c5b4805119920f6c018819b20ea311c35e807880630f6c5b48b19014a028c64b8b2b01ce00c44fb8175188d1a8626992b88c3b1a8430e45378b5214da350d0790aba0e5c31886f8837b03ec0de450786f2141a30ec077177a2edc26285fd8196063c2d487968bdb152c2a487be8bb716a454f909d154114ae317860314e222141bc8db48a0316a443a44dd8d7e4342235cab71186235a1cdc54b0c390d362628d1717b22d1c0bc922080ef01dc1a68cc9073633047ad8a43199d0f162c68266873701dc1a68cc91b1601dc1a68cc916da03ec0178d671de60f14667434d80ee0d347958cc0869b01dc68b8cd5164602941a690e9028e17ac2008e91199e0a542ed8c4a869b01dc4bc8b6c84cf113c0478bc11fbd06c60978ef080ef3bb44a881b100ee31120d8c1b100ee0d3413381b3028e43a40528d8b073613cc14a8b191f3a3d6c2c68cc687370a543e58c9684cf2bec0d98147080243a42f580a51b16103462380251bb21314748833918921104229902b1c8e099c61d434d80ee25444a78b50868315246ec84190f0106c603b8d170362254462d41b18362051c2008d171b1631340978ccb098a111442441b184c206c2199cc6706662e020d8cd17108606c45ac4333825e081e01791e683cf1b5404b40e19a2e25e45c04077811e0ccc1a0839b00ee2c540f38077016a1314103807904c2190c84184410d6e1ad43808d6f01c2032a103c45d0122444c40187dd080211043db4077814a43a40a383bf1b1616ec206807716320d3449f407789e6139405280b5011e131409e846b00f244dc0a987270a0217f43988077040d0e6e1a08333011e13749488c951f5a1adc373839b197a3c9c227833905f614e483e439b992a131409e839b09d211ac03c815311e1137601e80a5016a023c87481471b161054206852b192e2c647d6834d1bb21abc66383391a1e3ab4781804f09b914ae0a3841521d213941df803d016a023c262813d08d601e40a98fd3056a1f5c30384d90e610d0619980b51a2e028c1a085ed114e098429f83db095233ac0aa88d1000a05cc73744a987b602d468b813d210614ac25486b70d6a33bc0b987011ade11548e98cdf01c233ca2f6c0a521d2362c27284f31652332c39384c5027a20021a0c3331a2e0d046558fad0d5e343c2f691cd19d517b665584c5027a0e6c27488f108d6054c66f4341811e345c87481471b1610046658e9119a2485c4504333811e17b41998341162a2d9c4bc81e783ce32f21a0c091014a253c5658f5b16d60d042a480cb11760984393860304f22462199c33316ce4a4442143338c7a1a8464b833316d11a86262813d12f22d8413384e91c9218bc06545ed9a2e2dbc661863d12f2332a0f3c44f0a0a1a842a4833881cf023c07383410b1a15247ce40e79bc6012c05a83410a9213fc2f680db25b2079c0734955a092385c810443d87761c7c39b843c92a309840d8494f81f6418248fc91f1c2e1fb2199c0fb04ce0cca151c0a30ffa05446a690471dd21464092c0b502a2010c151887b11de43dc092494981c605446254519a08e14624a0d04f21d20efc942493f9eb6331a49ac1b3014a24d41c3829515f524d60a384011d220a5462449279c2a249a400c46b00f104960a880b5024a2004899492b812204f44c44929a3b61b0463f4927806a39c222bc45708b20b6c7d149259c8e3382472c2d1057e0422073c08f01ce1e9a3fac8e511ba0f8c47045cd89ce173208fc1b5023d1aee7478e688b571e0c407417f99922db4268816102fe312c22791a3234d05fe028803702fe16ac77f86bb13ee095409a80f7046645bc65b420989d200c411a82088a4300dc267844902c243ac8d184010d4a373403687f504aa4a5407b852086070cac18142e9871e0ba2283c04d0a0d0a8e0a882a290ef00fc43b492187ae3dda089c1350225242e12c8c988fa70b143e948c1939a2302191c3d1064523561e792bc8b7716ec46a478f8b5a1e3a070c13f01c1241e2078a1c83df0f5c0f742a3811e0a8a108d15704210c4e0268312904b0b1441241b78202058468881b711891d8e26887790bfe13446c584110ef217e45658b1d0ec600bc65948e3989642cc66448d786f2192246ac5b30b7216d475348bba186340c7fe48338b4e20ca073c0e700d121f626183269083210400d8d928a6b143429a44ed806a14ec13384ed10f91b8646086e101ad09ee02090e9077e279c0808d931cda021c00c80630fae35a477082b905ce19b406a91e102be38042d7827b1175))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc6f38f0118c505a668b8b9701c62f4a073c12102d205ac0bc8d1701ce2dba0bccd171985039e07d803301cd05ae774816b04c505a607081211a2e05e405181a3031603840908d1702f2028c0d1816907c623d20b4cd170242038405181a302f205a43ca88f905f6199447f42fb8cee19c447d909d11f9062e0b484c911ed05a60c58bdc824300c493e81690062150c2d68ff90146132c18288cf0242022c823858d075219347c1822f1f6615dc92c8488824300c40b4830513d2132c09085ad0a86038417d849b045e165c41885150aee20ac3c7824103e10bee4f484cb0b5a150c0e084911a5215dc1ce845917160bea248c4ef0382008402588cf0a8616b47fc8d15075a3364330849f09820ffa22cc345070e36821cec2a302e10b7693e854301160ce42d68ff905ba278c02183850e4a1ecc3d784a5045a086c6a14169806249f40b4838b9a9a134a116c5970b321e8c3d9822d04521ebc0164169806205a493e4315919e150c2d68ff91c6210442778c3505be12020b4c4d300620c1409085ad0a8638c475082df02d20d32182c121134600c2090c0310b5a150c090808b208e0c5419c927d09a6126c66c872502eb20ac2bb412181c204840ba83970aba0c120bac03124fa00c42a185ad02ea0e2c1518cd903660ea21c5c03124fa00c40ba85ad0a860e1c1c58d290aee0d146d083a901bd0e2e0188175070e16b42a18cd90f260ea40108fd3073236821c3c5ad0a861274251833907163e0a1a6c2731f650a8e2d685431a520d3c2bb41ed8b5a150c16f87d904da3eca0bac0310b9a048601885ad21ba00c46c580a301c2068c151816d025a150c090817503da0e5c2ae87eb067104862d6854302420d342e78fca8547038401880a303460a8c2a181ed072e368419c42a39b16150c2d68ff90fde09b432385ad0a860a8a1a6cf5b18b10c0e2a1808b06060ce218ac54301160ce4774830388e649f217dc82b0e4a128c24f83a91b42408c18a41fb83f60ce216fccd90f263ec20b4c0a301c2068c01885ad0a86191c3c784910aee09542728cd90f2605a43ca839c85471f642bb41ed889a16b42a181ed0aee11c493e41ed99b20b6446a82c71a850386018861d01c207b46fc851904c7345c66584bb19a107b615180e081cf345c6b38cd081c3187404780311a2e028c0f680e701c2115413180b5119e012c45084070a8a0b7c1c282fb01f62b345bd83ff1f3a0f6c02c84191d2e0eec5b189270e350bee018861d03da039c070808f1142151422a80b505be0bec262804b0146023c1c2854508aa101c46780b51a2e25e456683ff07b6016420c843d0c062e1a17dc61d04c61af216fc407119e345c5718adf168e0ffc7ce84191d2e0f6c7e68bb105be1c8a070c61d01ce098c17d8f5b1a2e038217dcd17069a2f4a131c63d03d9081e68b8b4709ba2f62073c03103da18740478d1701ce115487488a108fe158c68180a5070e0afc2fd886b168636cc94b40e7840e07b4018861d1a2e49dc874814709de13d420080e7016a0f6c02c8f5b16822cfc67b8caf1f3a04f401a914b01263bfc65a86b702e6098c37391a50f6e0bec1e3907c81cf345c0738bd2840f00c40f68ea11e7107b630e8d1703da11641038ceb179a25e45ba42079a2e0c0c01b84a9204a210c352820704aa0964147812d0e0e338c41f44a99e562dea181cd1717a647745a34251889e023c19c86c104a107b622c861d011e00c468b81ed114214e418186a119d62f3412e84a88d431a84795861d0d7b345c66546a18c3a0f1668b8bbe8607023c450853908aa345c1e2830319d6337c4018cab04b212a2181c08f114214e47958b39167633941818b11195a0bec12c81df1a3240121e2c4551a2e2b8c56f8bd3179a2f1c18191d3176205cc01c8f891c9907b622c861d1a2e07b435083c519d51a8630e8d171e563d6c67b4459889e00c404780a3067215140aa8f2704a23bf47c3840b0d8235ec168825b13650a062a1808f067211641db85ad016a05443ff828085470a8c0184281a2660dec140461d8062150c0478339089e0edc2e6c4d324f916261cb880889d313a4099813d172d13a69018bd2878b345c25d8cee81c3038467b435f877e2372148c44909960a4412d8ec31b8d062e6358cff031633ca0bcc17502f2319a18ec4c9098a2df2182c171171623aa135c27711d106a620e80ed1c6d04867ad8b9280ef113c92081a900ee0482132c5e901b1096e26584491bbe41fa03bc4cb10a900c60188d4d036600c403b8d17177e096c5a280fb09ba2eec1b484cb21ba032c2d0858909921fd483f895b139a354c8e0425b80ee2b5c68b8bbf03660294018825b04ca2edc6f2814684cb345c5df844903660da42a4858d15ae2ef405283a309ce04845e08b8d1e3e056c6978d6b00f209e44fa89fc84b700c403b8d17177e02940518bbb097e05e412d8d73171907b668b8f5b17b106a6047844f02aa02d44688f271e920d7c0d4830521ee0b445e080d903da44e212dc08f089e055405a88d11e4e216c7a4835f03520c141688bc082d305d40bc8b570db630fa092c41b08790486265808f078903d622484cb082238c40ad8f1f0bca375407a84ab0cc2386a07ac0f51a36348a04dc4e904b607ca018c03100ee187404d8cc902422da4774812d20ee41e4623807902ea23cc3c48cc90196) (ReplayFast.packedGroup 6 0x3dc39e8149016a147406b41d9828e42bc1df8e9c8327117406589e10c06008c1208367138e42744e24023917633840118a7109f6235a0bfc17f177506361df8dce82ff2ee4044800b09a2002c0528ad70196037c25e83171719029e1ed853f04c238943b786af04fa029c17a854b040d037e0478fa102b61524483408981be022466041438c2a002a044c0df02fe0634044800b032616840ec8265099e050c5bb40e1898618bc07041d980162d9c13186b70cd2076465e4193847205fc06f818d00160224267819304cb098c35a8d370016032c75a88be84c72084437423981be32f40c6800b07820fb20ecc16103b1064e11c8b76831b037c660808902fe037c0c68cbd07b6002c7ca80cb188a14fc2228f3f1d69050e2618142831b002c0448193031a00640b081011a22381c37a8c1505da1d1a11cc4c304c5022606f8cc102fe037c1328cbf01122d9c028802f123e325465e8443096e0acc6598643188a03dc3764089997e0f0400584d10472032c25e808884cb037c17d8267051633c413284c30c5e0c12145c28b0c5e12dc14a83058c0642341f180e084cf099c00542fb801613440b08101007a06a446081d702e60bac67886032122254a175c4af1b4909960058101052a33c426186030b5218bc1328cf110ee340c2808ca6852b002c08084b70516180c2d4862f052a09961328a9e852b002c43b8d030a0221b2132c8c3156e193c1bc864902be4034132428b896e110c00592a307c23a0a133cce71b4a1c7c39b8ced097a2bc420090ef062e315a131c62f0c06176a0bfc0df176d050e317860301c3256484e895681bf038406f8143001643247ca8c4b02fe40c4664417f80a2148413140e181be050c019806b001643240708ccf07b61174434817f1935098e7168c9a843f1344282914b04cd050e5de800b0286133c06f8263177210147c2870d0e261c6469b901708323f745c68445043e032a131c00b099e00cc22487710e1a47f20a1c0df177a3fd4912901681cf34ec2d090dc81bf037c0738b6d1dda050a11cc1611181050e06f8b4501cf039c11c8263006e002c07084cf0285098e0058dcf1576002c64d84eb1d121ef4386818d0e32369466742399dda039e0738bbc843f18bc6e9418d8c2a112419a818c81cf38845d540df81be2db477680e683b3464437a40df81be039a0a1c0370016332406583db00b2101472684c30e1a227438c8239189503866648853199d037e77680df001603840c3929518aa20342028cc881bf002c05180de822b101400581ad0886214c36e811503de4a8c6d2841b000618dc31a862d028614f438d83f10d9e1caa073cbbd168a002c05180df030e03845dc8b8d03b201e2070c1010092057c07e82af0eee498406c8ce9003647642f3887f071a0ddc95740df820213440b08e2903ae0dc406f8279190a203a06fc161179204040248e37055e1ddc37b8c15004e20b41b485490c8900c60af8fd0801700c468b8c7d043e039c02885ad0a86002c8608d328017002c10f80df00621e4463640df81ce087c2a185ad1ff2002c070803101be029c35786a31dea098c43780a518da09543824263973613e419588cf0f5615da116d05714e1039e01880e716b5087e0188c7b001600c40708c7711a617f2103c719014e405c1e783408307282c4b8842f1419039e005824b0016060c07386248307002c87481470bd6039c27f84d9077e4a2c0708a2f04ee0104051881d0306081c10f418386720f9411683a919b1039e00583bf21d2038401880e70306087a103c03101c2002c87483bf0307340c63d852b0195039e070803118ee002c051828b21d213cc0a38031014a31ec29f805903de31e41cd8f9c801700c463a80e701c200c4103826318ee10140458543067211042d6809116b63e1438687131a1a34dc14a8c79076e30cc823807906b2060c1a3800b04aa09bc73f8c6c852b3e143898d370e2a34ac20285ad0a9e12dc86b8465025a18a45978fb309d60baa131c207043e00c45ad8c7b1f0a139c29f871502d719a40b580ca840f039c04580e100623ba409682070a86027c93e8339096a110463b8aab18d9081e073821f01c2413c12a803118f60c84273853f1c421c54636866920ea18c42af40e7806231d413180e70b5a150c103821e84c7039c01b8031043e10146dc8c7b09ce098429f83db08bd087e070803118ed081e2028db9014e1c320dec62f1751062e047845708fd05ae31785a90ab105a622484cb1a25048619a825b0956346c1f98f1e81c3353468b803118fa00c40b480e701c2062c09084cb24fa31ec06585fd0c064184208827f031e10cc4484121806205ac090418b80622d6a0b5c63d01c105a66c580e082b7023c227833881c3038401880e702b6290c63a415b806204864598c3281cf00c45ce40e1814601de047844f0672150c03b85048063345c070812101ce00c462686bd098a06f4071cd1716dd00c66a680e300623a842088e310242345c0b484491e3e056c265857508fe427410f881e82d3038409080e702d2345c7ad833282d3039c090820681cf038c018894101ce038c018812101c2345c1e289351995039e6c580e3824203840738d4d1a2e330c68b8c4d01c6332a073c0e10242345c0b48d170242039c66181211a2e290c5df416982d2316c5e6829519d505a668b84e902d2)) (q (ReplayFast.packedGroup 6 0x1468b806d19d613440b081b703ae33bc0b982ea80db008c01e800b0202001468b8037199613440b081b70dc210041d380598e1a1c640e74023801605740a14011822a00140058d170022029c5ed8b8300a200bc071848b07b6008c67c878d026e111485986af0d661ad438c86a71a6e01b2011c0e300460162071c0051a2e029c5ed80111706014402c800b19f642dc3e7871b0e4631a49648e150d8633e43be81ef049221ba053c1430022016400581d501c636c47ca802f1a2e00146658c4d07b6029a071c01101c507560718239039d038e00280e2828700141e2401180b200140058d17250e0efc0a390af03aa002c02c8005250e345c66881d91a2e002c0028059250e43a41df8147080242bc0a18bbf04c217ac13d8dc10202181c0438e6d12e608c425a8f7f025a0044221902a83b3002c02c8005250e0efc420827a8287362c02cc059022b0574005405982f2050c02c81150c5200140058d1703b233e436e826683b33bb402c41cf800a345c6d28cd080b30454002800b1a2e2f345708bdb02862f4c0e7805917b2133c5e98bcd17ba42746c786030986139c54b41cf800a345c0a18bd3179a07fc5ed4143800a16bc0a14115822a05e60028178822b04540e780050016345c01b81d9043633e4202885304ca37420ecceed022b073c0028d17179a2f6c0ec828b17a5016602c8d17000a2c9408a428b97ba180c14541d9800a345c0e781d900150a2e202862f09862a048618aa484cf379c132c1370f19086e002800b1a2e43d45218c690f9e33ea104c0051a2e1f3c62641ff800a002c68b83210e1a1c646d290d917b1076687a8b970f9e2f640b0870e83ab24ec20d8cfa839f00140058d17099e13440e78cc3006e001468b801103aa214c67d41d5880a393c0028d170e2634dc45180ca839f001468b8bd3179a2f6c5ec8bdd0c5e1b72008c6bd000b00144f48005002249f20e6c5c50c2e1c92087c64708ea3a5c13940a3839e1f8a008c00b000a150c2d6810f099e0044051806905be1ef43e085270f8901a60348d1481d716b42a181d480d316b426785431d7e235426882df00d20a8c41587250a2a0b1c7d840698a8616b426884cf1d7e0b7c69488d509c20efc1bc81cd1cf6317c1d787af06961e9c10d80d501d601a20e6c4cf0b5a150c16f8de2821f001493e80051a2a0764002800b099e150c00885ad0aee0eb466c879305b2171c20e81cd03a2043a0e6c1cd0ef5076600285430b5a002c267857703ab33643c982148023002c0ae800513d200420e7c7e508561f82076c0ed1d6d06fe85382f71305004600285ad00164364002801124f906366ad848e802300142d68543001613440c6814902be073c0df8d290aee36b48d781fb0042004406d81ff03e106fe005818d02be001426885ad037e442c6ca834c837f002c002818d02be074426885ad09ee06fc3d58529019506fe002800b031a16b40e781d11a2a150c7d9820b040606fc639810f067106fe7b683c0831b001400584d10b5a150c0df865d03a60634694857718120d148d780d8831b16b42a1865d1ff2076488582531a0a08bc2cb84d9031906fe00285ad0a86028c00581bf0aee08240ea837b0ff60d8c4c14209800a34540058101078107662d6804909ee33a4157820b1f6636544e88ec706f106fe68a83c109a216b42a181010fb207b466c879305be07540c380c9042a1e7c40289d10fa106362eb81bf01b1043e3cf80ca800b002c0ae800481bf430c681902681530bf46234089a2ce0c3419c400581be0224087802f000a002c0548f951896332447183db026e111435786b30d6a032c38c86a71a6e130c70e8466821f02a45de40898112001400584cf250e02a45c286031b622de4261818f12ad0386216902a815300140058f9501be063405484cf0196180c0708c4707b60144130886f0a7e043c3578dfb0e3645a2054c00501be02240c6800b250e133c7ca80cb16a22da42d486031d6a11141ed862f09861d0c39d86f30e72343c38c85390d2e405c2ea86550832142425880a90b3d06360658089000a002c9438f9501be07645dc8b8d031a16a41ed89e10986111429f897b04123e5c3ab8bab0802156427286f083b30014044800b250e2d120c9caa5133a00ac509418d83262ee2036c3bb1c3a3a7c036417f8b7246e206fc0050112008e6d8800a800b00146678023000a022400580df02fe4b24017800b216e32cc38d872301ee385439e86ad0d861fb43be86e9014a332464d827d02e612dc89b86a910de0cbc049417f8f9e312a06fc0051779008e002808900462dfc1df92cf19f9008e002808903b22db2002c17f0112037c00583db00462dac017891f1932063466380051892029e222872f2165001648f8c990b76029405a800b029200bc1ed853f04c2029c00285a10d4a1c6c7c58d1d0a3e17520c6c00b014a1d8a011c3bf031a006466380cb0c0618bc011401980820efc0c6928b056a04046c980870032018c11f833905ce47844f140df82fe022443080de84c7180c25e895684730f3438d40df801602941ef80cb097a076402c8acb083616a43019017024a0c5c38d87210e3e03dc5a8873d0e721d3406f8b690c5e366c4908699025a05cc1c040df89a2037a103d1ad0e8505fe5dd817f0112016425b83df0016032c3018da5062e049438d8b8d0096) (ReplayFast.packedGroup 6 0x145c0ba926f05960b0461c85d106f220220f9c11f204e011c04e80c501a6233c0ae86eb1a92250404f83590622022c0f983eb0ae616220f2c01d03ca1bf20f9c40704820f8c3028cb90aee15143a78566823f00446a48255008e02740968941013e0d64045856b02ba41dc2338ebf0882139405281f316b62d445658749023e2daa0f9c1f31876327417e85410d9642f20f9c1f303be1b642f086db1865119e0458d490ae215ac75f83eb19b21e4c24d8e0a85470f5c15143c38a4614b4528437d86fa0852125c543079602b446a83ef04950ef644b8d4486b3411c03c43038e661d2a16ec37d015d092e6a1857682ef1c0c3bf87c682eb1bf403281a5077904fe26983ea826304a45bd40e58a2a2352008c13101ca022c2a1801106d21302008c131002235341ac413180220ddc07285ad21b20fc4072808b08ba150c19c81310496011c82388cf14ee16b42a181b5080e3fe453c81750ba104c607283b7013e0dec24487e708bd039607283cc802303941e6813109ae0dec24581ad0022092c16e4131827e04c40ae8d4d071904c609f83c3208e05dc18181ad002204c42574177a08e05dc181cd4d08cd05de2d69047035a0044385848b03461224260817705fa0c0c4c644af9a9a14021e1c0e51a9a0f0a09fc0e50b1a411c0ae84af078a04fc2c285091dd21d2429e458d82ba122c22e85cc8b0b110c7ba40e581ca414a2c1c08b011a0f82072c27104aa03922b1ca450911039603c8d4d20ee1304180848880c3018425d8fab01c9066e09f84c512c50396072907508bd039622f80790b46135c21d853b04be25743d8875706ee03940cd848889af05741f8443b9a9a13020a8c4910e920d7a030c06100d635340948ee9025a05740a8837b07e214ec24483d9088a3de2030c3bf0dd644045239219081a021c03086d11ad2232a21cc22d11ae22141f188a48773230c54f8ab706f240321b5c5e711ad04961eb812485c716b47d2405da186427478f405b88360f5c20284b708861c3438987190e5a1cdc69b8ec90772248424a843908761194003805b00ba0dac30885d305c642ec39486d709ae16c22acc42f123109a6136826889ef17ac4cf426984d224a44d884f7074115560468368892f14fc4ae8445092d0016002860e8a7b00142c2452b800a1762067c005019d0a1600282848a430014572451d800a2b9a28cc00517d914260028b4c8a0300145f244ff800a2bca274c005184113760028c1089b300145fc44c1800a303225dc005169112c60028af4895f001460d44a9800a2f82248c00517c5123e0028bea891300145ef4475800a2f9a233c0051831117e0028bfe88b300145a54457800a2b0a219c00515d910660028bfc87e300145f743ed800a2fca1f0c00517110f7e0028be887b7001461643cd800a304a1e2c00517f50f0e0028c288777001460b439b800a2fc21c6c00517e90e160028c2487030014611437b800a302a1bbc005181d0d8e0028bf686bf001460f4359800a309a1a6c00518550d1e0028c2e86830014601433f800a30c219bc005169d0cce0028c1c865f00146024317800a2bba186c00515810c160028af685f7001457442f7800a2baa17ac4fb0bdd0bae2438e46856b189c6c142b3928a254c21a88de850348f4315827682f30f5c0bc41578036003c06a412996d200146068b191b8a32f46ee827d118e1604159828117720ad43b287670dca0a3c38e8e8902ae3b8c7208c9709ca331c004803f02522c843b485411e090ad600283d9181a16048bf8ddd04fa032c2d3908085670014606858122fe37748ca88c71dba032c6008cc710962a42151c41b24623b22140c88705010a561f18a628517017c9358ddd0fb608a479b4281a0ee155213dc48b097e106c79a8a8507c62a32132c265067109be2d581d684d3172c2db84f11611099e46b837922bd09960dc82490955071e2e384530492071c255424988a6187c19c42458b9615340da40d781ae036405991b28473012c0478de3070a3d0a118c4d10629086e29d85a30b05082682a8245137d05e6130817883ff131426a41d9898a3be20eac44710ad073e1348d390b3906de20d899a816302340584019a50e00620bcc53f1cbd050e29f8fa68233367419f40e7816a023c01e80e6822b205c69440e782a644dc45540e3826e2dc2070c091131224ac19b40b9827a0cda02cc149017101461e1913c804734fc5de4011a08e010c3fe826f0501002e0a78d5101cd00160088d17000a038c02c8023005e002c64e87ed0d4a1a8c70a8719039e36c47ca8ccb21663132008c1150016050c7ca805900223a5c200800501c6345c011802f00a22ca4626832b07b604dc222811900f21a9438d825d1c7203841dd41438022016400280e3004600bc68b81151d2e10045948cd106561cd435d4115802201640028ea10d79038e0028d1716de016400583bf028e4a1c08090af031e0d7c053c61b127501b67a38af080b305e468b800b000a0044011805900da379c0a0802f1f0a1c5c3568e3901ee3fdc11980a70d723abc64e40a78ee601e2036c0051a2e332c002800b02c201b487586f508160a42036c00b0022134403680051a2e0824668406d82c2113c05a919f1dc901660028d1716de001468b8cc3004601b400580051a2e01647ca8de7026e313202cc40500b236e2036c00b0202))) (q (q (ReplayFast.packedGroup 6 0x7d60f48b4482c7061405782251f3e0b22087cdcd16cd01a60468338802b12ec00a810f16d2085c5b581f508862d9c034816316dd085e1db926c83eb2dac0878b69158a2b240f482dd16890766184819706ea02ba087c015014a2b2c1284015821e00545b381d916d2191c0f48b4503ea16b42a18fb30c2a15dc12a8b5b09ca226c10b41f581962d445b7854125022dac25e844707ba196415a41d983b22d6c065800516d612e45a8844503d22d14358801516ce00dc7ec41d996a211140f48b450d6200547af8b66802b043c5a884bb011a029456581e9168a00545ad889b03b22da4222832b009612bc5b08035148a131404c8b6b0faa1ae4200869d1bda29e45b741d9897602340528acb2479043e5a884bb03d22d1403c821d113207645b4811316ce00545ad84bb011a09fc0874113806e026412686b70d5e09f43738d0d0225076625d81e9168a0434357873b202602645b0803716ce005427c8de316b610040ec41e9897607a45b68359013e022c1888b6116ce35345b4825702ba41dc5ad8493054a2d420f4cd4d16d2057483c907700862d6c03c849316a2350412a81f3056213520e2cc751bce2e720c4c23518d9023e79583f0800b1b7c0e2837b000a00441f0808f20623e542444005838a023c22e86df09ba0dec7ca8489000a062409b82611019073e09b8872838b1b7c0c486df038a073c1e69287002a023c85e871b1c2a00bc9148d250126117c119814109f2163a0e7d27f038b023c36f8f95038a04dc24441c59f2a07a42679287011e1b7c25d8489005e032c2618603039e01e40c781c483d31b7c26e41c582be2672047c08f0dbe1302047c6df011e06260ae83e0811f062413081c5011e02442668449035a1e6c3dc827904ee0c440b3888d03d21b34861833b06960d143e287a50f421ea417082a706ba1a4c1c441c5848e112419c81c50a92023c0fa81611169091e22481c5099a12ac19a90d883eb13340b3888d024e0b146e341c5811e14220ddc037005e2d9a093c44910aa049a0c4c6df011e1372093ce0d07e63d32047c4cd0dbe023c93e83cc811f441c2c0808f080e06ec09382470616062483f41bba20e01e2093c0cb04ba049c224808f067206ec17e813503ea0714366856d1321071622481c50c2a41fc1b9841e83eb1124266885503ea27ec4fc86950d1a27fc31d8a0083eb112419c856d1bad06ee36f8488811f441c26686df011e032c03c81f50912097417e8815109a0c9c42381bb0ae61852193c6950d1a2144454885883eb07d46cc907e817f346c05f430d85da0cb40ce42a38a7e466211cc08d079e164c12484b283cb37b40dfc5e5156d043e5b58b510e9201e2034c0690796150c2d6808d011603ac694810f0aed01a600a85cc80b319541514015802a12ec36f8b6a802b06fc22b830d002a023c2458059079e11042278f4308b20c9c2d685770c5201a425b8239215e100420d8465150e2a0c39f85270d1501660df8457061a0054047848b1d7e151c2a288cf00b202d421183fe837f122c00a81bf0ea207920dfc08f0b5a150c1e580eb1f4615dc0df82c8802b122c25d8015092e0c9e00a84bb03cb04c424c8b6e802b12ec245808d0c2a16b43328015159e2b3425e8326802b12ec04686150b5a2b4c03784d103ca10241e7844d08963d046f6801524de38448cd4409811a18ec24041e5811a103c20484f7074207949374497892e0f2a257c25916c1126625b80cb08cf196423343278cb21684193449793c603962d680ad01c912567e08e43015a0aae1c7815f0f160aac8df81dd01b2055c4e88d45201a426a235c2cd00ca1bf215ac41b0569119e1ee841b0a1a3b8c390871f0ed61d3424a8499078e05cc7c885868227419408943938c5e16a4301860508d50d6e13087c91ad90b7602d8e4e833f199c0cf82dc864f256c4a183e312d10ad6760849483db07b469441f385fa125a0c8c87d064e12f46634143803a28a41c982431bee0cf4787400b823e0c44005815d03e5002e3a880a52022002a08fc7510c2a13440528255202228bc0a18bbd15ae047c58b414384aa404451787510c2a13440528261252a2c8c08fc1670b5e390c7e0838f05d20aa4187863f06b5002e2688509001606447e0808d042a032c0a1811f1645050e7e081671c860e3c17484d72562281208fc5090016064430a85a102ce13440a190ad095e047c5b5414389a2064404680ad1b9e18540b3912f0782351405581450b160ce415a82e9047e449208fcdcf00d60f0403585090016064430a85a109a2032c0b3846709ae12bc120801f2051002e30a8dcf09a20f8426e82610a7e047c1bb84490016358c1bd411f8912111c26e82610b420f5c0a18629023d14262d786148a03330c3648b6683e702940f9807904ee13441f386d30c2a0954233912f1a8a02ac0a2c08d019616bc2c58339028a0f0441a85b30b7e2c5458e8b2309fa139c20d84bd1505135e0b387ad139a0772233c4d102ce1b4c30a85a108ce12bc58e8778895f14fc1eb84111f51119e591877883e70f8403c827709ba12c412a86151b9e168408f86290c7e29943e6837a823f032c0b384d1116e463452783768117487408f9027008e02741ac8311011607cc2a185ad0aee0de464941f3808e004404e811f204e034c20688cf02ba0d64188808b011207cc1de801d00ce) (ReplayFast.packedGroup 6 0x11143888321092106862b0875b0eba1c4469b832108d213141f6401980120f8400c88bd0d89006600483e102ba0fc400a84dd00120f8407d801920ea117c04d82350ca1006626284dd00120f8403c907709aa1222004c00900320dea0b5c32f08660bdc16e4019880a06846e64009801205ac26c8005069a072c00a83bf028e43a40808087215e106c0d080190406282a00cc16b03960054004801909b1072e004816b09b2068e0d181a110dd068e0028e75069905ae0b5801500120fc400288ad06ed05ae00480cb07e2051c200800506ee285439f873315e100260d090830d661a9c35b86e71e5613741bd84ff062e14fc0b584e521d200540288581001105ae29f908302d61ada03ac1a309120fc41bb8075019506de26187d48343098426e4121860a154417d40558cfa368c335868280a74374265844902410026130802f172237a4004805500a608dc7e7824f06ca0a120a8c3ed02a20eea068c0d107e2018e268800500c60b1c16681610202381c0eb82210fb606aa068c0d100c61f6c1108e0707e103860708de681a3034426080e1817204dc00284750a42147416e40d180c60b1c16182cf059a3bbc6f384eb071a0d04080887e819f04bc09d84a88147158c1bb4085810a051c1bd4085810a0b346e383bf05760e54113822b00c60b1c16781b70fb600f40d0807f019a030406883d107a6160c06780a320aa14442cd85cb0b8a2254333825b01c20fac242848d0ae60e64065890b103103861f191ee814702141df822700c600f403f80cd0456030406880cf058e0b340db87db0342371c15d83950396274405183e303d2094c106826d072203820f4c3d300c600f403f80cd1a5215dc2f3864d068a03866d083f0819f089c16382cf0f6a1ef42cd80ce8147160c93e80a30f6a266407084e70f79072e1e880cd044e072c93e84850f6a35dc06787bc83970aec1ca82c707c611e41cc8da10f3e10620dbc22700c6381a042c0631b26089c031822b007a021406081b383660fc20b1c05d0f5a430c844909d1f8e388c49e87f102c61a343408ab482c71fc454d8675153902fe02880bf021f10ec1f040bf802a0f3400283f1016300bc04bd0bd1cf23202030c261054501460288443002a3af41e6405180a20f841e6801506ee001485e871b1c2a3e641f8405180220f3403084dc802b12ec02880b102a60144565814916b6025c05f801516d62db403c853f2275037693583611a8902c602880b5021e058c8d880dd053202c20b1c09703ea0144565814916b604f410e801503d2058a058c051021e2b2c0588197032a025c0fa814916b604f405a821d011a00540f48c5300ce35141b08163809209aa058c0b5015602bc852800f00ca0a6c1ba91b1016105260b19263030a05240818e4280a300545b681b7012e02fc89381f50d620874087853f0502378c27281cb000207bc31b855f0eae1d7468686e31a6e014416b84b716ad07be04b80bf03de32d20e5c53f03ea025c358821d017e02640e586af217632d2140c1b703ea025c358853f043a2d9c0dd80990d6e19a403c863709ce157a0e5c1f5012e087435880990d6e19a405f912712ba0ac440541b7812e02fc0fa86b1021e0a9c0af8281056a0124157830701ba036400d80ab039612dc0db42b582be07d410e81e9002a09aa153c0bf16d62d6c5a881f5012e1ac45224097812e2da2140c0bf16d5025e15a853f03ea0874065809716ce06ec78e91b6812f025c0658acb054e0b245ad816d03ea087404681e90c7a063c140889b13250b260878299058a0adc084900e854f025c00a800a812f0a9c0878015012e0b245ad4097821e3bdc0fa821d11362d4404b86af1a1a02fc5b5911f00f10b26056808d09a218547e08161233601bc231864b0b6617a43fb42a7802a2db45b7853f03ea087408780bf237a2d9c5b58de30c7a13945a8888b215505360c2814c8263477c282410f821e100405f801503d22dac25d8acb168a02945b68b6f0a760f741538131061e0c2c5b384ed05922d84096813d028201245ad80b500f2061487280fd06390c2e25d80a503d22d14565830b025a04f40a08b5b016a012c03c8fd5030a4394032831d820602c2187c0bf16d60f7400a8b6d0a7607a45a286b1061702fc7c98b6a8593110c1ee853b006e394479883c90d721c3404c855707550a9e200841116ce07a41648b44821f10040fa830b021e10445ad821d054d0c2e18584ba821f07d410e8401021d0c2e05f8b6b1596029472182bd1d26430c45880ca85c3298454942a7817e0a9a164c21d1b990a9e5b586ab16d1087600a826116d9079612a8691145d064e02d82a71c99049e2da915e817f07a45a282b504c202fc5b4800516b604f405f812716ce0c7415a8015019618bc2d48603031e064c10e81e50725087602583e3087210541d9419383260faa093cdef056902fe0028b5b00ba02fc81c83370592437205fc21d0aaa1524046844909960054170806f066a12ac12d812702da02fa170c08d09960f9413f83c0843b2dbc15a91bd16ce168c29d84bb000a2d6c10e91111c62104444d84e51e3e18a40be80010ebd08765b782b5000a2d6c098813d043a032a164c4c911990ad600a8b6c854f00040f742a58b52188a123c351061d081e31782072455087631785a506b5079602583b903c9085e1b7878522e9)) (q (ReplayFast.packedGroup 6 0x385c8d4411395322612088c65908360a548f5410f80ae0492084c009029604fa07fc00900ca065405540fd89f2090207ac093016503ce1f180f320ae10944a540f3884e10ac4a340e1848e0d4a068d0c50011033e004845500d2066425982391e9640ea05fc1c518ed02ce936800881474a5458b8bbc81270024049828908aa0664034823901e204ac8e98308812f3dbc691409380120664057408fa0960022046cc7b010b09845ce4077976641445ee4075a2220022031d1170011017600588c4805300442e38244801700a4005805107464b2a028c4210011002e028800b18f1015609a800904ba044a005c009006e01546a2827d001632d41268c488017134493e800b001101560048dcf074644ba028cd4d177500a6663800518ed006600485ad000a0fac1c388c680230234004c055000a00641d1800900220f8402e91191bce09540a08029002a014474c81ed196900a6004801107c2015400c805d01c2446400280290746061c12c816a80bb00a4260405580520064004801107c2023c260402980ba00a40048d1500c60f34065850d0b4e0824535402980aa134402e90dd00320e8c1e0807510ce01dc0428029012e018c0048603012611f47d9857f10660f32049c03d21ba06a447640859076002203bc05d003201d4004801107c201dc0b6864723d227ba03bc25500aa134402e90dd00320e8c1e0807510ce12d4004801107c200dc01480990d5e01dc01480a280ef1c6402e836318663b8c2239121079a14e40494029801200441f080cf00520e6a03ac07500321004004801125760f8203ac055001211e423d841309a2006402e83a30782018c86e8fb30af615fc38480cb0a8e2ab494b8c851b660e5c468836c80ab017403190dd001249f402a80ca80c700641d1806310f20f02031c3e900bb00242d680cb00ba058c28683cc80bb00242d6805d0996032c1f186190cca1e642b283ee80bb00242d6806f00c601d4940844900ba0e5c42a80cb00ee102c14886c1034e0ce203bc00900ea112442a80631e3e06cc31d407580ee0214059887900e902ce21183f9215e34047f44075810a02cc03a8485019a120203ac0090b5a018c03b80ff13660f341e8866500e902ce00c80090b5a018c065808500220f844be84011b721c3438b87190e5a1ae4059844f01a2180c8488ed88167002400883e10dde1212042c0630012191c1cb909d0b5a368c3ef80ca80c701dc01e8009000a058408080631c5202cc323826f101e0b948f04077803200861d190d48033002400c802100de16b41bd88cf1b1638c437d84111d42005405f84ef256e0f8c440848101e630d2010c01900420dec6c58015017e0fac268863d031e03cc0428097072e20f403b4085810a1044004816d0c8e269a079c009002204841f04077812e0e5c3414021803201dc86e80090a86233c71884ef1ff2021461a833900421e4c66c84110096056c18a82311f6227a44c5816d012e04643cf4097868e146420c8749197502162088d8b00960a7c14c82c5056e4554803810880ef006403b861507da13241c24077801200642a1815b092200441f080850c8e27a41c283bb0c0604d403b815109a205844ce4085801200642a1815b092202141af80052502044426588b707760e5c38585e306310216004801107c2106c797861507d901de00481110996017445240198032021403b837a81270f5c20d87190e5a17243dd4077801200441f090a9002a150c7fc807724fa025c049825524a23ecc69481cd19b20eb416f8f411ed6127c75b40978012233c2a18ff9065613e42bb81cd0c99024e004801107c2248c22f40858032021426090a900a1021600c8381066614340288085070a180c2d388791565006600c837a810b021428b4019801216b404983bf0031024e004818f009616b41da9055001216b41e6850d1e7629b203bcd150011006602884c08013006400480771b1600540178093079a025c07984dd003201dc6c58093079a02fc00a836304361062079c01900ee13446b18441003201dc6c58093079a13747c680148127002400c80771b16005404980f309b2154407a834c81e7006403b80931b1600540d180088127006403b8d8b002a03cc1bb90b707ae1c6c04984d10a4a358a049c077003218f404980f306ee362c00a8c330a7e0752079c01901ea01da049c009003201dc6c58015005e10442a88c810d4a3854049812d025e383423a40098012043a068c3c5091e05941ed409b817a030424140778012130200cc00909820dec00c80771a9a0f84068809b07e102ce2688e2902c204040eb83711792001401e919b21ea1b343c181ab07a21f4c16880b301e611848cb8ee08137134471481610202075c1b88bc9000a35341f084dd09620ddc0a7841b0e1a1c6476c8ec9079a013c10f8e07035609bc07e8ee080ef0dec00c83f1000a13440b08077069a0cfc460826280ef05741f090c9002900660d6800906f600641f084c109ba06c4244807704c246f41e640198876002600c837b09ba068400a800907c205741f88d3f0e2a34ac0cd807920ea026c22f41a1803200241f0815d14463ba483b812d0342136427483df088a3d947b9873b0006343429541a180120f8482782551dd204b483b8a23003205740e585950341072e1f683bb03fe12420d0c4e708da0ac42b081a10eb6) (ReplayFast.packedGroup 6 0x5c27280cb01aa2ed48da40d58436331a063cf230162332a062c8c918f900c6008836a802f005c0628ce107c600c4036804d1ffa031c8748567008e356c06a411b974e48245d440d58ace3ff4089828310e2146c89540c79b0e182c06a40c5818a43a4120803100da063c2b340c582d6005a036c009232a442428b4017801203148748017104e00c41f58ad30b4200545948b0b00d9031600490e9002e209c2fd85f9059e0b2c1f58031009a032c2d786fd01a6050c0bb406d8bfe053428689d90856275200bc03100da032c00b811a80db00440048665038e067a00bc0110012031401883eb1ffa20e402690e900da035406380d3002e15cc033831f1872050a069c0d3001101b601883eb018a033441c804d21d227c4023806d065a050c7e181778ae60c7a08dc3eb018a022c01890e9003e046a0a6c5352179007e0088009019600541b38235193a02c40c480050cca212c088801e8237046c0898de282370024874824107d600c4569811b2186242208dc009048237b400786fd057618344c041138012371c7b790ae81c3004408d80e081bb002400880dc81ab00241098f0f03c21bf2069c7691bee1bf2066c46b0011031601885af07d501b6004804700621bf2023c00900ce088c6a240318022002487480cd01a6011c06a8fc1015a49f410a806d0482351c0f588271ab6090c0268ffd13a60bb40c281dd018a091c018801105da0fec13c831f061a32ea036c00901a603541f5806f24fa011c089804d00da390c0a682ad178901b60898ffd08020334874801501962c7402b806d1d91053600480110226013406a80d311763ff41f5806f24fa3f040668e4305520e3c1098f0f029a463c0f180ab1a8a091c0e189070b160d540bf81fa8227034c93e8047145e033406a80d3008e0024425927d02260024008927d1f82361c4e687ad213a076c0c2824704ee281a089c27712e903560088009008e034c06690e924fa38c46f18415031e235c0b680d524ea48ec0c340d5802200240b6927d1bc6105446b818f002a0354089823301960c7c4148c3907320b94264808d0312206c842882282270024425800901960c7c0898c3907320bb421b842d13ad05b6008800906fe0df4057411380120c7c0bb8c3920d10356004884b11ce238421588de808f002406980cd008e0fac8138e5500de057406a84771eaa20bc6dd82d10596069206ac0091caa034c6a4815d210a409c1f590c3065200ac0c340d381a605740698e55204e11ec06684d281a7033471884d30012004402583b507c603546f180d3082a38c4066815f03a23f041848215031e044c46b82791171035606a816b87c63ae206ac0d51bc504e600485490271035600480cd01aa17142a5806911aa1884117851481ab00240088113019a43a4718804b081a105426986051f8202b410a816d08b6091c19c81951bb20a7c14c829d01aa06340e9816a832b209c0d7416d801205247fd8ea88227004400480cd0796150c1fa846f1ff615dc269814903f5033600480930226378c243800521d2430c066808b0dd6011c6a48e551aae02b47b7900d0d8a0f8c206908501a605642a4816d056e090c8ab416d94561294413816c82b3004472a9079011200146a4908507524a5c4048cba819b002400881130126378c86184cb090e0014874804b081a10541da83e3015a056406680d3073a40340ca882704860adc1768dd90752066e94b80ca832b00142658093073a05c40ca829b056e0b048ab8399125906560088009000a132c049839d02e23dbc056816d18720d0c1cc820f057e032c6ec83a9145e206a0b6c00905f2265c6ec883705a50566002924302b20f8c86181f082d7403413b8355117105660048f6f015a27c44138d5b065a37640ab8069093a02aa089cde30022044c11e85f4822700240088eb9075e024c00290c3082a044c045809d1a920fac83c88d701a6421419480890649044e008800921d23ae41d78415081a430c243800502b2044c1cb82192476068446b816b02da032c0cd819521f60d9a0b6c25502d905ae0898005072e06840b580ca834334a42d68543068a15da0b5d0e9000a044c10c923b072e05640b5819ba10a0cf4411827682d700248748eb9075e044c0ac840d0802121c00a816d02d506564d089ab0d0a26a20b6c005001230e41cc82bf042228ba089c01100121054861811304aa34a446b80cb02420c7c19a85910cc60c8c057411382b243a475c83af080200140b680cb173a43a400a84c901f6430c874860313b62a5c4c383670a3e4b640c684e1022505b600a80cb02d700bc0498005004a49ec35986b50e6634dc0b58c7701f610fa0b5c011012600140b584c71ea240b43ea84410382312a0b5c1b718650566004801121d2024c75c83af082a10348618487000a0904413816b018a0e740ac88d704860adc17685ed0ba2458c0b68dbd030f0c7c065416d8242032a0b5c009000a43a40f58609104e27c41208487248617b42e89163044e0cb40ab83eb028f00246ae8d4481830024008921b0082017c7f290e9028e0b3c0408d2103f203020b1c01104d1054623981c312f9053e1f18a7282970044265844904c90506116867b148104e64f18068826b04e412f81f282570af478d4125802219b430f86128243204c34481210d1a1a1452941218d1229543498ab68233)))) (q (q (q (ReplayFast.packedGroup 6 0x21147998f1f0839052622483f88137104400b81951e3e06da008c0110135014e00880528013052400441e980220dfa0f2c4670011078e1de800883b7004412341d983b200220a2c1450011067e0cf800883af1bf400441d3855600220e8c4950011047e08f8008839b004420341cb881200220e3c0090022092a0e2c011038d07060088248837f004413341bd80220bd20dbc84b001106d6145800881d700440754089802202220d9c0110a0d06c60088368835f004431541ab80221f5a0d4c0110cc9069e0088460834b0ca400441a3904a00220d0ce43001106663f48008832f194c0044195802211fa0c7c01114f10636008841e831330e40044187802206d20c2c01107a9060e7ea800882ff0f2c0044179802218ea0bbc225001105d6959800882b349d4004414fa4d600220a6cf6f0011040e0818008828746740044135906a002208dc2870011043674a800881fb0e9400440f9a24a0022078d12f0011039600883a081c31d4400440d580220e7a067cff3001103266ee80088183043400440bda07a0022057c01106f102b60088360815702b40044097973e0022042c8c7001101de0cb800880cf019c004407180220ce2034c0110179017e008820080b3017c004402d802200b2025c0af001100c605580088057351400440298332002200fc02902ba00240088029000a007c0b6804b002e02b44258fc10056340c6e78041002a0164034803106ce032c27d88d70f3101a60048011048208147098d5b048613ec0c182ed11ae028c07081e5237e02bc1a88d82806327144e489bd084e26ec01889c70cde032a025c02b003e3b52015c0090052001400f816d002e0fa46818041002a01642a784f901fa34542b7804b109600544e289c9138e26f4337842f00ed007e01480050082005402c801700562ef400f84ef001203941e5404b86ce13e45de402b8022005c020801500b200ac1b384fb0a9e00a40028d0302da032c2d4804b09a20f8c46b868e8097002401480171a06001442583ad01aa0faa015c009005200144258017075a010400a805900e2011c1508d5b1fea0aca014c041002a01645ce8009010a0fac00b806909f6012c1d68d491caa00a4425802b012e25f430382bb057241dc0ba40978012010496c88ef243a05d2015c009065222ec8428d4d0056064406540298022005c6a4806920ea395404283eb00de168427c84f309f6071c0688c33012e1144014833500a622ec4319085063e32440608c8e812f2c0c2e840858022002402583e3002e01a427c84fb075a0ec4020808509963dbc46b88bb012e17fc078849f0942348c94d80af005200247b78287055a036c91d819a818304d465d40978082005402c8b9d002200240258017012e01a40428093090e22ec27d84f90996235c1f183ad1a923954105908502b20f3c75b80c1252e03246f840c180122c1c58282ea812f00440258069010a22ec00b84fb09f2132c46b83e309e6010400a805920aa033c08d8d491caa082c84281590a9a187c0cd40858082005402c838b173901a60a680c080cb002404b884a8097012c00483e900de0f9c020801500b2005c1d985eb01f2019c0328d431b8e01a441380fd0482080c6ad82a1028635245d2814f062602145d0414f91962e9a042c085037a246a034cb0300220fa400b83b30bd601bc0a78339258e0fa400b806909f216ba0a7c3e900d20f9c1d980c1095a01bc1fa892508a6134a034c00901f2005c0338d43076617ac1f383e90082005402c818916ca01a4237814d174227042868ba70b5a050c5d28ba90c5e271a0a6c08b0d8903e60048017076617ac1f383e9015605cc07c8b6500d2110424e846f029a022c72a8e65023a278a0a6c041002a0f9c25a8059208a2e8a07cc3b3002e03e40604143802211e446b40f98022352472a81fd11050306020801500b22e72020c00900be0efc02080c1010503ce0a08a7481ab03cc4a689450862254a053c0a711b901c648289030852109c46c89cd1219016603880590022002400b80ad1a860014425816d1a0603ac06580d5005e139413085a90a7e342a06ac0090be600140528ccf16462c7c25e90b708360f5c02b8e430c061c7c54a8a89087a0b5454787370cb6195c26880f90a16143c578869b0806332202cc07100ae035463d927d0b5a12d402c40d581aa01c400b84e5029a032c0a7814318f1053e0048603002e340c243816b18ee130c0a7416b802209fa0a7cc771b6a18bc116414d8a9e035400b84e5028631e486e8d03019631dc30183930c5e06fa0a1c091216e1c6c17f8179078e02142ad40d580e2015c2d083eb096a016463d85a90195016600480111606029400b83cb0a8629e42208cd900b231e2038c02f00d6005c27280d518fa01b42868057217a1c84391869f0d5a050c29980710a6210d42d085a307d231ec1d680fd139d050e85e871b05fe0244272818909f231ec04290aa8247180c29740d58122035400fc00500da048c03580171a06032c0a18ccf0c06169c90484f9003e05320a1c00502da032c32c84bd0c063c640a788ae82470024002806b002e335466884f901fa32744258d030246032a06ac009000a0354668854f002e212c20d8d03019616bc15240d5805e005c272853b01aa373c2688615075a1684130855b0ec21ae404c812d090611047c640d5800a) (ReplayFast.packedGroup 6 0x1ab46e4401b9606003400080a51866009463e801b018a058c017c05500f1006e63d853b00350096035801918f614fc00dc45d000230cc0ea805d18f1006600083a31345003600c8c77000200cc0068c81004a48e200ccf230122000400d8018804b04b404b8024803700041d18c77017e04b404b80b880333a6463c400d800200cc7958e61198d001e003800500ea30ca003cc7901c23122001c001177e3a2c5de4001802e032c00d8c750c06000400a80fb000d00060068bb7000632f400080cb0c06006c63a84c900324ab404280c900a23cd465f87dd08363cbc622815b0b162a4c508887704ed001e00d8c75000632f406584c900d6043c9658cbe8003000c65e8007003631d4661800101620052000c019198214ec00d8c75000632f4064827d254e2be42d1850d0eca32fc3b68e1500ea35340008c45176e04bc029401b800632f400d80cb000a32fc2688dcf00322c540db83c1083612f470f8135163609dc507401b800632f430a85af003300bc65f8003197a06dc065816d003231d4268927d003500660178cbf000632f400c8006805f000c65e8b150996112486f90dd029a072c6e3814a8037106c5458cc28033000c65e841b097e032c0f28f2f1986065c622400d8006353465e40079a9a2eda001c00d005e00d40148c450006330c686800518ea05cc82180072281000e0068d0d005e001463a8173005231148218003088a04cc08b80cb00362edc7918015003233049568060803741e400d40358062003c0428015005e001463a800d1e462edc0688d4120f2311412a80c100f100be006872d0e3232fc25b90b7124200540b9808480370bf403c400d8e761abc58a80a5009e2edc0068cbf096e00d463a8009019631142fb81371be601e4200805f002a00bc04c801b0092096464a401b814a2c5439d804f176e003465f803518ea032c2fb8079096e00246228df30802017c0af844300e6006c8d881a10a0101ce0528b150e76013c5db800d197e00d463a80cb0bee01e425b8009188a37cc200805f002a00c40b9922080bf057c02c80f9020200f40a7804701ad00d639d804f176e003465f844300be1abc7cc813d002a433c042862902e6291490a8c45198600d487e400d80be013c5db87530e761abc22e800518ea3e64262801501920064067827d1986311406583d90b4e1434091844522520cc472284e50c5201e429c800d0af9017e0278bb70e761abc660805f197e001463a8f99002a033c622922b0195017e660804f176e1cec357805f18ea3e6409e8015219e02140b9829308360f5c0008f7b0aa6026202fccc1162a00246228eb50195013e39d805f1982013c83c8078809f01cc65f9041009d01ce00280d118ea41e462284c50b3a01e202fc6ff06b2027c64a825700be32fc00280d118ea032c62283830c6635f202fc3590f0e12dc02f85a10b5a032c6618633111d017e1f5848b08ba4b02029c7dd0131013e0ae8c74806b024400b8b15014a016405a8143036a01f402f80e704e5003600b831106b22edc00b8cbd0196131c09e825500a609b464a803501321ad469b8c451df210048948629088a1adc37386af03be02f4039801b001e013c1a480f7001a079a039c017192a00c4015827d1cd63c5c29c8cc300e249f4171849d0a05014e0658255002e2c540528cc100a600d40dd8c9500b2021406481a3029e21fc17992ad036a081c6224053827a026435a8d372456366c622808f197d01360bf81d68083136c697401f928628fc0a04017809a022c362804d011641d402081b3002e007a020cd4d0099007e00f81ad00a604fa00bc04d003e06b400b805321c6352472a83e3034a037c06590850321005e02981b7012a010400a8057009a352412a808b00a6005c272809b00e6333a04dc01f0082005407d801720aa013472a812d1a92384c25f810f0836222452286010802313431c91010a1a483204ad21d009901ce0be8cd0809b014c04a801f0082005400b8bbb01f612fc444840100e641545df850d20a22eac02684f907662ef429d85a31c7a09ec13e804a80e702540298bbb003e010400a80571d921c7c3a68165171a1c8c35684bf01f62224200810f15ae029400b8ef500e62eac2968f130fea03b40de40538082005404a809b00a62efc85e87210d3e005c27281230195026e00f808b1a9239540b4907904ea06cc04581ad01be032c842855d018d014e04d808b1caa03940b7805281cb026c06580df003e06b46a48e55210a022c83c86c50aba06cc063c6310d0d026e00b80a5012a2b5c0c7816b002e025400f8041002a03ec5de8057019614dc5d584fb0992180c6818bb90726278421c4095812a007c0208015005e005c04d80c709f23c2c07240c7802a3c8c595409b814a025400f8041002a00bc0d7809b018e41343ce41af803e010400a8551027717042fd825b1639031e00b84f900820054052801f005e02440d780790276028c91b4095803e010400a802f0fe6010400b81eb012a007c00a8b19014a031c2a8818f198d07ae04a801f0082005483380e5802a00bc7388e251991025600f8041002a005c6f486a51c2a025427c80e4812b010400b82411a06025406540e5882202940d6801501ca06bc472909881cb01e494a903e8137005c27c809b082213bc27a8c351d6e039204dc017029201c426d809b0822)) (q (ReplayFast.packedGroup 6 0x6c003c0070006001402c818302da002c01780458252332a017c005000e000c02c8183006205b4005803b0196130c00b803d00f200a4023804d088200bc01b8fd9025a21ec3d785bd0b6a05d4674402f8196101402c803102e600145dd87c306062bc2003c009000e0014052804517a2000c56d8bd715b22b7402c814f007a01e40148047021a016c0178e89175d011600c8007008a00dc02b80050ff233d202bcb37014a005c02c80870252053c0c1827d19f2318405581a1049a01da022c045000601640c18019039e015c017803f01290116202801902f500ee02c8031029e021c01d807f0139002e2a185ad02721c92003c003000e0114002815d1775001e003800300b2060c0058405000a020462480e3193102060018044800f153c00480070102000c01f802f012a002a040c003005e153c00480a515ae06840404095806e01640c1814f080a001405280790052011c1d3880d021a04dc2f88afd157a016a022c00b00b200c40b983210e1a1cb43e1400b800601640c18c470a9e01640c18129010e09f46658019035a002c2238044812700f403c802901b2011c173823e80ef01dc65b409189862c3a047c48b0126002a046c11502fd0036047800c810715b4038408180060164043803f029e352c02f4069807e017e03c802880a3001430a8dcf09a243340788087028a00c2017c03f005d01161eb853f1cc6395c38d914680671644092402f810600ca00fcd4b005d00266a686c502ba005c022906d20ea014402f90cd07d20f9c0d284b50012193c1cb8017219a007c065405f80a2005c8668ed480a341b40228059010e053c034815d0156356402280590062022c043801700a241d483683970c9e017c0cc806b023618342fd8081093a00440cd40818bf6005c18f8b07166a2bfc04c8b3c80bf0164018808700be0474008407f9a96070c014406983ae352c1148069005101ae040803380fe00a200cc25520a6001e0198261000e028c51782550006016404381d70446322a003c033014628bc12a806b000e333c0018b2300b2025c0468fdb0032312a035c0170fba00cc664806b199e0014795808c80d700cc00b87dd088601ac7f1808c80d7005c3ee803300d602940e880a280d717c455f82dc8067005c3ee80a300d602540528add17a200cc046800503a22f5c56d8ad917b615040c94033802e1f7404a806b17a22b6c56c80a3013200cc5ca8bdb011e15040c98bd6806701ac04a8bd1098a06b456e80170fba028c517825501322e540498bd701fe110c02482af226e054c05a809b0066024444f8b0e8137016404080dc813311147ae813302e63dd402c8030812b01ac00b87dd01320234002853f17722b4456a8094813301ac00b87dd0a7e2ee45688ad50006016401881731eba2e34031809583262eea035c06b0129025e30a806f02ce03842688059029e16bc0ed82e90341025608f808c80d728bc12a806b1776001e001800680d72ef45178255097e032c24587750b5206dc7fa860305c1001e0d8801700b2021c01f814f21ba162c093800700d5022e15e80ef01d2061401481f703550046038804d0b1616ba006c0f50116004400690388023112402c8087099605340a78855007a02540408011004e02b204ad0dd010e06c42c58059029e00f46a5802881230bbc3a2408b800a2e2c0b88005173a032c2ae83971182180c4ca408985760ae4146408780b200aa035cd4b01a500d60358242802b00d400a402f805e0052014c0290029021604380148107041c00a4081820a005203fc23b002901f603e801480f701ec00a40798202005201dc03b002900f601e8014807f00fc00a405980b2005203bc2bf03a501d60e3927c80e715d40c5406188ee054202fc0d10211015e27388928047008c0d4405383b20222028c0fd09bd01062b48040809f00141c3403580b20202017c059010500a602c807e804b00140148c328033012442f400789b613f2001c06b00020e8c00380190782000c04f8ed4800701ac120801900da001c83c807920ee000c044802522fe2cac05489b6804b015c00c80070086350412a907900f241dc000802503023272012c0011d0a0c0461d40238382067a010c49b094603540254019800e010c6aa907902ba000c03580010746006436283c107d20f9c06586310c9e0e5c0d284b501e600266c390c3139a340c6a380c301b5001e001800700022ee40048e99177500260038005173a000c5dc80010042024c0044021800e00145ce80031772000405980098cbe45ac5c640038002001c6a6806b00060064011870d0e320e8c96590b71775000e00083a300d647242d080071a9a2b5c0528bbf000601b4286922f04a22eac5c6816300f2022417e83c11475001e0038005004a00846638b1d0012312409b8005163a00246248445000200cc62780ca8043009401a8007163200246238447019601ac00080a5004212d43649045199605cc0d0810302be00ba01ace99000100860108000804b001c00dcdcf001b000403592cc800f00340008057000e006c4aa80010066398464085c31891006e003800d014a01d4468844f036e01dc00d825102fe032c0b682bf0bf204ec5948111073214a200dc075000200cc7308c810232333a003c057000200340528b030036042c0aa80b504a2001c63d90b71c4e1c6c3918c6d051e) (ReplayFast.packedGroup 5 0x21c0188f350036007401480470016077403080108017002c00b801500a2007603c8014803727346a38028802b0164043801d02b2009c00a83e700be01ec00d81d70076078a013c01d02b201640a78031010e005c00583e921ba01ec03e91ff139a056c01d81d70a921e9c01381310136357c4cb403b84521e9a00ec01d002a132c0db80590062005c005800900a609dc01d803f01160662029c00b0032245c46d8913255a01a42ac403b8016002413c913704ed00562658059029e00c4043800b07c600542d7858b02b500760438059029e00c4005800907d60f9c00d81b7003a09dc01f808b0052017c6a5401d8032245446d842d1225006e1f5800b0362162c462400b8076005c00590cd003616b40379039036e033400e8053057e094409540538c1a1d14053401d802e002c01d90cd0b5a008c4a1806d02ee012c018828d22ea022400e82cb125e183402d82970195006e00d803b80a601640a78087001616b46a5803a80a7016400585ad00de015432381d700a60b3c4d6815a80ab141402c8053801616b401881e300a6052a00ad1ff02560054042803f22f1014e00585ff0942052403283f30395002e00580ca809b0174043400b800618540058647010e43740318075042d002e02980a500aa0134005855d035a0e5c00b860d07d203c4015814f00ea465403f8d4b120101fe1e18932809b002c0d682bd05760fa400b80f10332113c0264055899606c42248f1f10aa1b02005c0550c2a437400b800b190d01de07881e280ab015430a83970916014c031c01707d205b40789297005627a402ec0890c19015630a80a5002e32ec6448b071a9a2ea412880551865014e1f584cb08e201c40ca856d00a500d603380591f8637dc173803480a718541f58d290af2190423e801707d2014c06680f10332075c16780ba8017117403b800b03621124001885500b24374031808f00ba07140e581130371002e0058c7880ef002c2658c7880d3006400481e91b0e181430682f12186177c84e82b90256439c13c8309033a32dc65d84e71432280c33a8a1680bf005c86680f1010e162c0d8815b0331015e0c4839880670624834400b802e001c268800b006601e401e816103ba0146014804700a23b82019c00b00b2001c0a7808709a249f46a58032807700f402f4033801601a40038615001601640a384d124fa075c16780870452016c044860d029e03840ed8005006600ec02b831f06ae32ec0ce8ed102c2024a01dc0070c2a002c02c814709a249f40eb82cf010e08a401d80a50ae209cc9378167034e497a02dc0a50c8215942b784e302f1015e02c8031039200be01e80288017))) (q (q (ReplayFast.packedGroup 4 0x14a200dc01d0022008c021800300b2021c00d8031252e00cc00f40238012008a00ec00500120072011c0270045004e0028021001600b4009801d89a6009c001800509a6007400d831e804f00146cb83ea8027000c02c8087007a00c401380b7005e01640a78087014a09e4139828d1a960734167802905b6004a013c0590062009c017c04b04f100b6010800b005a000c008801b00b200c4043814d014a00bc019803b0097013c93e403b807a00ec13b806b023500ce18f9297093a162c038402f803600f4017831f003e4a5a00dc03d0035007e02c814f010e0f8c00f402f80b200c401e8017069e0d2c0178033093a020c00281bf00e100ee00285b30b7a1922019c8070ae616ba017c0050bba2174674402d82da001426980170fbe008c2ee885d1b0e36dc1a7833b057a03640ab819907ee105a013c059007a00b411481d6803b0164043814f0039008e0118939126e19cc4984023804625bc346895a804719d43408958801309c400440218066015c1778003005d007600284d3035238cc16c85910b6a1814090400b802a002c48e401582da004601180210cc60fac0c68591094e012a005c6550022002c48b83e31221002e33886770cfe002a008c915123a19e4340867300172464487909f12350016001803d002a001402c861509a2) (ReplayFast.packedGroup 3 0x340078db507d2005c0208007014a0b6c039800b030e01da007cd29006a075a005c005014a49f404684d28003000c0008005001a002412a80a5001e002c58c80191a520234075400f806e016401880070c52003c20284c3113a1d040128c78801f18a4009400d800a001c004800f002227ac000862900262eac01c84eb000a131c23680910cbe110c0068bba8027131c01b813d080a3f847264011973a0964636400f800a002400c80af000e09546a080a106b2003c3ac8755062200ac752831a801700140224007800a001a004c0050012001e00380008013001400580210026002400e80110036365c057864d0bba)) (q (ReplayFast.packedGroup 2 0x1340038003010e00040048255003243f400a808900ae2042000c00904aa003400c800100ce0b3c05580470016078400280d280170034001803e800b02bc052804905b60ff40ca4001800a002400c80af000209540068d59002e003c6da804109e2002c7fc85130bf24824571400b800a002400c80af04aa) (ReplayFast.packedGroup 0 0x65800904aa000400c90fd0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26610 : (runProg 6 (evenMask 217) (s26610,get4 s26610 0) p26610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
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
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h35 h36 h38 h44 h52 h72 h74 h85 h88 h99 h102 h103 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s26610 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4272,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,Z5452,Z921,Z921⟩,⟨Z2117,Z7085,Z2117,Z2117⟩,Z3052⟩,⟨⟨(R Z189 u72 72),(R Z4572 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1162 21),Z5800,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2376 u102 102),Z7438,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3274⟩,⟨⟨(R u74 Z602 74),(R (R Z4788 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1470,(R (R Z6302 u24 24) u88 88),Z1470,Z1470⟩,(R Z2590 u116 116),Z3603⟩,⟨⟨Z750,Z5029,Z750,Z750⟩,⟨Z1606,Z6876,Z1606,Z1606⟩,Z2806,Z3880⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4342,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z964 91),(R Z5545 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z2220 u99 99) u108 108),Z7134,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4656,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1307,Z5848,Z1307,Z1307⟩,⟨Z2415,Z7512,Z2415,Z2415⟩,Z3341⟩,⟨⟨Z660,(R (R Z4823 u8 8) u72 72),Z660,Z660⟩,⟨Z1509,(R (R Z6482 u24 24) u88 88),Z1509,Z1509⟩,(R u52 Z2652 52),Z3649⟩,⟨⟨Z771,Z5320,Z771,Z771⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6940,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2859,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4460,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z5715 u36 36),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z2276,Z7317,Z2276,Z2276⟩,Z3201⟩,⟨⟨(R u74 Z489 74),Z4708,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1383 91),Z5958,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2445,(R (R Z7649 u24 24) u88 88),Z2445,Z2445⟩,Z3386⟩,⟨⟨Z691,(R (R (R Z4866 u8 8) u36 36) u72 72),Z691,Z691⟩,⟨Z1539,Z6684,Z1539,Z1539⟩,(R u37 (R u21 Z2716 21) 37),Z3746⟩,⟨⟨(R Z803 u8 8),(R Z5377 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z6981 u24 24) u88 88) u128 128),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,(R u121 Z2937 121),(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4524,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1105 21),(R Z5765 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2345,Z7385,Z2345,Z2345⟩,Z3251⟩,⟨⟨(R u27 Z518 27),(R (R Z4744 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1401 27),Z6095,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2529 121),(R Z7696 u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3496⟩,⟨⟨(R u74 Z710 74),(R (R Z4891 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1559 27),(R (R Z6794 u24 24) u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2779 u38 38),Z3817⟩,⟨⟨(R u65 Z859 65),Z5403,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1974 37),Z7057,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2975 121),Z4158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4300,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z926,Z5463,Z926,Z926⟩,⟨Z2148,(R (R Z7107 u24 24) u88 88),Z2148,Z2148⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R Z193 u72 72),(R Z4584 u36 36),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1194,Z5820,Z1194,Z1194⟩,⟨(R Z2381 u102 102),(R Z7452 u128 128),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3278⟩,⟨⟨(R Z616 u108 108),(R (R Z4794 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1495 u85 85),(R (R Z6354 u24 24) u88 88),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2594,Z3616⟩,⟨⟨Z754,Z5048,Z754,Z754⟩,⟨Z1629,(R (R Z6889 u24 24) u88 88),Z1629,Z1629⟩,Z2834,Z3888⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4358,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z973 91),Z5574,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 Z2227 44),Z7161,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3158⟩,⟨⟨(R Z326 u5 5),Z4666,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1344,Z5852,Z1344,Z1344⟩,⟨Z2427,Z7528,Z2427,Z2427⟩,Z3355⟩,⟨⟨Z669,(R (R Z4836 u8 8) u72 72),Z669,Z669⟩,⟨Z1515,(R (R Z6488 u24 24) u88 88),Z1515,Z1515⟩,(R u52 Z2660 52),Z3665⟩,⟨⟨Z775,Z5324,Z775,Z775⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6945 u128 128),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u52 Z2870 52),(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4472,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1046 21),Z5734,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z2304 101),(R (R Z7338 u24 24) u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u74 Z496 74),Z4716,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1388 91),(R (R Z5983 u24 24) u88 88),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2454 44),(R (R Z7675 u24 24) u88 88),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3446⟩,⟨⟨(R u74 Z698 74),(R (R Z4872 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1543,(R (R Z6736 u24 24) u88 88),Z1543,Z1543⟩,(R u101 Z2738 101),Z3752⟩,⟨⟨Z809,(R Z5381 u36 36),Z809,Z809⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6995,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u121 Z2941 121),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4536,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1115,(R Z5776 u36 36),Z1115,Z1115⟩,⟨(R Z2353 u38 38),Z7395,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u91 Z544 91),(R (R Z4753 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1423 91),Z6112,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u52 Z2554 52),Z7756,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3525⟩,⟨⟨(R u74 Z714 74),(R (R Z4900 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1566 27),(R (R Z6823 u24 24) u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2784,Z3823⟩,⟨⟨Z883,Z5409,Z883,Z883⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z7065,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z2979 121),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4312,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,Z5484,Z932,Z932⟩,⟨(R u74 Z2161 74),(R (R Z7115 u24 24) u88 88),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u57 Z3106 57)⟩,⟨⟨Z247,Z4610,Z247,Z247⟩,⟨(R (R Z1198 u85 85) u88 88),Z5831,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2392,(R Z7487 u128 128),Z2392,Z2392⟩,Z3282⟩,⟨⟨Z630,(R (R (R Z4803 u8 8) u36 36) u72 72),Z630,Z630⟩,⟨Z1500,(R (R Z6452 u24 24) u88 88),Z1500,Z1500⟩,(R (R Z2641 u99 99) u116 116),Z3635⟩,⟨⟨Z759,Z5090,Z759,Z759⟩,⟨(R Z1653 u88 88),Z6926,(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2841,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4368,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z982 91),Z5601,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u44 Z2235 44),(R Z7171 u128 128),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3173⟩,⟨⟨(R Z352 u103 103),Z4676,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u74 Z1352 74),Z5858,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2433 u103 103),(R (R Z7633 u24 24) u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3373⟩,⟨⟨Z674,(R (R Z4852 u8 8) u72 72),Z674,Z674⟩,⟨Z1524,(R (R (R Z6492 u24 24) u88 88) u128 128),Z1524,Z1524⟩,(R u52 (R Z2670 u36 36) 52),Z3697⟩,⟨⟨Z780,(R Z5342 u36 36),Z780,Z780⟩,⟨Z1754,Z6957,Z1754,Z1754⟩,(R u57 Z2929 57),(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4498,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5744,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z2313 101),Z7343,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3209⟩,⟨⟨(R u74 Z501 74),Z4726,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1392 91),(R (R Z6053 u24 24) u88 88),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u104 Z2476 104),(R (R Z7680 u24 24) u88 88),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3465⟩,⟨⟨(R u74 Z702 74),(R (R Z4879 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1547,(R (R Z6767 u24 24) u88 88),Z1547,Z1547⟩,Z2760,Z3763⟩,⟨⟨Z819,Z5387,Z819,Z819⟩,⟨(R u101 Z1902 101),Z7024,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2945 121),Z4050⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4544,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1141,(R Z5786 u36 36),Z1141,Z1141⟩,⟨Z2358,Z7409,Z2358,Z2358⟩,Z3266⟩,⟨⟨(R u91 Z554 91),(R (R Z4762 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),(R (R Z6122 u24 24) u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2574,(R Z7762 u128 128),Z2574,Z2574⟩,Z3572⟩,⟨⟨Z721,(R Z4956 u36 36),Z721,Z721⟩,⟨(R u91 Z1585 91),(R (R (R Z6828 u24 24) u88 88) u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2792,Z3840⟩,⟨⟨Z901,(R Z5421 u36 36),Z901,Z901⟩,⟨(R Z2086 u33 33),Z7071,(R Z2086 u33 33),(R Z2086 u33 33)⟩,Z2999,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4326,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z5498,Z936,Z936⟩,⟨Z2170,Z7122,Z2170,Z2170⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4636,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5844,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2407,(R (R Z7507 u24 24) u88 88),Z2407,Z2407⟩,Z3290⟩,⟨⟨(R Z643 u5 5),(R (R Z4810 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1504,(R (R Z6472 u24 24) u88 88),Z1504,Z1504⟩,(R Z2646 u99 99),Z3642⟩,⟨⟨Z765,(R Z5154 u36 36),Z765,Z765⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6931 u128 128),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,(R Z2855 u103 103),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4416,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1018,Z5661,Z1018,Z1018⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7304,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3180⟩,⟨⟨(R u65 Z443 65),Z4692,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),Z5870,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2438,(R (R Z7641 u24 24) u88 88),Z2438,Z2438⟩,Z3380⟩,⟨⟨Z681,(R (R Z4858 u8 8) u72 72),Z681,Z681⟩,⟨Z1533,Z6666,Z1533,Z1533⟩,Z2700,Z3729⟩,⟨⟨Z789,Z5366,Z789,Z789⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R Z6976 u24 24) u88 88),(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,(R u121 Z2933 121),(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4506,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u21 Z1101 21),Z5750,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2322 101),Z7357,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3219⟩,⟨⟨(R u74 Z508 74),(R (R Z4735 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1397 27),Z6089,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2516 121),(R (R (R Z7687 u24 24) u88 88) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3488⟩,⟨⟨Z706,(R (R Z4887 u8 8) u72 72),Z706,Z706⟩,⟨Z1551,Z6777,Z1551,Z1551⟩,(R Z2774 u38 38),Z3811⟩,⟨⟨(R Z827 u72 72),Z5398,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z7029,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,(R u57 Z2953 57),Z4108⟩⟩,⟨⟨⟨Z177,Z4552,Z177,Z177⟩,⟨(R (R Z1145 u85 85) u88 88),Z5792,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2367,(R (R Z7429 u24 24) u88 88),Z2367,Z2367⟩,Z3270⟩,⟨⟨(R u44 Z574 44),(R (R Z4780 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1446,(R (R Z6246 u24 24) u88 88),Z1446,Z1446⟩,⟨Z2586,Z7840,Z2586,Z2586⟩,Z3579⟩,⟨⟨Z733,(R Z5018 u36 36),Z733,Z733⟩,⟨(R u91 Z1592 91),Z6871,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2802 u102 102),Z3866⟩,⟨⟨Z913,Z5443,Z913,Z913⟩,⟨(R u121 Z2102 121),Z7079,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3029 91) 121),Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4276 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z5458,Z922,Z922⟩,⟨(R u44 Z2118 44),Z7089,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u52 (R u44 Z3069 44) 52)⟩,⟨⟨(R Z190 u72 72),(R Z4576 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1164 21),Z5817,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2377 u102 102),Z7442,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3275⟩,⟨⟨(R u74 Z603 74),(R (R Z4790 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1476,(R (R Z6304 u24 24) u88 88),Z1476,Z1476⟩,(R Z2591 u116 116),Z3613⟩,⟨⟨Z751,Z5033,Z751,Z751⟩,⟨Z1622,Z6881,Z1622,Z1622⟩,Z2827,Z3881⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4344,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z967 91),(R Z5546 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z2221 u99 99) u108 108),Z7135,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z300,Z4660,Z300,Z300⟩,⟨Z1329,Z5849,Z1329,Z1329⟩,⟨Z2418,Z7520,Z2418,Z2418⟩,Z3351⟩,⟨⟨Z665,(R (R Z4825 u8 8) u72 72),Z665,Z665⟩,⟨Z1510,(R (R Z6484 u24 24) u88 88),Z1510,Z1510⟩,(R u52 Z2654 52),Z3651⟩,⟨⟨Z772,Z5321,Z772,Z772⟩,⟨Z1712,Z6941,Z1712,Z1712⟩,(R u52 Z2860 52),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4464,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1040 u88 88) u116 116),Z5720,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u37 Z2278 37),(R (R Z7332 u24 24) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3202⟩,⟨⟨(R u74 Z491 74),Z4710,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1384 91),Z5960,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2447 44),(R (R Z7650 u24 24) u88 88),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3390⟩,⟨⟨(R Z692 u10 10),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1540,(R Z6712 u128 128),Z1540,Z1540⟩,(R u101 Z2729 101),Z3747⟩,⟨⟨Z804,(R Z5378 u36 36),Z804,Z804⟩,⟨(R u37 Z1879 37),Z6982,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2938 121),(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4526,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1112,(R Z5767 u36 36),Z1112,Z1112⟩,⟨Z2348,Z7386,Z2348,Z2348⟩,Z3257⟩,⟨⟨(R u27 Z522 27),(R (R Z4746 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1404 27),Z6096,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2537,Z7720,Z2537,Z2537⟩,Z3517⟩,⟨⟨Z711,(R (R Z4895 u8 8) u72 72),Z711,Z711⟩,⟨(R u27 Z1560 27),Z6804,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2780,Z3818⟩,⟨⟨(R u65 Z866 65),Z5404,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u104 Z2054 104),Z7058,(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u121 Z2976 121),Z4162⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4302,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z927,(R Z5465 u36 36),Z927,Z927⟩,⟨(R u74 Z2150 74),(R (R Z7108 u24 24) u88 88),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4588 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5822,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2382,Z7476,Z2382,Z2382⟩,Z3279⟩,⟨⟨Z618,(R (R Z4795 u8 8) u72 72),Z618,Z618⟩,⟨Z1496,(R (R Z6356 u24 24) u88 88),Z1496,Z1496⟩,(R u52 (R u35 Z2597 35) 52),Z3620⟩,⟨⟨Z755,Z5055,Z755,Z755⟩,⟨(R Z1631 u24 24),Z6917,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2836,Z3891⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4360,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z977 91),Z5587,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2229 44),Z7164,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3160⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4668,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u74 Z1345 74),Z5853,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2429 u103 103),Z7529,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3357⟩,⟨⟨Z670,(R (R Z4838 u8 8) u72 72),Z670,Z670⟩,⟨Z1516,(R (R (R Z6489 u24 24) u88 88) u128 128),Z1516,Z1516⟩,(R u52 Z2662 52),Z3666⟩,⟨⟨Z776,Z5325,Z776,Z776⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z6947 u24 24) u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R (R Z2883 u24 24) u40 40),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4476 u36 36),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1051 21),Z5735,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z2307 101),(R (R Z7340 u24 24) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u74 Z497 74),Z4720,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1389 91),(R (R Z5984 u24 24) u88 88),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u104 Z2463 104),(R (R Z7676 u24 24) u88 88),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3449⟩,⟨⟨Z699,(R (R Z4873 u8 8) u72 72),Z699,Z699⟩,⟨Z1544,Z6742,Z1544,Z1544⟩,(R u101 Z2740 101),Z3753⟩,⟨⟨Z810,Z5382,Z810,Z810⟩,⟨(R u101 Z1898 101),Z6998,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2942 121),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4538,Z141,Z141⟩,⟨Z1138,(R Z5779 u36 36),Z1138,Z1138⟩,⟨(R Z2354 u38 38),(R Z7397 u128 128),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u91 Z546 91),(R (R Z4757 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1424 91),Z6113,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2557 52),Z7757,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3539⟩,⟨⟨(R u74 Z715 74),(R (R Z4901 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1572 27),(R (R Z6824 u24 24) u88 88),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2786,Z3824⟩,⟨⟨Z894,Z5412,Z894,Z894⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z7066,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z2980 121),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z5491,Z933,Z933⟩,⟨(R u74 Z2162 74),(R (R Z7116 u24 24) u88 88),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4612,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1199 u88 88),Z5832,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2401,(R (R Z7501 u24 24) u88 88),Z2401,Z2401⟩,Z3283⟩,⟨⟨(R Z639 u5 5),(R (R Z4805 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1501,(R (R Z6454 u24 24) u88 88),Z1501,Z1501⟩,(R Z2642 u116 116),Z3637⟩,⟨⟨Z760,Z5099,Z760,Z760⟩,⟨(R (R Z1654 u88 88) u128 128),Z6927,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,Z2847,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4380,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,Z5606,Z989,Z989⟩,⟨(R u44 Z2236 44),(R (R Z7295 u24 24) u88 88),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3174⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4680,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1355,Z5863,Z1355,Z1355⟩,⟨(R Z2434 u103 103),(R (R Z7637 u24 24) u88 88),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3375⟩,⟨⟨Z675,(R (R Z4855 u8 8) u72 72),Z675,Z675⟩,⟨Z1527,Z6564,Z1527,Z1527⟩,(R u52 (R Z2671 u36 36) 52),Z3699⟩,⟨⟨Z781,(R Z5353 u36 36),Z781,Z781⟩,⟨(R Z1760 u102 102),(R Z6958 u128 128),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2930 121),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4500,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5747,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z2316 101),Z7347,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u74 Z504 74),Z4728,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1393 91),(R (R Z6054 u24 24) u88 88),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R (R Z7681 u24 24) u88 88) u128 128),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3469⟩,⟨⟨(R u74 Z703 74),(R (R Z4880 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1548,Z6768,Z1548,Z1548⟩,Z2762,Z3793⟩,⟨⟨Z822,Z5390,Z822,Z822⟩,⟨(R u101 Z1903 101),Z7025,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2947 57),Z4080⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4546,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5787 u36 36),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2359,(R (R Z7423 u24 24) u88 88),Z2359,Z2359⟩,Z3267⟩,⟨⟨(R u91 Z555 91),(R (R Z4765 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),(R (R Z6123 u24 24) u88 88),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2577,(R Z7768 u128 128),Z2577,Z2577⟩,Z3574⟩,⟨⟨Z724,(R Z5013 u36 36),Z724,Z724⟩,⟨(R u91 Z1586 91),Z6833,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2794,Z3841⟩,⟨⟨Z906,Z5431,Z906,Z906⟩,⟨(R u121 Z2093 121),Z7072,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3003 27) 57),Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),Z5506,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 (R u35 Z2175 35) 44),Z7126,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z294 u72 72),Z4640,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5845,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2411,(R (R Z7509 u24 24) u88 88),Z2411,Z2411⟩,Z3317⟩,⟨⟨Z647,(R (R Z4811 u8 8) u72 72),Z647,Z647⟩,⟨Z1505,(R (R Z6474 u24 24) u88 88),Z1505,Z1505⟩,(R u52 Z2648 52),Z3644⟩,⟨⟨Z766,Z5165,Z766,Z766⟩,⟨(R (R Z1658 u88 88) u128 128),Z6932,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,(R Z2856 u103 103),(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4444,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1029,(R Z5667 u36 36),Z1029,Z1029⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7308 u24 24) u88 88),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3192⟩,⟨⟨(R u65 Z450 65),Z4696,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1380 91),Z5871,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2439,(R (R (R Z7642 u24 24) u88 88) u128 128),Z2439,Z2439⟩,Z3382⟩,⟨⟨Z685,(R (R (R Z4860 u8 8) u36 36) u72 72),Z685,Z685⟩,⟨Z1535,Z6668,Z1535,Z1535⟩,(R u37 Z2703 37),Z3742⟩,⟨⟨Z796,(R Z5373 u36 36),Z796,Z796⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R Z6977 u24 24) u88 88),(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,(R u121 Z2934 121),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z4512,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u21 Z1102 21),Z5751,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2325,Z7360,Z2325,Z2325⟩,Z3221⟩,⟨⟨(R u74 Z509 74),(R (R Z4736 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1398 27),Z6091,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2519 121),Z7691,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3489⟩,⟨⟨Z707,(R (R Z4888 u8 8) u72 72),Z707,Z707⟩,⟨Z1552,(R (R Z6781 u24 24) u88 88),Z1552,Z1552⟩,(R Z2776 u38 38),Z3813⟩,⟨⟨(R Z828 u72 72),Z5400,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z7034,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,(R u57 Z2955 57),Z4112⟩⟩,⟨⟨⟨Z182,(R Z4556 u36 36),Z182,Z182⟩,⟨(R Z1147 u88 88),Z5793,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2368,(R (R Z7431 u24 24) u88 88),Z2368,Z2368⟩,Z3271⟩,⟨⟨(R u44 Z583 44),(R (R Z4781 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1447,(R (R Z6248 u24 24) u88 88),Z1447,Z1447⟩,⟨Z2587,Z7846,Z2587,Z2587⟩,Z3589⟩,⟨⟨Z735,Z5021,Z735,Z735⟩,⟨(R u91 Z1596 91),Z6872,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2803 u102 102),Z3868⟩,⟨⟨Z914,Z5447,Z914,Z914⟩,⟨(R u121 Z2106 121),Z7080,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3038 91) 121),Z4250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4288,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z5461,Z924,Z924⟩,⟨(R u44 Z2128 44),Z7090,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R (R (R Z3099 u108 108) u116 116) u128 128)⟩,⟨⟨Z191,(R Z4578 u36 36),Z191,Z191⟩,⟨(R Z1173 u24 24),Z5818,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2379 u102 102),Z7447,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3276⟩,⟨⟨(R u74 Z605 74),(R (R Z4791 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1483,(R Z6346 u128 128),Z1483,Z1483⟩,Z2592,Z3614⟩,⟨⟨Z752,Z5037,Z752,Z752⟩,⟨(R Z1627 u24 24),(R Z6882 u128 128),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2829,Z3883⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4348,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z970 91),(R Z5548 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u44 Z2224 44),(R Z7136 u128 128),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4662,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1330 u10 10),Z5850,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2421,Z7525,Z2421,Z2421⟩,Z3352⟩,⟨⟨Z666,(R (R Z4826 u8 8) u72 72),Z666,Z666⟩,⟨Z1511,(R (R Z6485 u24 24) u88 88),Z1511,Z1511⟩,(R u52 Z2656 52),Z3661⟩,⟨⟨Z773,Z5322,Z773,Z773⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6943,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,Z2861,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4468,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5727,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u37 Z2285 37),(R (R Z7333 u24 24) u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3203⟩,⟨⟨(R u74 Z492 74),Z4712,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1385 91),(R (R Z5981 u24 24) u88 88),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2448 44),(R (R (R Z7651 u24 24) u88 88) u128 128),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3441⟩,⟨⟨(R Z694 u10 10),(R (R Z4868 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1541,(R (R Z6719 u24 24) u88 88),Z1541,Z1541⟩,(R u101 Z2732 101),Z3749⟩,⟨⟨Z806,(R Z5379 u36 36),Z806,Z806⟩,⟨(R u37 Z1880 37),Z6986,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2939 121),(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4528,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1113,(R Z5771 u36 36),Z1113,Z1113⟩,⟨(R Z2350 u38 38),(R Z7387 u128 128),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u27 Z531 27),(R (R Z4747 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),Z6105,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2541,Z7721,Z2541,Z2541⟩,Z3519⟩,⟨⟨Z712,(R (R Z4898 u8 8) u72 72),Z712,Z712⟩,⟨(R u27 Z1564 27),(R (R Z6818 u24 24) u88 88),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2781,Z3820⟩,⟨⟨(R u65 Z872 65),Z5405,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z7062,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,(R u121 Z2977 121),Z4178⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4304,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z930,(R Z5470 u36 36),Z930,Z930⟩,⟨(R u74 Z2152 74),(R (R Z7112 u24 24) u88 88),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R (R (R Z3103 u108 108) u116 116) u128 128)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4596,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5828,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2388,Z7477,Z2388,Z2388⟩,Z3280⟩,⟨⟨Z621,(R (R Z4796 u8 8) u72 72),Z621,Z621⟩,⟨(R Z1498 u85 85),Z6362,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u52 (R u35 Z2600 35) 52),Z3632⟩,⟨⟨Z757,Z5061,Z757,Z757⟩,⟨Z1635,(R (R Z6920 u24 24) u88 88),Z1635,Z1635⟩,Z2837,(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4364,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z979 91),Z5591,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 Z2230 44),Z7165,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3166⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4670,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u74 Z1347 74),Z5854,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2430 u103 103),Z7555,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3359⟩,⟨⟨Z671,(R (R Z4847 u8 8) u72 72),Z671,Z671⟩,⟨Z1518,(R (R (R Z6490 u24 24) u88 88) u128 128),Z1518,Z1518⟩,(R u52 Z2665 52),Z3668⟩,⟨⟨Z777,Z5327,Z777,Z777⟩,⟨Z1752,Z6949,Z1752,Z1752⟩,(R u104 Z2888 104),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4486,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5736,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z2310 101),(R (R Z7341 u24 24) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u74 Z498 74),Z4722,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1390 91),Z6024,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2465,(R (R (R Z7677 u24 24) u88 88) u128 128),Z2465,Z2465⟩,Z3451⟩,⟨⟨Z700,(R (R Z4876 u8 8) u72 72),Z700,Z700⟩,⟨Z1545,Z6746,Z1545,Z1545⟩,(R Z2748 u85 85),Z3754⟩,⟨⟨Z813,Z5383,Z813,Z813⟩,⟨(R u101 Z1899 101),Z6999,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2943 121),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4540,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1139,(R Z5780 u36 36),Z1139,Z1139⟩,⟨(R Z2355 u38 38),(R (R Z7399 u24 24) u88 88),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3263⟩,⟨⟨(R u91 Z548 91),(R (R Z4759 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1425 91),Z6115,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2560,(R Z7758 u128 128),Z2560,Z2560⟩,Z3563⟩,⟨⟨(R u74 Z716 74),(R (R Z4902 u8 8) u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1580 91),(R (R Z6826 u24 24) u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2788,Z3827⟩,⟨⟨Z896,Z5415,Z896,Z896⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),(R Z7067 u128 128),(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,(R u121 Z2981 121),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4322,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z5494,Z934,Z934⟩,⟨(R u74 Z2163 74),(R (R (R Z7117 u24 24) u88 88) u128 128),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4622,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5836,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2403,(R (R Z7502 u24 24) u88 88),Z2403,Z2403⟩,Z3284⟩,⟨⟨(R Z640 u5 5),(R (R Z4806 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1502,(R (R Z6456 u24 24) u88 88),Z1502,Z1502⟩,(R (R Z2644 u99 99) u116 116),Z3639⟩,⟨⟨Z761,Z5145,Z761,Z761⟩,⟨(R Z1655 u128 128),Z6929,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2850,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4408,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 Z1005 52),Z5636,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u44 Z2239 44),Z7296,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3175⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4684,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1377 27),Z5868,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2435,(R (R Z7638 u24 24) u88 88),Z2435,Z2435⟩,Z3376⟩,⟨⟨Z679,(R (R Z4856 u8 8) u72 72),Z679,Z679⟩,⟨Z1529,(R Z6568 u128 128),Z1529,Z1529⟩,(R u52 (R Z2672 u36 36) 52),Z3726⟩,⟨⟨Z783,Z5357,Z783,Z783⟩,⟨(R Z1761 u102 102),(R (R Z6971 u24 24) u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2931 121),(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4502,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z5748,Z1095,Z1095⟩,⟨(R u101 Z2317 101),Z7350,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3211⟩,⟨⟨(R u74 Z506 74),Z4730,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1394,(R (R Z6055 u24 24) u88 88),Z1394,Z1394⟩,⟨(R u57 Z2490 57),(R (R Z7685 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3470⟩,⟨⟨(R u74 Z704 74),(R (R Z4885 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1549,Z6773,Z1549,Z1549⟩,Z2766,Z3799⟩,⟨⟨(R Z824 u72 72),Z5392,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z7026 u128 128),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u57 Z2950 57),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4548,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5788 u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2361,(R (R Z7424 u24 24) u88 88),Z2361,Z2361⟩,Z3268⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),(R (R Z6124 u24 24) u88 88),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2584,Z7834,Z2584,Z2584⟩,Z3575⟩,⟨⟨Z726,(R Z5014 u36 36),Z726,Z726⟩,⟨(R u91 Z1590 91),Z6846,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2797,Z3854⟩,⟨⟨Z908,Z5432,Z908,Z908⟩,⟨(R u121 Z2096 121),Z7076,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3014 27) 57),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4330 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),Z5507,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z2217 u99 99) u108 108),Z7131,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4646,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5846,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2412,(R (R Z7510 u24 24) u88 88),Z2412,Z2412⟩,Z3322⟩,⟨⟨Z648,(R (R Z4812 u8 8) u72 72),Z648,Z648⟩,⟨Z1506,(R (R Z6476 u24 24) u88 88),Z1506,Z1506⟩,(R u52 Z2649 52),Z3645⟩,⟨⟨Z768,Z5175,Z768,Z768⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6934 u24 24) u88 88),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2857 u103 103),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4448,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1036 u88 88),Z5691,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7310,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3193⟩,⟨⟨(R u74 Z486 74),Z4700,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1381 91),Z5890,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2441 44),(R (R Z7646 u24 24) u88 88),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3384⟩,⟨⟨Z686,(R (R (R Z4863 u8 8) u36 36) u72 72),Z686,Z686⟩,⟨Z1537,(R Z6672 u128 128),Z1537,Z1537⟩,(R u37 Z2706 37),Z3743⟩,⟨⟨(R Z799 u8 8),(R Z5374 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R Z6979 u24 24) u88 88),(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,(R u121 Z2935 121),(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R Z4514 u36 36),(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u21 Z1103 21),(R Z5761 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2329,(R Z7361 u128 128),Z2329,Z2329⟩,Z3232⟩,⟨⟨(R u74 Z510 74),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1399 27),Z6092,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2523 121),Z7694,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3491⟩,⟨⟨(R u74 Z708 74),(R (R Z4889 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1554 27),Z6782,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2777 u38 38),Z3814⟩,⟨⟨(R Z829 u72 72),Z5401,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1972 37),(R Z7036 u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2973 121),Z4148⟩⟩,⟨⟨⟨Z187,(R Z4560 u36 36),Z187,Z187⟩,⟨Z1148,Z5795,Z1148,Z1148⟩,⟨Z2371,(R (R Z7432 u24 24) u88 88),Z2371,Z2371⟩,Z3272⟩,⟨⟨(R u74 Z592 74),(R (R Z4782 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u21 Z1455 21),Z6276,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2588 u116 116),(R Z7847 u128 128),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3595⟩,⟨⟨Z738,Z5022,Z738,Z738⟩,⟨(R u91 Z1597 91),(R Z6873 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2804 u102 102),Z3874⟩,⟨⟨Z916,Z5448,Z916,Z916⟩,⟨(R u121 Z2109 121),(R Z7081 u128 128),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 (R u91 Z3040 91) 121),Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4296,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z925,Z5462,Z925,Z925⟩,⟨(R u44 Z2129 44),Z7092,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R (R Z3100 u116 116) u128 128)⟩,⟨⟨(R Z192 u72 72),(R Z4580 u36 36),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1193,Z5819,Z1193,Z1193⟩,⟨(R Z2380 u102 102),Z7448,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3277⟩,⟨⟨Z608,(R (R Z4793 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1494 u85 85),(R Z6348 u128 128),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z2593 u116 116),Z3615⟩,⟨⟨Z753,Z5039,Z753,Z753⟩,⟨(R Z1628 u24 24),(R Z6883 u128 128),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2832,Z3887⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),Z5572,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z2226 44),Z7158,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4664,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1331 u10 10),Z5851,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2424,Z7526,Z2424,Z2424⟩,Z3353⟩,⟨⟨Z668,(R (R Z4827 u8 8) u72 72),Z668,Z668⟩,⟨Z1513,(R (R Z6486 u24 24) u88 88),Z1513,Z1513⟩,(R u52 Z2658 52),Z3663⟩,⟨⟨Z774,Z5323,Z774,Z774⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6944,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,(R u52 Z2864 52),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4470,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1044 21),Z5733,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z2291 37),(R (R Z7337 u24 24) u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3204⟩,⟨⟨(R u74 Z495 74),Z4714,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1387 91),(R (R Z5982 u24 24) u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2451,(R (R Z7673 u24 24) u88 88),Z2451,Z2451⟩,Z3443⟩,⟨⟨(R Z697 u10 10),(R (R Z4869 u8 8) u72 72),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1542,Z6729,Z1542,Z1542⟩,(R u101 Z2734 101),Z3750⟩,⟨⟨Z807,(R Z5380 u36 36),Z807,Z807⟩,⟨(R u37 Z1885 37),Z6990,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2940 121),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4532,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R Z5775 u36 36),Z1114,Z1114⟩,⟨(R Z2351 u38 38),Z7390,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u91 Z541 91),(R (R Z4748 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1422 91),Z6107,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u52 Z2553 52),Z7754,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3524⟩,⟨⟨Z713,(R (R Z4899 u8 8) u72 72),Z713,Z713⟩,⟨(R u27 Z1565 27),(R (R Z6819 u24 24) u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2783,Z3821⟩,⟨⟨(R Z878 u85 85),Z5408,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z7063,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z2978 121),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4308,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,Z5481,Z931,Z931⟩,⟨Z2160,(R (R Z7113 u24 24) u88 88),Z2160,Z2160⟩,Z3105⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4608,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5829,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2389,(R Z7478 u128 128),Z2389,Z2389⟩,Z3281⟩,⟨⟨Z628,(R (R Z4802 u8 8) u72 72),Z628,Z628⟩,⟨(R Z1499 u85 85),(R (R Z6450 u24 24) u88 88),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u52 (R u35 Z2604 35) 52),Z3633⟩,⟨⟨Z758,(R Z5078 u36 36),Z758,Z758⟩,⟨Z1644,Z6921,Z1644,Z1644⟩,Z2839,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4366,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z980 91),Z5596,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z2233 44),(R Z7166 u128 128),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3172⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4672,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u74 Z1350 74),Z5857,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2432 u103 103),Z7559,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3372⟩,⟨⟨Z673,(R (R (R Z4849 u8 8) u36 36) u72 72),Z673,Z673⟩,⟨Z1520,(R (R (R Z6491 u24 24) u88 88) u128 128),Z1520,Z1520⟩,(R u52 (R Z2668 u36 36) 52),Z3670⟩,⟨⟨Z778,Z5334,Z778,Z778⟩,⟨Z1753,Z6956,Z1753,Z1753⟩,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z88,Z4488,Z88,Z88⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5737,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z2311 101),(R (R (R Z7342 u24 24) u88 88) u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u74 Z500 74),Z4724,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1391 91),(R Z6028 u128 128),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u104 Z2470 104),(R (R Z7679 u24 24) u88 88),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3456⟩,⟨⟨Z701,(R (R Z4878 u8 8) u72 72),Z701,Z701⟩,⟨Z1546,(R Z6747 u128 128),Z1546,Z1546⟩,Z2753,Z3756⟩,⟨⟨Z816,Z5385,Z816,Z816⟩,⟨(R u101 Z1901 101),Z7022,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2944 121),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4542,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1140,(R Z5783 u36 36),Z1140,Z1140⟩,⟨Z2356,Z7401,Z2356,Z2356⟩,Z3265⟩,⟨⟨(R u91 Z550 91),(R (R Z4760 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),(R (R Z6121 u24 24) u88 88),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2573,Z7761,Z2573,Z2573⟩,Z3564⟩,⟨⟨Z717,(R (R Z4903 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1584 91),(R (R Z6827 u24 24) u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2790,Z3835⟩,⟨⟨Z898,Z5417,Z898,Z898⟩,⟨(R u57 Z2067 57),(R (R Z7070 u24 24) u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2982 121),Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4324,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z5497,Z935,Z935⟩,⟨(R Z2164 u108 108),Z7118,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4624,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5840,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2404,(R (R Z7506 u24 24) u88 88),Z2404,Z2404⟩,Z3285⟩,⟨⟨(R Z642 u5 5),(R (R Z4809 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1503,(R (R Z6470 u24 24) u88 88),Z1503,Z1503⟩,(R (R Z2645 u99 99) u116 116),Z3641⟩,⟨⟨Z764,(R Z5152 u36 36),Z764,Z764⟩,⟨(R (R Z1656 u88 88) u128 128),Z6930,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,(R Z2853 u103 103),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4412,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u52 Z1009 52),Z5656,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u44 Z2242 44),Z7301,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3178⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4688,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1378 91),Z5869,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2436 44),(R (R Z7640 u24 24) u88 88),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3378⟩,⟨⟨Z680,(R (R Z4857 u8 8) u72 72),Z680,Z680⟩,⟨Z1531,Z6664,Z1531,Z1531⟩,(R u52 (R Z2673 u36 36) 52),Z3727⟩,⟨⟨Z787,Z5358,Z787,Z787⟩,⟨(R Z1763 u102 102),(R (R Z6972 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2932 121),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z4504,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u21 Z1100 21),Z5749,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z2320 101),Z7356,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3214⟩,⟨⟨(R u74 Z507 74),Z4732,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1395 27),(R (R Z6056 u24 24) u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u57 Z2499 57),(R (R (R Z7686 u24 24) u88 88) u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3472⟩,⟨⟨Z705,(R (R Z4886 u8 8) u72 72),Z705,Z705⟩,⟨Z1550,Z6774,Z1550,Z1550⟩,Z2771,Z3810⟩,⟨⟨(R Z825 u72 72),Z5394,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 (R u35 Z1969 35) 37),Z7028,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,(R u57 Z2952 57),Z4096⟩⟩,⟨⟨⟨Z175,Z4550,Z175,Z175⟩,⟨(R (R Z1144 u85 85) u88 88),Z5789,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2362,(R (R Z7428 u24 24) u88 88),Z2362,Z2362⟩,Z3269⟩,⟨⟨Z565,(R (R Z4777 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1430 91),Z6152,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2585,Z7835,Z2585,Z2585⟩,Z3578⟩,⟨⟨Z728,(R Z5016 u36 36),Z728,Z728⟩,⟨(R u91 Z1591 91),(R Z6847 u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2800 u102 102),Z3861⟩,⟨⟨Z910,Z5441,Z910,Z910⟩,⟨(R u121 Z2100 121),Z7077,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 (R u27 Z3015 27) 57),Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4334,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z954 27),Z5508,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z2219 u108 108),Z7132,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4652,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5847,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2414,(R (R (R Z7511 u24 24) u88 88) u128 128),Z2414,Z2414⟩,Z3326⟩,⟨⟨Z656,(R (R Z4819 u8 8) u72 72),Z656,Z656⟩,⟨Z1507,(R (R Z6481 u24 24) u88 88),Z1507,Z1507⟩,(R u52 Z2651 52),Z3647⟩,⟨⟨Z770,Z5297,Z770,Z770⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6935,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2858 u103 103),(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4456,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z5714 u36 36),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7315,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3194⟩,⟨⟨(R u74 Z488 74),Z4704,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1382 91),Z5942,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2442 44),(R (R Z7647 u24 24) u88 88),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3385⟩,⟨⟨Z687,(R (R (R Z4865 u8 8) u36 36) u72 72),Z687,Z687⟩,⟨Z1538,Z6682,Z1538,Z1538⟩,(R u37 (R u21 Z2710 21) 37),Z3745⟩,⟨⟨(R Z801 u8 8),(R Z5376 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u104 Z1857 104),(R (R Z6980 u24 24) u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 Z2936 121),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4516 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1104 21),(R Z5763 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2339,Z7383,Z2339,Z2339⟩,Z3236⟩,⟨⟨(R u74 Z511 74),(R (R Z4743 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1400 27),Z6094,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2525 121),Z7695,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3495⟩,⟨⟨(R u74 Z709 74),(R (R Z4890 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1558 27),Z6787,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2778 u38 38),Z3816⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5402,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1973 37),(R (R Z7056 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2974 121),Z4154⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4568 u36 36),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1160 21),Z5799,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2374,(R (R (R Z7433 u24 24) u88 88) u128 128),Z2374,Z2374⟩,Z3273⟩,⟨⟨(R u74 Z593 74),(R (R Z4783 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u21 Z1467 21),(R Z6292 u128 128),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2589 u116 116),(R Z7848 u128 128),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3598⟩,⟨⟨Z739,Z5026,Z739,Z739⟩,⟨(R u91 Z1598 91),Z6875,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2805 u102 102),Z3875⟩,⟨⟨Z920,Z5450,Z920,Z920⟩,⟨Z2112,(R (R Z7083 u24 24) u88 88),Z2112,Z2112⟩,(R u121 (R u91 Z3041 91) 121),Z4256⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26610 ok26610)
