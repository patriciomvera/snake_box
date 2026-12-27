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
private def s26185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783718703467708456) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 8412724189696705167388) (lf 3154452519) (lf 3154452519)) (node (lf 14295916691) (lf 1112496870838009888) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 8707863105269526151228) (lf 974951) (lf 974951))) (node (node (lf 900812294652502148) (lf 1035951072684589152) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4362461225) (lf 9371954888128416448552) (lf 4362461225) (lf 4362461225)) (node (lf 121510733455517) (lf 8781370829800298774536) (lf 121510733455517) (lf 121510733455517)) (lf 70927023841345)) (node (node (lf 10404224882845128286226) (lf 105564391079976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 94905178124558541550665754) (lf 9297996781644673400884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 125909316706469) (lf 882808890453426236) (lf 125909316706469) (lf 125909316706469)) (lf 3408183)) (node (node (lf 8191075032088930599054) (lf 138552693194836) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 98415687041032) (lf 12819325087) (lf 12819325087)) (node (lf 69826572574823) (lf 8191093043734633545754) (lf 69826572574823) (lf 69826572574823)) (lf 3391859))) (node (node (node (lf 1335435) (lf 1080971124630487086) (lf 1335435) (lf 1335435)) (node (lf 2751766537) (lf 9371720695450234617886) (lf 2751766537) (lf 2751766537)) (node (lf 1761367) (lf 990899682174271556) (lf 1761367) (lf 1761367)) (node (lf 8523833403) (lf 1062970466929311836) (lf 8523833403) (lf 8523833403))) (node (node (lf 95668115988618) (lf 1135043454868357240) (lf 95668115988618) (lf 95668115988618)) (node (lf 1482931) (lf 6862999537914772619308) (lf 1482931) (lf 1482931)) (node (lf 105784551419033653416149022) (lf 8191237149027105013768) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926084087873)) (node (node (lf 51131384569883) (lf 117659287601196) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064438813) (lf 9371954901322555981888) (lf 33539064438813) (lf 33539064438813)) (node (lf 135255904018598) (lf 1071978766501003358) (lf 135255904018598) (lf 135255904018598)) (lf 3195205)) (node (node (lf 10625756950164884652056) (lf 138554572243056) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115624272032) (lf 78074721787918) (lf 106115624272032) (lf 106115624272032)) (node (lf 1144045712696983726) (lf 8707863086577828479002) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3309953))) (node (node (node (lf 13221601413) (lf 963877535526600768) (lf 13221601413) (lf 13221601413)) (node (lf 499757) (lf 8855247895680004816936) (lf 499757) (lf 499757)) (node (lf 1549304248956272724) (lf 738667313829806088) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 68727329366109)) (node (node (lf 14295441541) (lf 126454038577176) (lf 14295441541) (lf 14295441541)) (node (lf 1515687) (lf 1080973873275338796) (lf 1515687) (lf 1515687)) (node (lf 6510338141) (lf 738668413609869326) (lf 6510338141) (lf 6510338141)) (lf 3326223)) (node (node (lf 12684894365) (lf 105565196386356) (lf 12684894365) (lf 12684894365)) (node (lf 139100906021045) (lf 1135043458961997944) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315742819) (lf 8707583856803861233678) (lf 7315742819) (lf 7315742819)) (lf 3195219)) (node (node (lf 1008911880453079196) (lf 7084387477402337886232) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026937276495052932) (lf 129751768203315) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056437) (lf 8191237162221244547104) (lf 2056437) (lf 2056437)) (lf 14362894422))) (node (node (node (lf 1122313) (lf 136352864755832) (lf 1122313) (lf 1122313)) (node (lf 129754989961356) (lf 1035937876733116456) (lf 129754989961356) (lf 129754989961356)) (node (lf 16846119067) (lf 639585922467348488) (lf 16846119067) (lf 16846119067)) (lf 1139544861982818492)) (node (node (lf 14429642899) (lf 94568603549726) (lf 14429642899) (lf 14429642899)) (node (lf 4362543129) (lf 9371972904725949218860) (lf 4362543129) (lf 4362543129)) (node (lf 6913040483) (lf 84671791628314) (lf 6913040483) (lf 6913040483)) (lf 3309861)) (node (node (lf 88521357615255) (lf 136352327729216) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401632412) (lf 9298185957018279116896) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 132507057873125) (lf 8707745986390446866446) (lf 132507057873125) (lf 132507057873125)) (lf 3318163)) (node (node (lf 99517413499043) (lf 8855193845887406506012) (lf 99517413499043) (lf 99517413499043)) (node (lf 128657491771530) (lf 882803942785318926) (lf 128657491771530) (lf 128657491771530)) (node (lf 8389599349) (lf 846766898489557028) (lf 8389599349) (lf 8389599349)) (lf 954870333587488792)))) (node (node (node (node (lf 286727) (lf 1008913530189774888) (lf 286727) (lf 286727)) (node (lf 11745435815) (lf 6346436652957855711262) (lf 11745435815) (lf 11745435815)) (node (lf 8043744303020015894674) (lf 1071955128343183392) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023655) (lf 8191345268403510935620) (lf 2023655) (lf 2023655))) (node (node (lf 774704907278172292) (lf 1135030264486920288) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583670313) (lf 9371972902526925963304) (lf 7583670313) (lf 7583670313)) (node (lf 139103053717661) (lf 8117306057544056471560) (lf 139103053717661) (lf 139103053717661)) (lf 70927023743073)) (node (node (lf 10404369013426501148690) (lf 123156577386536) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1126004373065261234) (lf 8265006138411358617658) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 134705543946405) (lf 1071960074803331132) (lf 134705543946405) (lf 134705543946405)) (lf 3359035)) (node (node (lf 8191210140077751713934) (lf 131955757547606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 1112467182413004808) (lf 17114325151) (lf 17114325151)) (node (lf 110621361578709332567638062) (lf 8117414153830718210074) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3252619))) (node (node (node (lf 1597603) (lf 1135014320159031342) (lf 1597603) (lf 1597603)) (node (lf 828755251310133384) (lf 900814494748737576) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 135254360342678) (lf 999920075568562268) (lf 135254360342678) (lf 135254360342678)) (lf 16980598971)) (node (node (lf 1728659) (lf 1144052853146370172) (lf 1728659) (lf 1728659)) (node (lf 93091568025198314593337380) (lf 7822257251347178405932) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123710025195679) (lf 8191345235418162102280) (lf 123710025195679) (lf 123710025195679)) (lf 3383707)) (node (node (lf 1279072875734892573) (lf 131952938975276) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 35738221977629) (lf 9150666030031676768320) (lf 35738221977629) (lf 35738221977629)) (node (lf 6913040425) (lf 130851279994990) (lf 6913040425) (lf 6913040425)) (lf 3342661)) (node (node (lf 88521357631641) (lf 139654889193596) (lf 88521357631641) (lf 88521357631641)) (node (lf 1859779) (lf 98417029251104) (lf 1859779) (lf 1859779)) (node (lf 7584211053) (lf 6936714450018637217824) (lf 7584211053) (lf 7584211053)) (lf 10604339230))) (node (node (node (lf 1105927) (lf 1080969473014235200) (lf 1105927) (lf 1105927)) (node (lf 7315365933) (lf 9371783751342576058408) (lf 7315365933) (lf 7315365933)) (node (lf 1794139) (lf 999876092217769992) (lf 1794139) (lf 1794139)) (lf 114852565098911132447113276)) (node (node (lf 954848893111255172) (lf 139648178307096) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1466535) (lf 8265096202707324796972) (lf 1466535) (lf 1466535)) (node (lf 6510338081) (lf 999877191997833230) (lf 6510338081) (lf 6510338081)) (lf 3293467)) (node (node (lf 121508719763613) (lf 116560715481146) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557138589) (lf 9150593983432754987092) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906726115) (lf 7231862345302922264590) (lf 15906726115) (lf 15906726115)) (lf 3277145)) (node (node (lf 11208532131) (lf 7896161310237346398232) (lf 11208532131) (lf 11208532131)) (node (lf 179227241136134) (lf 130851279847475) (lf 179227241136134) (lf 179227241136134)) (node (lf 2056439) (lf 8191345248612301635616) (lf 2056439) (lf 2056439)) (lf 15302418532))) (node (node (node (lf 9740061028098481635332) (lf 963886881576763476) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 909359) (lf 7896161319033439420456) (lf 909359) (lf 909359)) (node (lf 53332555767837) (lf 7231817306008113594376) (lf 53332555767837) (lf 53332555767837)) (lf 115457138711704186634616894)) (node (node (lf 1253401) (lf 116558836432926) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 9298276000423524368428) (lf 12416622761) (lf 12416622761)) (node (lf 15369789603) (lf 990879888347725856) (lf 15369789603) (lf 15369789603)) (lf 3260715)) (node (node (lf 88521357582479) (lf 14362935382) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 9372026976508780085344) (lf 4362592315) (lf 4362592315)) (node (lf 130307900350637) (lf 8707854072781503954958) (lf 130307900350637) (lf 130307900350637)) (lf 3178861)) (node (node (lf 125905692598437) (lf 7084324429206577840156) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449862223) (lf 1071955127135223822) (lf 7449862223) (lf 7449862223)) (node (lf 16980582645) (lf 990882086565675044) (lf 16980582645) (lf 16980582645)) (lf 1080971123154092056)))) (node (node (node (node (lf 1204357) (lf 864785695783780396) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 7084324430306089467934) (lf 15503515811) (lf 15503515811)) (node (lf 121510330785989) (lf 846775147242684452) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712122612) (lf 8707863109667572662340) (lf 16712122612) (lf 16712122612))) (node (node (lf 1171471) (lf 1080990367493259366) (lf 1171471) (lf 1171471)) (node (lf 11216124835161132335144) (lf 9150666016837537234984) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1135028616763703452) (lf 738665114269679624) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889590881)) (node (node (lf 6862900449933387776138) (lf 136350717116456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548349) (lf 9298185936127558189114) (lf 1548349) (lf 1548349)) (node (lf 1099004218327990436) (lf 1062957273595084868) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178813)) (node (node (lf 53328528793629) (lf 138553498501216) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862567457) (lf 846775145363636232) (lf 70922862567457) (lf 70922862567457)) (node (lf 140203907735783) (lf 8117450182627737239578) (lf 140203907735783) (lf 140203907735783)) (lf 3375485))) (node (node (node (lf 4630585349) (lf 1116999922052169780) (lf 4630585349) (lf 4630585349)) (node (lf 101166412497032) (lf 9150359772062875484200) (lf 101166412497032) (lf 101166412497032)) (node (lf 5839167513) (lf 1112519965682810988) (lf 5839167513) (lf 5839167513)) (lf 16846250171)) (node (node (lf 12147957907) (lf 94568200896536) (lf 12147957907) (lf 12147957907)) (node (lf 12685058213) (lf 9297996777246626889772) (lf 12685058213) (lf 12685058213)) (node (lf 140202699612375) (lf 8707863076682223829000) (lf 140202699612375) (lf 140202699612375)) (lf 3260681)) (node (node (lf 121506840682651) (lf 105564793733166) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311901) (lf 9372062987713613070400) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121098341) (lf 8117261024846317568014) (lf 8121098341) (lf 8121098341)) (lf 3260743)) (node (node (lf 123705863954585) (lf 7895963151853741735960) (lf 123705863954585) (lf 123705863954585)) (node (lf 178127595151364) (lf 135800693030948) (lf 178127595151364) (lf 178127595151364)) (node (lf 8657969261) (lf 8781388857392947822624) (lf 8657969261) (lf 8657969261)) (lf 11543863340))) (node (node (node (lf 188423) (lf 1135012668542779456) (lf 188423) (lf 188423)) (node (lf 59927477723173) (lf 8265006128515753967656) (lf 59927477723173) (lf 59927477723173)) (node (lf 14967087323) (lf 5682236760618164142088) (lf 14967087323) (lf 14967087323)) (lf 139104664527069)) (node (node (lf 954862087519273092) (lf 105563585773596) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 2023615) (lf 8265105209906579554348) (lf 2023615) (lf 2023615)) (node (lf 70925010313249) (lf 720660612170121242) (lf 70925010313249) (lf 70925010313249)) (lf 3359007)) (node (node (lf 121508719730829) (lf 138550948364346) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472861) (lf 9298239993616737894484) (lf 139101174472861) (lf 139101174472861)) (node (lf 1126030764565946594) (lf 8781388847497343172622) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3244381)) (node (node (lf 1351717) (lf 9150548914451132366872) (lf 1351717) (lf 1351717)) (node (lf 876623) (lf 9396289587) (lf 876623) (lf 876623)) (node (lf 2056419) (lf 8781650066171335786528) (lf 2056419) (lf 2056419)) (lf 16644137080))) (node (node (node (lf 110511187370119) (lf 1080980471888609364) (lf 110511187370119) (lf 110511187370119)) (node (lf 131404458745999) (lf 8265105207707556298792) (lf 131404458745999) (lf 131404458745999)) (node (lf 12839366271999406669852) (lf 8781343808202534502408) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1148555360443678942)) (node (node (lf 88520954929289) (lf 131951999451166) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 1026930677881012270) (lf 12953526425) (lf 12953526425)) (node (lf 8634112179769926238370) (lf 87970326511648) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211569)) (node (node (lf 87421577519247) (lf 16644636792) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 8855473108646722584676) (lf 4228341791) (lf 4228341791)) (node (lf 139104396091565) (lf 999877191192526862) (lf 139104396091565) (lf 139104396091565)) (lf 3309933)) (node (node (lf 125906229436549) (lf 6862999529118679597084) (lf 125906229436549) (lf 125906229436549)) (node (lf 1835208) (lf 1112477079225761818) (lf 1835208) (lf 1835208)) (node (lf 16980549861) (lf 8191237177614407335996) (lf 16980549861) (lf 16980549861)) (lf 1116978478823964700)))) (node (node (node (node (lf 1204359) (lf 1080958477897957420) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 8264916051025648255006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832804037) (lf 1071955128611618852) (lf 14832804037) (lf 14832804037)) (node (lf 16712122552) (lf 8707863122861712195676) (lf 16712122552) (lf 16712122552))) (node (node (lf 1216014783430770703) (lf 1117024662070427760) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1369155863667114024) (lf 9372080988917983051816) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 53332690001951) (lf 8707709954294892953608) (lf 53332690001951) (lf 53332690001951)) (lf 70926889394241)) (node (node (lf 8043618172539877081226) (lf 102266124582956) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311931) (lf 8265105220901695832128) (lf 68723839311931) (lf 68723839311931)) (node (lf 909415) (lf 1062970467734618204) (lf 909415) (lf 909415)) (lf 3350935)) (node (node (lf 35736342732825) (lf 136354743648356) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557171361) (lf 98415418540040) (lf 106115557171361) (lf 106115557171361)) (node (lf 140203773452463) (lf 882790197950447642) (lf 140203773452463) (lf 140203773452463)) (lf 3359103))) (node (node (node (lf 11074084997) (lf 1116994971498381370) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965370924) (lf 8412499016312405999656) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8120967253) (lf 135805658988654) (lf 8120967253) (lf 8120967253)) (lf 68727732019293)) (node (node (lf 10537345157) (lf 116558433779736) (lf 10537345157) (lf 10537345157)) (node (lf 9002857885867424759972) (lf 8855301941074556616748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1144037465621479582) (lf 1062924287440945160) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3211535)) (node (node (lf 103914386186381) (lf 136351119769646) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187765) (lf 1117015866312949856) (lf 106115557187765) (lf 106115557187765)) (node (lf 1621357445350457384) (lf 6936696425724523053070) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3195211)) (node (node (lf 123708011454621) (lf 6862963498122637312024) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 120958292688988) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175194349) (lf 8707709967489032486944) (lf 16175194349) (lf 16175194349)) (lf 12886040640))) (node (node (node (lf 11208302727) (lf 117661167542358) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 9371810772940340330536) (lf 130304812884109) (lf 130304812884109)) (node (lf 14967070931) (lf 8117206978352254140424) (lf 14967070931) (lf 14967070931)) (lf 1139548161054703836)) (node (node (lf 10671562903) (lf 136349911810076) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 9150593961442522431532) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101321377) (lf 990876589812842522) (lf 15101321377) (lf 15101321377)) (lf 3326241)) (node (node (lf 52229017165851) (lf 123158187999296) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905906333) (lf 8855473100950141190230) (lf 139100905906333) (lf 139100905906333)) (node (lf 13429734148749317144620) (lf 8781496933888400261134) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3162463)) (node (node (lf 88255274378863047984037892) (lf 9298167903037351002136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925315) (lf 806229005224329230) (lf 1925315) (lf 1925315)) (node (lf 1859763) (lf 1071944680835235872) (lf 1859763) (lf 1859763)) (lf 702645114081869848))) (node (node (node (lf 756688309476966532) (lf 1080981571400237142) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130854635823246) (lf 8412724196293774934056) (lf 130854635823246) (lf 130854635823246)) (node (lf 123709890978005) (lf 7231844327605877866504) (lf 123709890978005) (lf 123709890978005)) (lf 9408965512754617893054)) (node (node (lf 101715631349897) (lf 94569274638376) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 8265105211006091182126) (lf 16711622809) (lf 16711622809)) (node (lf 6778560549) (lf 999889286625738788) (lf 6778560549) (lf 6778560549)) (lf 3375413)) (node (node (lf 122608365592731) (lf 123159530176596) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575599) (lf 9298276037806919712880) (lf 12953575599) (lf 12953575599)) (node (lf 1135039063399415980) (lf 8117288053041151606810) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3244399)) (node (node (lf 8412526037914533249156) (lf 9150449837458353291292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5839167571) (lf 135800021843994) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 8191345264005464424508) (lf 16443547829) (lf 16443547829)) (lf 1008893187278503966))))) (node (node (node (node (node (lf 155653) (lf 837761898996252712) (lf 155653) (lf 155653)) (node (lf 6912548903) (lf 9298185919634883772444) (lf 6912548903) (lf 6912548903)) (node (lf 14698602707) (lf 990890335050367008) (lf 14698602707) (lf 14698602707)) (node (lf 974935) (lf 999902479959965756) (lf 974935) (lf 974935))) (node (node (lf 1155211) (lf 1080987068958376032) (lf 1155211) (lf 1155211)) (node (lf 7583686697) (lf 8486529186987256873000) (lf 7583686697) (lf 7583686697)) (node (lf 139103322218709) (lf 720650715760164872) (lf 139103322218709) (lf 139103322218709)) (lf 70927023808625)) (node (node (lf 10404368998033204142098) (lf 13423149096) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105016045559963) (lf 9298023803242437673012) (lf 105016045559963) (lf 105016045559963)) (node (lf 134706081079493) (lf 990895281510514748) (lf 134706081079493) (lf 134706081079493)) (lf 3424567)) (node (node (lf 8191210140627843104918) (lf 139652204838996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 76974941724680) (lf 17114325179) (lf 17114325179)) (node (lf 69826572574767) (lf 8707601877799440515098) (lf 69826572574767) (lf 69826572574767)) (lf 3424627))) (node (node (node (lf 1597579) (lf 1116988374428614702) (lf 1597579) (lf 1597579)) (node (lf 335881) (lf 6862972508620426952734) (lf 335881) (lf 335881)) (node (lf 778327) (lf 1112511166905303108) (lf 778327) (lf 778327)) (node (lf 17114833147) (lf 1071977666184069212) (lf 17114833147) (lf 17114833147))) (node (node (lf 783713206178758790) (lf 1135043458626453624) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1532083) (lf 7084360466799689891884) (lf 1532083) (lf 1532083)) (node (lf 105785658228184424395685918) (lf 8707745983091911983112) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 116061638501487749844697152)) (node (node (lf 51131384602653) (lf 123156845821996) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860077) (lf 8855464081656258527296) (lf 68723570860077) (lf 68723570860077)) (node (lf 1108016365720846502) (lf 122055186972766) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227973)) (node (node (lf 10625756967207516225564) (lf 139654083887216) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115490054304) (lf 135799216635918) (lf 106115490054304) (lf 106115490054304)) (node (lf 1974385) (lf 8781650062872800903194) (lf 1974385) (lf 1974385)) (lf 13087473688))) (node (node (node (lf 1351813) (lf 1008911878976176192) (lf 1351813) (lf 1351813)) (node (lf 892973) (lf 9297969753449839362088) (lf 892973) (lf 892973)) (node (lf 1549291054145634328) (lf 846753704886894600) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 68726792364093)) (node (node (lf 14295670937) (lf 131951596797976) (lf 14295670937) (lf 14295670937)) (node (lf 1515671) (lf 1117002670294368300) (lf 1515671) (lf 1515671)) (node (lf 70925010329693) (lf 846754804666957838) (lf 70925010329693) (lf 70925010329693)) (lf 3162395)) (node (node (lf 14832378013) (lf 116560312827956) (lf 14832378013) (lf 14832378013)) (node (lf 103916399599773) (lf 8265105231896812109908) (lf 103916399599773) (lf 103916399599773)) (node (lf 893035) (lf 8781370833098833657870) (lf 893035) (lf 893035)) (lf 3424597)) (node (node (lf 1008911880453079192) (lf 900825488791437336) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 179227241136206) (lf 129754385711212) (lf 179227241136206) (lf 179227241136206)) (node (lf 2007267) (lf 8707745996286051516448) (lf 2007267) (lf 2007267)) (lf 15033524320))) (node (node (node (lf 9740061028098481635332) (lf 136352865214584) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877763625100) (lf 1080973873006903336) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9224371956933029675162) (lf 5903651732698609958920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2089087)) (node (node (lf 10671546503) (lf 95668115193886) (lf 10671546503) (lf 10671546503)) (node (lf 8120639529) (lf 9150620983040286703660) (lf 8120639529) (lf 8120639529)) (node (lf 7181492323) (lf 738678309214519328) (lf 7181492323) (lf 7181492323)) (lf 3326245)) (node (node (lf 88521357615247) (lf 138551351017536) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298010295745849426076) (lf 9150621011627589025888) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 139104396091627) (lf 8781532962685419290638) (lf 139104396091627) (lf 139104396091627)) (lf 3342687)) (node (node (lf 125905692565667) (lf 6420241642551826022428) (lf 125905692565667) (lf 125905692565667)) (node (lf 778319) (lf 990890333842407438) (lf 778319) (lf 778319)) (node (lf 8121131093) (lf 8191237164420267802660) (lf 8121131093) (lf 8121131093)) (lf 1008889888743620632)))) (node (node (node (node (lf 286739) (lf 1080956278874701864) (lf 286739) (lf 286739)) (node (lf 11342766215) (lf 8412471989217083588638) (lf 11342766215) (lf 11342766215)) (node (lf 1744981) (lf 1112519960582537248) (lf 1744981) (lf 1744981)) (node (lf 2023639) (lf 8707854102468317904964) (lf 2023639) (lf 2023639))) (node (node (lf 85771370446980) (lf 1144037463741677664) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583834157) (lf 8855473075661373751336) (lf 7583834157) (lf 7583834157)) (node (lf 1135030266232520916) (lf 8191093033839028895752) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023743041)) (node (node (lf 87421711769747) (lf 125355600674856) (lf 87421711769747) (lf 87421711769747)) (node (lf 9224227824150620029082) (lf 8855301948771138011194) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099008066820260036) (lf 103363489300540) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391803)) (node (node (lf 1318945) (lf 136353804124246) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 806232303356608520) (lf 1581121) (lf 1581121)) (node (lf 110621361574202983892762670) (lf 8707709964190497603610) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 837768496066019380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166412513444) (lf 7822194198753371848744) (lf 101166412513444) (lf 101166412513444)) (node (lf 135254830145686) (lf 135804451029084) (lf 135254830145686) (lf 135254830145686)) (lf 17114816747)) (node (node (lf 10403111059) (lf 1144052856904466556) (lf 10403111059) (lf 10403111059)) (node (lf 11363716799950966136882) (lf 8264979109117012951084) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 140202833862871) (lf 8707854069482969071624) (lf 140202833862871) (lf 140202833862871)) (lf 3178761)) (node (node (lf 10805813403) (lf 136350985551916) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311925) (lf 9298239982621621616704) (lf 68723839311925) (lf 68723839311925)) (node (lf 8121098343) (lf 5903651735997144842254) (lf 8121098343) (lf 8121098343)) (lf 3162439)) (node (node (lf 106113677910173) (lf 7084252369413516525592) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 87970326437920) (lf 1613893) (lf 1613893)) (node (lf 8657969263) (lf 7231862355198526914592) (lf 8657969263) (lf 8657969263)) (lf 13087522846))) (node (node (node (lf 1006706695) (lf 1080971125838446656) (lf 1006706695) (lf 1006706695)) (node (lf 4094009381) (lf 900825489865179176) (lf 4094009381) (lf 4094009381)) (node (lf 6376104027) (lf 1062926487001071624) (lf 6376104027) (lf 6376104027)) (lf 139105067180253)) (node (node (lf 954862087519273106) (lf 92369446043676) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1466519) (lf 9150539918246993887276) (lf 1466519) (lf 1466519)) (node (lf 70925010329633) (lf 1062927586781134862) (lf 70925010329633) (lf 70925010329633)) (lf 3326235)) (node (node (lf 12684861581) (lf 123157785346106) (lf 12684861581) (lf 12684861581)) (node (lf 139101174472885) (lf 9298167936022699835476) (lf 139101174472885) (lf 139101174472885)) (node (lf 16846266603) (lf 8117306060842591354894) (lf 16846266603) (lf 16846266603)) (lf 3342681)) (node (node (lf 15235063971) (lf 8265096191712208519192) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 130853897338990) (lf 13490495625) (lf 13490495625)) (node (lf 2023651) (lf 8707854082677108604960) (lf 2023651) (lf 2023651)) (lf 15436636262))) (node (node (node (lf 1188972293469052934) (lf 1008922877850550356) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3154436111) (lf 8265096200508301541416) (lf 3154436111) (lf 3154436111)) (node (lf 68725987057693) (lf 8117261021547782684680) (lf 68725987057693) (lf 68725987057693)) (lf 140204578824415)) (node (node (lf 2214797321) (lf 117658348077086) (lf 2214797321) (lf 2214797321)) (node (lf 12416622745) (lf 9372062976718496792620) (lf 12416622745) (lf 12416622745)) (node (lf 15772475619) (lf 999887087602483232) (lf 15772475619) (lf 15772475619)) (lf 3309867)) (node (node (lf 122606352326807) (lf 15034024032) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592303) (lf 9298276029010826690656) (lf 4362592303) (lf 4362592303)) (node (lf 139104127639725) (lf 8781641049076476379150) (lf 139104127639725) (lf 139104127639725)) (lf 3195245)) (node (node (lf 125906229469349) (lf 7822194192156302082076) (lf 125906229469349) (lf 125906229469349)) (node (lf 6375989263) (lf 1112519959374577678) (lf 6375989263) (lf 6375989263)) (node (lf 16712114405) (lf 8781650068370359042084) (lf 16712114405) (lf 16712114405)) (lf 1116999920173121560)))) (node (node (node (node (lf 1335429) (lf 1008900883859898412) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 900814494077648926) (lf 11745419399) (lf 11745419399)) (node (lf 14832804051) (lf 882803944261713956) (lf 14832804051) (lf 14832804051)) (node (lf 136905708437688) (lf 999906878006476868) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1215997190170861574) (lf 1117019164512288870) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1369155862459154472) (lf 9372026945722454507560) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1135030266232471708) (lf 7231970428395444469768) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926889590849)) (node (node (lf 8043492070650799079562) (lf 138549740404776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026805) (lf 963880284305670208) (lf 35738222026805) (lf 35738222026805)) (node (lf 9003074083391570215076) (lf 1071964472849842244) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277117)) (node (node (lf 35736342749209) (lf 139653010145376) (lf 35736342749209) (lf 35736342749209)) (node (lf 8657575969) (lf 1062947927477813256) (lf 8657575969) (lf 8657575969)) (node (lf 132507192058031) (lf 8191237158922709663770) (lf 132507192058031) (lf 132507192058031)) (lf 3391869))) (node (node (node (lf 4630814725) (lf 864793392365174842) (lf 4630814725) (lf 4630814725)) (node (lf 3959808045) (lf 9297933724652820332584) (lf 3959808045) (lf 3959808045)) (node (lf 8120967255) (lf 129754385612908) (lf 8120967255) (lf 8120967255)) (lf 16846119099)) (node (node (lf 14295441555) (lf 95667712540696) (lf 14295441555) (lf 14295441555)) (node (lf 134702859460773) (lf 9371783753541599313964) (lf 134702859460773) (lf 134702859460773)) (node (lf 140202699612319) (lf 8781650052977196253192) (lf 140202699612319) (lf 140202699612319)) (lf 3293449)) (node (node (lf 10537361549) (lf 123156980039726) (lf 10537361549) (lf 10537361549)) (node (lf 33538661785629) (lf 1008923977697722454) (lf 33538661785629) (lf 33538661785629)) (node (lf 7584129065) (lf 8707556835206096961550) (lf 7584129065) (lf 7584129065)) (lf 3293511)) (node (node (lf 123708011454623) (lf 8264898033328603856920) (lf 123708011454623) (lf 123708011454623)) (node (lf 1459221260487139332) (lf 103366106644540) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 925805) (lf 738678308409212960) (lf 925805) (lf 925805)) (lf 13087637548))) (node (node (node (lf 319495) (lf 1135014321366990912) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 8855301938875533361192) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832853203) (lf 5903597689503081414664) (lf 14832853203) (lf 14832853203)) (lf 139104664527037)) (node (node (lf 5838675991) (lf 13423050780) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 8855401020266358947884) (lf 1368215) (lf 1368215)) (node (lf 8657838113) (lf 738675010679635994) (lf 8657838113) (lf 8657838113)) (lf 3178785)) (node (node (lf 8117414157133615939724) (lf 13423345728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103915996946589) (lf 8412724221582542372950) (lf 103915996946589) (lf 103915996946589)) (node (lf 1941613) (lf 7231970431693979353102) (lf 1941613) (lf 1941613)) (lf 3277149)) (node (node (lf 55528357437477) (lf 8486511163792654336024) (lf 55528357437477) (lf 55528357437477)) (node (lf 876635) (lf 12013633664) (lf 876635) (lf 876635)) (node (lf 2056403) (lf 999887086797176864) (lf 2056403) (lf 2056403)) (lf 16644595832))) (node (node (node (lf 110512261111943) (lf 1117009268907638868) (lf 110512261111943) (lf 110512261111943)) (node (lf 104465350049934) (lf 8486466136592473571368) (lf 104465350049934) (lf 104465350049934)) (node (lf 12839492374438441861148) (lf 693629117995892744) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1148555360443678910)) (node (node (lf 10805780617) (lf 136350046027806) (lf 10805780617) (lf 10805780617)) (node (lf 16711688377) (lf 1035937877135769646) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 846766899294863396) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 122606218076311) (lf 16913072252) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341883) (lf 9150621013826612281444) (lf 8523341883) (lf 8523341883)) (node (lf 139104127590573) (lf 6051252716781923729434) (lf 139104127590573) (lf 139104127590573)) (lf 3342701)) (node (node (lf 6641602578041397330052) (lf 7084360458003596869660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1966280) (lf 806234503587856410) (lf 1966280) (lf 1966280)) (node (lf 16980549845) (lf 8707746011679214305340) (lf 16980549845) (lf 16980549845)) (lf 1116999920441557020)))) (node (node (node (node (lf 1335431) (lf 1116999921515298860) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 8412490003615593103390) (lf 1384489) (lf 1384489)) (node (lf 16443482325) (lf 98417297588260) (lf 16443482325) (lf 16443482325)) (node (lf 2056315) (lf 8781650099156684619868) (lf 2056315) (lf 2056315))) (node (node (lf 96217938911367) (lf 1135039056821846128) (lf 96217938911367) (lf 96217938911367)) (node (lf 434227) (lf 900815594528817196) (lf 434227) (lf 434227)) (node (lf 69825498701855) (lf 8781496930589865377800) (lf 69825498701855) (lf 69825498701855)) (lf 70926621089889)) (node (node (lf 1286173) (lf 105564659515436) (lf 1286173) (lf 1286173)) (node (lf 33539064504365) (lf 8855446067257749012544) (lf 33539064504365) (lf 33539064504365)) (node (lf 135255904018658) (lf 1071977666989375580) (lf 135255904018658) (lf 135255904018658)) (lf 3408193)) (node (node (lf 53330676293661) (lf 131956831289446) (lf 53330676293661) (lf 53330676293661)) (node (lf 869299194305118368) (lf 135798813884424) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1144046262788374758) (lf 8191345245313766752282) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 1116999922454822970) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966965354530) (lf 9150368779262130241576) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6510256153) (lf 639588122027474952) (lf 6510256153) (lf 6510256153)) (lf 70926889492573)) (node (node (lf 12147990681) (lf 117657945423896) (lf 12147990681) (lf 12147990681)) (node (lf 93696104730989123072213014) (lf 9150449846254446313516) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1144037465621446814) (lf 1071931486695702536) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3244303)) (node (node (lf 121506572230797) (lf 138550143057966) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187757) (lf 1035953272043389028) (lf 106115557187757) (lf 106115557187757)) (node (lf 1621361844068057128) (lf 7231844330904412749838) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3260747)) (node (node (lf 123708011454617) (lf 7822194189957278826520) (lf 123708011454617) (lf 123708011454617)) (node (lf 954873085387358340) (lf 135804451127388) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16175186156) (lf 8781496943784004911136) (lf 16175186156) (lf 16175186156)) (lf 13087801408))) (node (node (node (lf 10134610055) (lf 125357748936804) (lf 10134610055) (lf 10134610055)) (node (lf 103365704188044) (lf 963880282695057448) (lf 103365704188044) (lf 103365704188044)) (node (lf 16846151899) (lf 8190993954647226564616) (lf 16846151899) (lf 16846151899)) (lf 1139548161054703804)) (node (node (lf 10268893319) (lf 138548935098396) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 9298167914032467279916) (lf 1515577) (lf 1515577)) (node (lf 15101304993) (lf 999883789067599898) (lf 15101304993) (lf 15101304993)) (lf 3178789)) (node (node (lf 52229017165839) (lf 125357211287616) (lf 52229017165839) (lf 52229017165839)) (node (lf 7084401006900703232156) (lf 9150621006130030886998) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13429788193594314407980) (lf 846754803861651470) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3211615)) (node (node (lf 95119098552483) (lf 6862900449926877265948) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925339) (lf 806232303759261710) (lf 1925339) (lf 1925339)) (node (lf 1728691) (lf 8117414159328276348964) (lf 1728691) (lf 1728691)) (lf 711652313336627224))) (node (node (node (lf 900803497552822404) (lf 1117010368419266646) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176664227982) (lf 8855446054063609479208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103322218715) (lf 8117288043145546956808) (lf 139103322218715) (lf 139103322218715)) (lf 70927023841401)) (node (node (lf 828750302635278472) (lf 95668786282536) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9150449853405299277976) (lf 9150593962542034059310) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930162274341) (lf 1062939681409040420) (lf 59930162274341) (lf 59930162274341)) (lf 3391797)) (node (node (lf 122606218043535) (lf 125358553464916) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 9372063014101892137072) (lf 12953575583) (lf 12953575583)) (node (lf 1135037413930598572) (lf 8707583863400931000346) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3285391)) (node (node (lf 8412526040113556504708) (lf 9298023790048298139676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12470404365078758055954) (lf 806234503990509600) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16443416757) (lf 8707854098070271393852) (lf 16443416757) (lf 16443416757)) (lf 1080971123556745246))))) (node (node (node (node (node (lf 286725) (lf 864783496760524840) (lf 286725) (lf 286725)) (node (lf 6912598055) (lf 9150666010240467468316) (lf 6912598055) (lf 6912598055)) (node (lf 14430134419) (lf 1112510064977739808) (lf 14430134419) (lf 14430134419)) (node (lf 2040055) (lf 1062952874743267388) (lf 2040055) (lf 2040055))) (node (node (lf 1171595) (lf 1117015862219309152) (lf 1171595) (lf 1171595)) (node (lf 7583834159) (lf 8855464068462118993960) (lf 7583834159) (lf 7583834159)) (node (lf 123709890928797) (lf 6936714436824497684488) (lf 123709890928797) (lf 123709890928797)) (lf 70927023808609)) (node (node (lf 10404369013426501156891) (lf 116559507521576) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 138001394393243) (lf 9298185932829023305780) (lf 138001394393243) (lf 138001394393243)) (node (lf 134706081079461) (lf 999902480765272124) (lf 134706081079461) (lf 134706081079461)) (lf 3506487)) (node (node (lf 8191210140627843104910) (lf 123159664394326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 135799082385416) (lf 12819226783) (lf 12819226783)) (node (lf 110621361578709332567834702) (lf 8781388854094412939290) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3506547))) (node (node (node (lf 1335443) (lf 1116999921649516590) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 8412670147600688250910) (lf 92919941079177) (lf 92919941079177)) (node (lf 135254830145746) (lf 107764153057348) (lf 135254830145746) (lf 135254830145746)) (node (lf 16980599019) (lf 8781713150650979549278) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237139) (lf 1144050654123114616) (lf 1237139) (lf 1237139)) (node (lf 1466531) (lf 9297969755648862617644) (lf 1466531) (lf 1466531)) (node (lf 123710025195735) (lf 8781532959386884407304) (lf 123710025195735) (lf 123710025195735)) (lf 3318163)) (node (node (lf 1279055281669775386) (lf 125355869110316) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 68723570860061) (lf 9298185939426093072448) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584145509) (lf 1071986463082397804) (lf 7584145509) (lf 7584145509)) (lf 3260741)) (node (node (lf 10625756967207516225560) (lf 138555109113976) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1614019) (lf 98416626597914) (lf 1614019) (lf 1614019)) (node (lf 7584211053) (lf 8781713113267584204826) (lf 7584211053) (lf 7584211053)) (lf 10470121500))) (node (node (node (lf 1613957) (lf 1008913531800387648) (lf 1613957) (lf 1613957)) (node (lf 4094009381) (lf 8855274917277769089064) (lf 4094009381) (lf 4094009381)) (node (lf 1549304248956272664) (lf 882782501905924104) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 114852675792889672658419772)) (node (node (lf 14295670941) (lf 136349643374616) (lf 14295670941) (lf 14295670941)) (node (lf 2023609) (lf 1144024268058640428) (lf 2023609) (lf 2023609)) (node (lf 53332690051105) (lf 882783601685987342) (lf 53332690051105) (lf 53332690051105)) (lf 3195163)) (node (node (lf 103914654638221) (lf 138550545711156) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021037) (lf 9150548947436481200212) (lf 139100906021037) (lf 139100906021037)) (node (lf 909419) (lf 720654014295048206) (lf 909419) (lf 909419)) (lf 3211609)) (node (node (lf 1008911880453062808) (lf 8265006119719660945432) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 179226167328774) (lf 129751768293484) (lf 179226167328774) (lf 179226167328774)) (node (lf 2007251) (lf 8781532972581023940640) (lf 2007251) (lf 2007251)) (lf 15033983072))) (node (node (node (lf 1188963496369373188) (lf 138551888470140) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1433647) (lf 1117002670025932840) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 6051225685288554807304) (lf 1810525) (lf 1810525)) (lf 70927023726687)) (node (node (lf 14429708439) (lf 105563719991326) (lf 14429708439) (lf 14429708439)) (node (lf 8120639513) (lf 9298239971626505338924) (lf 8120639513) (lf 8120639513)) (node (lf 15504023779) (lf 846764700271607840) (lf 15504023779) (lf 15504023779)) (lf 3162411)) (node (node (lf 105014166282395) (lf 139650862661696) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808193998979228) (lf 9150666047623862812768) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 132507057873069) (lf 882783600880680974) (lf 132507057873069) (lf 132507057873069)) (lf 3514795)) (node (node (lf 125906229436579) (lf 6641602571436743295004) (lf 125906229436579) (lf 125906229436579)) (node (lf 909391) (lf 999897533097164814) (lf 909391) (lf 909391)) (node (lf 8389566549) (lf 882795695508586532) (lf 8389566549) (lf 8389566549)) (lf 1026927927625547800)))) (node (node (node (node (lf 1106053) (lf 1080971124227833896) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 8855193846986918133790) (lf 15503532199) (lf 15503532199)) (node (lf 6241820741) (lf 98417029152800) (lf 6241820741) (lf 6241820741)) (node (lf 2039929) (lf 8781641078763290329156) (lf 2039929) (lf 2039929))) (node (node (lf 94567463469188) (lf 1080989267981631588) (lf 94567463469188) (lf 94567463469188)) (node (lf 7583834153) (lf 9150620980841263448104) (lf 7583834153) (lf 7583834153)) (node (lf 1008927827197329564) (lf 8707601867903835865096) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023611969)) (node (node (lf 102815008792731) (lf 126455112319016) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126003273486450842) (lf 9298023806540972556346) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1099008066820260004) (lf 990899679557025860) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440955)) (node (node (lf 18144022470681) (lf 139652339056726) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362575905) (lf 1112477078017802248) (lf 4362575905) (lf 4362575905)) (node (lf 140203907735787) (lf 8781496940485470027802) (lf 140203907735787) (lf 140203907735787)) (lf 3187075))) (node (node (node (lf 1089541) (lf 963877534721294388) (lf 1089541) (lf 1089541)) (node (lf 92919873962120) (lf 8264916056523206393896) (lf 92919873962120) (lf 92919873962120)) (node (lf 6510272597) (lf 135804585246814) (lf 6510272597) (lf 6510272597)) (lf 17114816731)) (node (node (lf 14161240211) (lf 86871619387416) (lf 14161240211) (lf 14161240211)) (node (lf 12685090997) (lf 8855274919476792344620) (lf 12685090997) (lf 12685090997)) (node (lf 123710025162911) (lf 8781641045777941495816) (lf 123710025162911) (lf 123710025162911)) (lf 3211529)) (node (node (lf 88521223397517) (lf 138550008840236) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221912093) (lf 9372026958916594040896) (lf 35738221912093) (lf 35738221912093)) (node (lf 7584145449) (lf 6051225688587089690638) (lf 7584145449) (lf 7584145449)) (lf 3211591)) (node (node (lf 123705863954589) (lf 8264843990133075312664) (lf 123705863954589) (lf 123705863954589)) (node (lf 178127595274309) (lf 135800424595488) (lf 178127595274309) (lf 178127595274309)) (node (lf 925807) (lf 8117306070738196004896) (lf 925807) (lf 925807)) (lf 11275427880))) (node (node (node (lf 73735) (lf 1116998270033264704) (lf 73735) (lf 73735)) (node (lf 7315234853) (lf 7822284270745919422504) (lf 7315234853) (lf 7315234853)) (node (lf 6241869851) (lf 1071933686255829000) (lf 6241869851) (lf 6241869851)) (lf 139105067180221)) (node (node (lf 954862087250788484) (lf 94568469331996) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1564839) (lf 9298113870836938735660) (lf 1564839) (lf 1564839)) (node (lf 8657838173) (lf 1071934786035892238) (lf 8657838173) (lf 8657838173)) (lf 3375389)) (node (node (lf 14832345229) (lf 131953878499386) (lf 14832345229) (lf 14832345229)) (node (lf 106115557073053) (lf 9298185950421209350228) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040943843) (lf 8191093037137563779086) (lf 16040943843) (lf 16040943843)) (lf 3178845)) (node (node (lf 15235080355) (lf 9150539907251877609496) (lf 15235080355) (lf 15235080355)) (node (lf 13490487432) (lf 130851279921262) (lf 13490487432) (lf 13490487432)) (node (lf 2023635) (lf 8781641058972081029152) (lf 2023635) (lf 2023635)) (lf 16107266160))) (node (node (node (lf 1188972293469052932) (lf 1026937276360065108) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7449468943) (lf 8855392010868080934952) (lf 7449468943) (lf 7449468943)) (node (lf 68725718556701) (lf 8191047997842755108872) (lf 68725718556701) (lf 68725718556701)) (lf 140204578824383)) (node (node (lf 10805780631) (lf 123155906297886) (lf 10805780631) (lf 10805780631)) (node (lf 16711622837) (lf 7084387489496965791790) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 1062937482385784864) (lf 15504007331) (lf 15504007331)) (lf 3326251)) (node (node (lf 105014166282383) (lf 15302459492) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592287) (lf 9372063005305799114848) (lf 4362592287) (lf 4362592287)) (node (lf 139104396091621) (lf 990869991937769486) (lf 139104396091621) (lf 139104396091621)) (lf 3244397)) (node (node (lf 125905424130181) (lf 8264916049926136627228) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449731087) (lf 98415821193230) (lf 7449731087) (lf 7449731087)) (node (lf 16712114389) (lf 999889285820432420) (lf 16712114389) (lf 16712114389)) (lf 954848892238331932)))) (node (node (node (node (lf 1597573) (lf 1026927928967725100) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 7822194193255813709854) (lf 15503581351) (lf 15503581351)) (node (lf 14295916741) (lf 990890335318802468) (lf 14295916741) (lf 14295916741)) (node (lf 136905708437688) (lf 1062957272789778500) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1216014782356905990) (lf 1135033563021803622) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1369155863667130412) (lf 9298275998224501112872) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1826911) (lf 8117414143935113560072) (lf 1826911) (lf 1826911)) (lf 70926889525345)) (node (node (lf 8043618172539944263818) (lf 139649252048936) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738222026797) (lf 1117002671636545600) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099008066820014244) (lf 107761535811652) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3309885)) (node (node (lf 53328528793625) (lf 126459138850916) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268288241696) (lf 1071955126732570632) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140203907735727) (lf 8707745992987516633114) (lf 140203907735727) (lf 140203907735727)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 109964250529850) (lf 9463472261) (lf 9463472261)) (node (lf 1342104577880981538) (lf 9371720700947792756776) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6510272537) (lf 135805524770924) (lf 6510272537) (lf 6510272537)) (lf 9372081034554964132026)) (node (node (lf 12147990675) (lf 105563317338136) (lf 12147990675) (lf 12147990675)) (node (lf 16443220149) (lf 7896071249239915102252) (lf 16443220149) (lf 16443220149)) (node (lf 1144037465621479638) (lf 999873892657643528) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3326217)) (node (node (lf 12684861595) (lf 125356003328046) (lf 12684861595) (lf 12684861595)) (node (lf 68723570810925) (lf 1035945575461994582) (lf 68723570810925) (lf 68723570810925)) (node (lf 8120999977) (lf 8781343811501069385742) (lf 8120999977) (lf 8120999977)) (lf 3342663)) (node (node (lf 106113677893785) (lf 8855193843688383250456) (lf 106113677893785) (lf 106113677893785)) (node (lf 125908377215173) (lf 107764153155652) (lf 125908377215173) (lf 125908377215173)) (node (lf 8657969261) (lf 7231970441589584003104) (lf 8657969261) (lf 8657969261)) (lf 13087703092))) (node (node (node (lf 9597689991) (lf 1144019867797536832) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 9150449844055423057960) (lf 130304812884133) (lf 130304812884133)) (node (lf 16846135515) (lf 6051171642093026263048) (lf 16846135515) (lf 16846135515)) (lf 139104664395965)) (node (node (lf 5838725143) (lf 116558702215196) (lf 5838725143) (lf 5838725143)) (node (lf 2023591) (lf 9150548925446248644652) (lf 2023591) (lf 2023591)) (node (lf 15101321437) (lf 846761401736724506) (lf 15101321437) (lf 15101321437)) (lf 3211553)) (node (node (lf 1302559) (lf 116561118134336) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 8855446079352376918102) (lf 139100905971885) (lf 139100905971885)) (node (lf 68726792429613) (lf 8117414147233648443406) (lf 68726792429613) (lf 68726792429613)) (lf 3293533)) (node (node (lf 55528894308389) (lf 8855446045267516456984) (lf 55528894308389) (lf 55528894308389)) (node (lf 181426532859982) (lf 9396289655) (lf 181426532859982) (lf 181426532859982)) (node (lf 2056371) (lf 8781713116566119088160) (lf 2056371) (lf 2056371)) (lf 16913031292))) (node (node (node (lf 110511187370117) (lf 1026938375871692886) (lf 110511187370117) (lf 110511187370117)) (node (lf 130854635823270) (lf 8855401018067335692328) (lf 130854635823270) (lf 130854635823270)) (node (lf 12839492372788973043740) (lf 6051252706886319079432) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1148555360443547838)) (node (node (lf 12416458905) (lf 138549069316126) (lf 12416458905) (lf 12416458905)) (node (lf 12416524441) (lf 1117002670428586030) (lf 12416524441) (lf 12416524441)) (node (lf 7315693637) (lf 882795696313892900) (lf 7315693637) (lf 7315693637)) (lf 3309873)) (node (node (lf 105014032031887) (lf 17047289982) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 9150666049822886068324) (lf 8523341855) (lf 8523341855)) (node (lf 1135039063399416036) (lf 6936696432321592819738) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162479)) (node (node (lf 8412526040113757855906) (lf 7084387479601361141788) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1966304) (lf 999897533902471194) (lf 1966304) (lf 1966304)) (node (lf 16980549813) (lf 8781532987974186729532) (lf 16980549813) (lf 16980549813)) (lf 1135014318951071772)))) (node (node (node (node (lf 1597575) (lf 864786795295408174) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 8855211861385427648542) (lf 2751766537) (lf 2751766537)) (node (lf 16443416773) (lf 103366106546236) (lf 16443416773) (lf 16443416773)) (node (lf 8523849851) (lf 999920072146010204) (lf 8523849851) (lf 8523849851))) (node (node (lf 86871016292486) (lf 1135039060579942512) (lf 86871016292486) (lf 86871016292486)) (node (lf 483379) (lf 8855220876281263800364) (lf 483379) (lf 483379)) (node (lf 69825364418591) (lf 846751505326768136) (lf 69825364418591) (lf 69825364418591)) (lf 70926621089857)) (node (node (lf 33537319477275) (lf 13423181868) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504349) (lf 9150593972437638709312) (lf 33539064504349) (lf 33539064504349)) (node (lf 1108016365720846502) (lf 120955675344988) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3547567)) (node (node (lf 53330676293657) (lf 136354877866086) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115624304824) (lf 78074721230862) (lf 106115624304824) (lf 106115624304824)) (node (lf 1080995317913796782) (lf 8781641055673546145818) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3408255))) (node (node (node (lf 1155205) (lf 1135009370007896122) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 9297942731852075089960) (lf 1417261) (lf 1417261)) (node (lf 8120868889) (lf 693631317556019208) (lf 8120868889) (lf 8120868889)) (lf 70926889492541)) (node (node (lf 14295474329) (lf 123155503644696) (lf 14295474329) (lf 14295474329)) (node (lf 1515699) (lf 9298023798844391161900) (lf 1515699) (lf 1515699)) (node (lf 1144036915530088606) (lf 693632417336082446) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3260687)) (node (node (lf 121508719730843) (lf 139649654702126) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 1117018065336205412) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925227) (lf 8117288046444081840142) (lf 1925227) (lf 1925227)) (lf 3342667)) (node (node (lf 864779649745649816) (lf 7895981166252251250712) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1026930679425286276) (lf 122057804316766) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 111830139851395718072385586) (lf 846764699466301472) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1638595))) (node (node (node (lf 11208351879) (lf 126457260564582) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961380) (lf 1008916278968844328) (lf 129754989961380) (lf 129754989961380)) (node (lf 14967070875) (lf 8707502788712033533960) (lf 14967070875) (lf 14967070875)) (lf 1139548161054572732)) (node (node (lf 14429659287) (lf 139648446742556) (lf 14429659287) (lf 14429659287)) (node (lf 4362543157) (lf 9371954890327439704108) (lf 4362543157) (lf 4362543157)) (node (lf 123709958095008) (lf 1062934183850901530) (lf 123709958095008) (lf 123709958095008)) (lf 3195173)) (node (node (lf 52228882915343) (lf 126456722931776) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 9150666042126304673878) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13429788191944845590572) (lf 8117450176030667472910) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244383)) (node (node (lf 99517145063587) (lf 8412426952121298173980) (lf 99517145063587) (lf 99517145063587)) (node (lf 1794187) (lf 806234502782550030) (lf 1794187) (lf 1794187)) (node (lf 9224480056518695862450) (lf 8191201135623248773156) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 864774700667502616))) (node (node (node (lf 900812293645844612) (lf 1135024766928781398) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3154485289) (lf 9150593959243499175976) (lf 3154485289) (lf 3154485289)) (node (lf 123709890977949) (lf 8191075019440519381000) (lf 123709890977949) (lf 123709890977949)) (lf 70927023841393)) (node (node (lf 1269787) (lf 98967321215016) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 8855473078959908634670) (lf 1531963) (lf 1531963)) (node (lf 130307497681093) (lf 1071946880663797796) (lf 130307497681093) (lf 130307497681093)) (lf 3522869)) (node (node (lf 122608365592719) (lf 131955623329876) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 9372081028500401651824) (lf 17114341567) (lf 17114341567)) (node (lf 1135039063399366828) (lf 8781370839695903424538) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3309935)) (node (node (lf 8412526040113757855876) (lf 9371810766343270563868) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14430150867) (lf 1112492472791433248) (lf 14430150867) (lf 14430150867)) (node (lf 991351) (lf 8781641074365243818044) (lf 991351) (lf 991351)) (lf 1116999920575774750))))) (node (node (node (node (node (lf 155655) (lf 109964250382376) (lf 155655) (lf 155655)) (node (lf 11342766243) (lf 9298239962830412316700) (lf 11342766243) (lf 11342766243)) (node (lf 14698569875) (lf 1112518861070893088) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 1071960073998024764) (lf 2089207) (lf 2089207))) (node (node (lf 1269899) (lf 1117015865977405536) (lf 1269899) (lf 1269899)) (node (lf 4362444841) (lf 9150611973642008690728) (lf 4362444841) (lf 4362444841)) (node (lf 139103322218653) (lf 7231862342004387381256) (lf 139103322218653) (lf 139103322218653)) (lf 70927023808577)) (node (node (lf 10404369013426366930962) (lf 117659019165736) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 855787295844221082) (lf 900825491073138746) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 130307497435301) (lf 1062952875548573756) (lf 130307497435301) (lf 130307497435301)) (lf 3522871)) (node (node (lf 8191210140627843072142) (lf 126458199326806) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 806222407751811080) (lf 17114325167) (lf 17114325167)) (node (lf 110620845065368920025317422) (lf 738675009874329626) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539315))) (node (node (node (lf 1597587) (lf 1135002772938129454) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 6862963506918730334248) (lf 101716168319113) (lf 101716168319113)) (node (lf 1108007568553951382) (lf 135802840416324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 1062971566440939614) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269907) (lf 1144050657881211000) (lf 1269907) (lf 1269907)) (node (lf 1466515) (lf 7084387488397454164012) (lf 1466515) (lf 1466515)) (node (lf 140202833862875) (lf 882780302345797640) (lf 140202833862875) (lf 140202833862875)) (lf 3547567)) (node (node (lf 10478164998020239958042) (lf 126455380754476) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738221977645) (lf 9150620994035402981440) (lf 35738221977645) (lf 35738221977645)) (node (lf 8121016421) (lf 129751768367212) (lf 8121016421) (lf 8121016421)) (lf 3293509)) (node (node (lf 10625756967207516209176) (lf 139654620758136) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1728707) (lf 87970325880864) (lf 1728707) (lf 1728707)) (node (lf 70926084202605) (lf 1062934183045595162) (lf 70926084202605) (lf 70926084202605)) (lf 13087506460))) (node (node (node (lf 13221798021) (lf 1035935129564659776) (lf 13221798021) (lf 13221798021)) (node (lf 7315234853) (lf 9297996775047603634216) (lf 7315234853) (lf 7315234853)) (node (lf 1549304248956256280) (lf 990868892963012616) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 114852675792889672658288700)) (node (node (lf 810733705035399300) (lf 138548666662936) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1564851) (lf 7896161321232462676012) (lf 1564851) (lf 1564851)) (node (lf 8657838175) (lf 990869992743075854) (lf 8657838175) (lf 8657838175)) (lf 3277083)) (node (node (lf 121506840682637) (lf 105565599039546) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557138605) (lf 8412724220483030745172) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040960235) (lf 6936714440123032567822) (lf 16040960235) (lf 16040960235)) (lf 3227993)) (node (node (lf 303139) (lf 1035937875659374616) (lf 303139) (lf 303139)) (node (lf 179227241070598) (lf 135805524869228) (lf 179227241070598) (lf 179227241070598)) (node (lf 2007219) (lf 882793496485330976) (lf 2007219) (lf 2007219)) (lf 15301959780))) (node (node (node (lf 1188972292462395396) (lf 139651400097918) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 385039) (lf 1135017068535447592) (lf 385039) (lf 385039)) (node (lf 68725987057749) (lf 6936669400828223897608) (lf 68725987057749) (lf 68725987057749)) (lf 115457138711704186634747966)) (node (node (lf 14429642887) (lf 13423067166) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 9372026947921477763116) (lf 12953526453) (lf 12953526453)) (node (lf 15772459235) (lf 882793497290637344) (lf 15772459235) (lf 15772459235)) (lf 3195179)) (node (node (lf 122606352326811) (lf 14228717652) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564735) (lf 9298240000213807661152) (lf 1564735) (lf 1564735)) (node (lf 139104127639781) (lf 8191345238716696985614) (lf 139104127639781) (lf 139104127639781)) (lf 3309929)) (node (node (lf 99517413531813) (lf 6862963500321660567580) (lf 99517413531813) (lf 99517413531813)) (node (lf 647183) (lf 1062947927880466446) (lf 647183) (lf 647183)) (node (lf 8389566517) (lf 8707854084876131860516) (lf 8389566517) (lf 8389566517)) (lf 1035935126880305176)))) (node (node (node (node (lf 1138821) (lf 783720902490964012) (lf 1138821) (lf 1138821)) (node (lf 11745419427) (lf 6420241643651337650206) (lf 11745419427) (lf 11745419427)) (node (lf 12544308438262509879364) (lf 135800424497184) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1056889) (lf 990899678751719492) (lf 1056889) (lf 1056889))) (node (node (lf 94568470126730) (lf 1117018065000661092) (lf 94568470126730) (lf 94568470126730)) (node (lf 1369129474180087848) (lf 9371981909726180720680) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1135030266232520860) (lf 8781388844198808289288) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70926889590897)) (node (node (lf 120407194837147) (lf 131952670539816) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004372998078618) (lf 8412670162993851039802) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1062975421309026468) (lf 999906878811783236) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3522875)) (node (node (lf 35736342749213) (lf 136354475212896) (lf 35736342749213) (lf 35736342749213)) (node (lf 8657575997) (lf 806234502379896840) (lf 8657575997) (lf 8657575997)) (node (lf 132507192090799) (lf 846761400931418138) (lf 132507192090799) (lf 132507192090799)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 1080971125033140276) (lf 2483101701) (lf 2483101701)) (node (lf 101166412513416) (lf 8855211866882985787432) (lf 101166412513416) (lf 101166412513416)) (node (lf 8120885333) (lf 1071986465699643500) (lf 8120885333) (lf 8120885333)) (lf 17114816699)) (node (node (lf 10537345171) (lf 92369177608216) (lf 10537345171) (lf 10537345171)) (node (lf 12416622757) (lf 9150422824656682041388) (lf 12416622757) (lf 12416622757)) (node (lf 140202833862815) (lf 990866693402886152) (lf 140202833862815) (lf 140202833862815)) (lf 3227913)) (node (node (lf 103914654638235) (lf 139649520484396) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311917) (lf 9298276011418640646208) (lf 68723839311917) (lf 68723839311917)) (node (lf 8121016361) (lf 7231817309306648477710) (lf 8121016361) (lf 8121016361)) (lf 3227975)) (node (node (lf 106113677910169) (lf 7822176175558769311768) (lf 106113677910169) (lf 106113677910169)) (node (lf 178126521409540) (lf 98417297686564) (lf 178126521409540) (lf 178126521409540)) (node (lf 8657969263) (lf 8707601881097975398432) (lf 8657969263) (lf 8657969263)) (lf 13087604776))) (node (node (node (lf 122887) (lf 1116999922857476160) (lf 122887) (lf 122887)) (node (lf 7315365933) (lf 7896071247040891846696) (lf 7315365933) (lf 7315365933)) (node (lf 6376087579) (lf 76974941798408) (lf 6376087579) (lf 6376087579)) (lf 139105067049149)) (node (node (lf 954862087519223940) (lf 95667980976156) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1564823) (lf 9371900847131911159852) (lf 1564823) (lf 1564823)) (node (lf 6510321697) (lf 78074721861646) (lf 6510321697) (lf 6510321697)) (lf 3490077)) (node (node (lf 14832607389) (lf 136351925076026) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472877) (lf 9150666041026793046100) (lf 139101174472877) (lf 139101174472877)) (node (lf 16846282987) (lf 8707601871202370748430) (lf 16846282987) (lf 16846282987)) (lf 3195229)) (node (node (lf 1017911383462019235) (lf 8265105198911463276568) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 745551) (lf 135805659086958) (lf 745551) (lf 745551)) (node (lf 2023603) (lf 990879887542419488) (lf 2023603) (lf 2023603)) (lf 16107724912))) (node (node (node (lf 92919001325703) (lf 1035944475614822484) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384938639) (lf 9150539916047970631720) (lf 131403384938639) (lf 131403384938639)) (node (lf 12839492374438441861204) (lf 8707556831907562078216) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 140203773386943)) (node (node (lf 10268893321) (lf 125354929586206) (lf 10268893321) (lf 10268893321)) (node (lf 12953526441) (lf 963880283097710638) (lf 12953526441) (lf 12953526441)) (node (lf 15772442787) (lf 1071944681640542240) (lf 15772442787) (lf 15772442787)) (lf 3178801)) (node (node (lf 122606352326799) (lf 15436677222) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523358271) (lf 9372081019704308629600) (lf 8523358271) (lf 8523358271)) (node (lf 132507057823917) (lf 8781650056275731136526) (lf 132507057823917) (lf 132507057823917)) (lf 3260781)) (node (node (lf 125906229502117) (lf 9297933718055750565916) (lf 125906229502117) (lf 125906229502117)) (node (lf 16175079625) (lf 806232304564568090) (lf 16175079625) (lf 16175079625)) (node (lf 16712114357) (lf 8117450201319434911804) (lf 16712114357) (lf 16712114357)) (lf 963856091493089308)))) (node (node (node (node (lf 1138823) (lf 1035935128222482476) (lf 1138823) (lf 1138823)) (node (lf 15503515783) (lf 7895981169550786134046) (lf 15503515783) (lf 15503515783)) (node (lf 134705007206597) (lf 1062947929356861476) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905708437688) (lf 1071964472044535876) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1216014783430647814) (lf 1117024658312331376) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1369155863667130408) (lf 9372062974519473537064) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 69825498701911) (lf 8191201120230085984264) (lf 69825498701911) (lf 69825498701911)) (lf 70926889525313)) (node (node (lf 8043618171440365453450) (lf 95669054717996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 1135017070146060352) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 999920072951316572) (lf 1892455) (lf 1892455)) (lf 3326269)) (node (node (lf 53330676293663) (lf 131956697071716) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691421857) (lf 1112519958971924488) (lf 106115691421857) (lf 106115691421857)) (node (lf 140203773485231) (lf 8781532969282489057306) (lf 140203773485231) (lf 140203773485231)) (lf 3539325))) (node (node (node (lf 1122437) (lf 1080966174479351866) (lf 1122437) (lf 1122437)) (node (lf 1342130966160048162) (lf 8264925063722461151272) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8120885273) (lf 130853897240686) (lf 8120885273) (lf 8120885273)) (lf 2072701)) (node (node (lf 14295474323) (lf 13423018008) (lf 14295474323) (lf 14295474323)) (node (lf 16443154597) (lf 8412580083304722071596) (lf 16443154597) (lf 16443154597)) (node (lf 1008928926708973726) (lf 8781713103371979554824) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3162383)) (node (node (lf 14832345243) (lf 126455514972206) (lf 14832345243) (lf 14832345243)) (node (lf 95509714830349899919622172) (lf 1117010368754810966) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8121098281) (lf 6051252710184853962766) (lf 8121098281) (lf 8121098281)) (lf 3162443)) (node (node (lf 123705863938201) (lf 6420241640352802766872) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111478853765) (lf 135802840514628) (lf 117111478853765) (lf 117111478853765)) (node (lf 1056881) (lf 8117414157129253093408) (lf 1056881) (lf 1056881)) (lf 13087752250))) (node (node (node (lf 10134560903) (lf 116561655914580) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 9298023796645367906344) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832853147) (lf 7231763262812585050120) (lf 14832853147) (lf 14832853147)) (lf 139104127525053)) (node (node (lf 10268893331) (lf 123155772080156) (lf 10268893331) (lf 10268893331)) (node (lf 2023575) (lf 9371909854331165917228) (lf 2023575) (lf 2023575)) (node (lf 123710025212065) (lf 882790198755754010) (lf 123710025212065) (lf 123710025212065)) (lf 3277089)) (node (node (lf 18144022454287) (lf 117660629778496) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971869) (lf 9150593984532266614870) (lf 139100905971869) (lf 139100905971869)) (node (lf 13429788193594314408036) (lf 8707709957593427836942) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342685)) (node (node (lf 88253503491431971867082756) (lf 9150593950447406153752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1794243) (lf 16577036416) (lf 1794243) (lf 1794243)) (node (lf 1859795) (lf 1062937481580478496) (lf 1859795) (lf 1859795)) (lf 17047249022))) (node (node (node (lf 110512261243017) (lf 1035945575126450262) (lf 110512261243017) (lf 110512261243017)) (node (lf 130853629116558) (lf 9150548923247225389096) (lf 130853629116558) (lf 130853629116558)) (node (lf 12839492374438441811996) (lf 6936696422425988169736) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1148553160883421374)) (node (node (lf 12416393353) (lf 139648580960286) (lf 12416393353) (lf 12416393353)) (node (lf 16711622825) (lf 8855392014166615818286) (lf 16711622825) (lf 16711622825)) (node (lf 7315693605) (lf 990882087370981412) (lf 7315693605) (lf 7315693605)) (lf 3326257)) (node (node (lf 122606218076303) (lf 117661971955796) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 9150666050922397696102) (lf 12953575611) (lf 12953575611)) (node (lf 1080994218402152620) (lf 7231844337501482516506) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3211631)) (node (node (lf 8412490009117514285188) (lf 8265006121918684200988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16107962568) (lf 1112511164086730778) (lf 16107962568) (lf 16107962568)) (node (lf 16443547861) (lf 882808889648119868) (lf 16443547861) (lf 16443547861)) (lf 864777999202385950)))) (node (node (node (node (lf 1204363) (lf 878307492130979886) (lf 1204363) (lf 1204363)) (node (lf 335909) (lf 9150359766565317345310) (lf 335909) (lf 335909)) (node (lf 1098999269653364932) (lf 135802303545404) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389615675) (lf 8781713149551467921500) (lf 8389615675) (lf 8389615675))) (node (node (lf 95667109314694) (lf 1144046259834699888) (lf 95667109314694) (lf 95667109314694)) (node (lf 417827) (lf 9150368781461153497132) (lf 417827) (lf 417827)) (node (lf 105785658228184424664186958) (lf 8117450172732132589576) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926620958785)) (node (node (lf 51129505521691) (lf 116559775957036) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860085) (lf 9298167925027583557696) (lf 68723570860085) (lf 68723570860085)) (node (lf 135255434215590) (lf 1062971567246245982) (lf 135255434215590) (lf 135255434215590)) (lf 3178821)) (node (node (lf 10625612834976808796184) (lf 136355548954736) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115624304800) (lf 98415821291534) (lf 106115624304800) (lf 106115624304800)) (node (lf 1144046262788374702) (lf 990876589007536154) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3211649))) (node (node (node (lf 11074117765) (lf 109964250579008) (lf 11074117765) (lf 11074117765)) (node (lf 368677) (lf 9371729708147047514152) (lf 368677) (lf 368677)) (node (lf 8120967193) (lf 720652915320291336) (lf 8120967193) (lf 8120967193)) (lf 70926889361469)) (node (node (lf 12147957893) (lf 125354526933016) (lf 12147957893) (lf 12147957893)) (node (lf 1564857) (lf 963880282963492908) (lf 1564857) (lf 1564857)) (node (lf 1843297) (lf 720654015100354574) (lf 1843297) (lf 1843297)) (lf 3293455)) (node (node (lf 10805813389) (lf 102266661453876) (lf 10805813389) (lf 10805813389)) (node (lf 103916399665325) (lf 1117019164847833190) (lf 103916399665325) (lf 103916399665325)) (node (lf 7449976939) (lf 8191075022739054264334) (lf 7449976939) (lf 7449976939)) (lf 3162451)) (node (node (lf 1008894837821505688) (lf 9150359763266782461976) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8412670170696942895236) (lf 135804585345118) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023669) (lf 8117450185926272122912) (lf 2023669) (lf 2023669)) (lf 14228676692))) (node (node (node (lf 747680011046158471) (lf 131954818703472) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 129753983254668) (lf 1026930677478359080) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698569883) (lf 8781289765007005958152) (lf 14698569883) (lf 14698569883)) (lf 1139548160517701820)) (node (node (lf 10671546515) (lf 92369580261406) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 9298185928430976794668) (lf 4362543145) (lf 4362543145)) (node (lf 1859683) (lf 1071941383105658906) (lf 1859683) (lf 1859683)) (lf 3227941)) (node (node (lf 86441664369572614550765582) (lf 131954281152576) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9298023808194401697948) (lf 9150612004428334268512) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429788193594314358828) (lf 8191237152325639897102) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3277151)) (node (node (lf 125905424130211) (lf 8264898035527627112476) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925259) (lf 846775145766289422) (lf 1925259) (lf 1925259)) (node (lf 2007157) (lf 8781496945983028166692) (lf 2007157) (lf 2007157)) (lf 109964250251288))) (node (node (node (lf 900812294652502150) (lf 1026943873429831776) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4362461229) (lf 9298167911833444024360) (lf 4362461229) (lf 4362461229)) (node (lf 139103053766869) (lf 8707583853505326350344) (lf 139103053766869) (lf 139103053766869)) (lf 70927023841377)) (node (node (lf 32437673631771) (lf 102265856147496) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124059) (lf 7084387492795500675124) (lf 4094124059) (lf 4094124059)) (node (lf 130307497681061) (lf 90169349767204) (lf 130307497681061) (lf 130307497681061)) (lf 3359031)) (node (node (lf 7010483411371519295630) (lf 136353669906516) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 76974941167624) (lf 12819325103) (lf 12819325103)) (node (lf 1957999) (lf 720660611364814874) (lf 1957999) (lf 1957999)) (lf 3342703)) (node (node (lf 1368103) (lf 8412670146501176623132) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 882803943993278496) (lf 14698586323) (lf 14698586323)) (node (lf 1040503) (lf 990895280705208380) (lf 1040503) (lf 1040503)) (lf 774711504212951080))))))
set_option maxRecDepth 524288 in
private def p26185 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13cc2ac4f698ef61ac27b3c3a507813d9626784709ec7257c1f789529ec3088c7afc0eb00d53d7600e83e08d5f1bcc036c7890d5e01ae036800100d53d6e167839a9d0b020c7424f5985323d5e35787890de53d461d28f5109153d5620b84111e893d4e1d28f529d1703647454f53808a0f027a8c41708223d1a7a7c4b50c1603942144f4d841209d27a5c7210da90c2615183088d871b0c3c686d293b70bfc4ed4f4980aa39d277dc4511df51b6638c86d89e8f3d141f04ee58c163b927a2c54f0a9a17727a1c38d03453d060fc82af05b13cfe13380929e7b090c2ad4eb788a23adc25c4f3b899a11ba79cc14309193cde26d83f09e6b163c1f04e9989ae3a62799c62906113cc61d485dc9e5f132407581a69e5b099c14a4f2b85e20e6a794c4c308e53c9e73587689e4b03cc03d4f23874a0f2c4524f218ede0cdc389c77b0e253c7e17f83369e3b1dec36b46e58dca1e343774f1b8f1e1d3a78cc60b08513c5e73284729e2b114425c4f138be6196a784c0831e113c4609184729e1f021c786c0a70cc13c2e0428f0980aa0272783c60b0c0e12f2782c60b0c0e12d2781c2c90bb214723b3c76707611b1e3bd86c69e03156c77fc7710ea922a615382a500551bd63b086f4914b011420c83ba914305a40b682d88ee31d843b8489b85ea03ea42ac3db096d1bfe3168607094e19c233ac58d07c10cfe0708426860f181c1c186fe8573181c33a41e185460cfc15c830700860784053802a85ef0bdc11746cd85461b32428c8a51136214433d885491371a1c34988a8909b226c42688a10d2e225a77ec09500ca1ade35b878d0d553bee26b848e9df3102c1d7473d8e7a0f52384c4db091d1b361c08306824f1c243cd86cd024d3bde3c486ae9d0718147414ee3856208b230cc6050c313b1613982150b353aee007801705e20bbc03c484386a20e7a3edc3dd09721f6c25a47e38d721dae3c7876a8fbb021c0428ee28c2b0be430a47db810e02141bd80e502fd06760ce88431d8a1f8a0cec19d0fb61f720cec19d1d753bd61be83a09de70b041d04301853a03fc1804ef1853a0c02777c2c3057e05fa3ccc79b0f31273630289cc9ddb113c0ae81029dd70b3c1d04ee983720e7a390c78f0e413b9e32b848e9dcb0ff42144ee3870a09cc169817e9dc31cbc3c486ba9d873b0c3d44eb9810a3ae276fc79b0e111f6e0cb87da9d8b064c0ce87f88f4b1e9476287a89d470d047514edd8c0e16441184edb841a147a76cc3791da1184e30286129daf181430a4ed58be215b432c4ed386f60e82768c20904e53b3e30282f70c293b362e9865c9d970e1c2ce41858be20612764c2ef1d830df41ce48278d26209a37ec3831d811a9e35386fc85570a6c1554ec78c0e188c3384ec5831e1ee244dc89b0d261a3c424489b91361a744284ec3810e021425781809d83021c151862f061d3afe2b8865e9d7b17c432e4ebb832a1fda75cc59504ed3ade311865a830b15b432d418183020b3c0c24eb58f1e1b52759c5f10ada142c2e886589d6317d432e4eaf8c0a17ac75582c10c253ab630285ef05da184a755c4e50a3d1bee3ca86fa8dff18bc33a46a98d521bfc15d4ea9842a164c2904ea78546181c31785dc9d4b0a8415c48a591422294340884c84f3188c339427784ee0b3413c466188ae044a32fc6610b82197a751c2a30c520c32750c6050bd6273273cc5d10a19295615183068c2f181430b4a4d94aa293421c8a50949f181473c45158c120844276851c8a1f2954527842f14990e8e28785c30a290e7e1d182bf073d3a7e52c8a510d0a295230bc2f70bda185a74ecb2116d21a745b64e9b96522de43408b7a9d33050c20c848c9d2f17dc2854e9586fa19d2749c2f5045d3a4601f8e6c827f04fc7464e8f817a3a36041803d01153a2e17881af01f51d9e39385390d4b1a943b3408d8106095c01f808c9ccf399c7348e898eda1c8e3c487229d0f0b341ce4e85807a05340454e8385e618623a2c7210f1e1d12740c041077939f63028e7c9cff020c020808c9cfb0bdc30c41c385de0bd40e144b18c1616341f08403096218b421382cf0ce927462e085d3083d08c61068520845b08b41608230939b0bdc30b49cb939627344e8842d13ad39ee17c86189cf30be430b4e77939e29dc53e842d14dd273e4e78a71085e29aa4e7c433087229a24e5c9c9139e10bc4e549c9886610e44e44e75810a027a739c21509ca1472738c5eb0c2139be2d98e669cdb020c0464e6b8f1a1b92734c4f500620ec2733c4f50ab139963bd87529cc713ec01983b09cc317c42ee4e5f805e088403346eb8d4a1baa72ec0290042396e2a383e09cb303cc0634e578e4e1b863b086e09cab11642ee4e538b72151c2bb46e78f1e1b9a728c04f04da025a727c0971c5b38b43734e4d88ba0f82725c04d00cd39262a28269046d18562f486149c8f00cc10f84f903b1391603e807b1c870bd41154e4185e20e823c0c7950f011cae3c6872a9c7f1b743c786ac9c7b150c2ac4e3b85761be43cd86fe9c73013c04b4e378b720fca1e8c09707a208da71ac78d0d6d38ce07882d89c631e343614e2f8d8a38b63c786b88dbf1e2436f40b98c0e12bc33a40af815e02e40154e2b870618bc18541ed83be07b401545998c0e1664291c2150a452a367158b770a662a32715c5250a522a42714c0dd084d) (q (ReplayFast.packedGroup 6 0x122a0f2c1e50055421615f8182a107056422781029fb70f947ed4fbb82ea3eea840d05307c141fe226815702061b0c0d05007889a055c8038102a0fb006c0fc507b9e8a393283ccf1d0d7941de3558e3520eb0fac0ad8094a0e7194420d8490a0e3151c726c0871c9941be248811720db0e0438e506b8442392a834c2eb01f501960758064a0cf130c237506584ce071c1e85063806a022a830c257007e022282fce470dc21c9c80b50558846415259ac51916694176177822aa0b70fac0ae8098a0b3021c05380c703bb07740155057818e17ec064505587ca14641e150538a9615242ee5051818e0324827c5fb1d4941361e382650a2e1672825c72f0ea14126352853aa08f108c1e25045803e0322821cfb90bba152c1f05041874a0f8281fc5450e6d40f602283bca05b0fac816503b8152102271cc5071f4903461e38ee11c71032e0688011019540e627e8503076a3ee424890378ace0f8281ac45f0bb940ce3288fa98c963ee47d485dca063058c7f5502f86fe1c72816c15d012940ae28389c8a053108c52d50278b0e1ddc3bc86e70e5e3924812c009078d408e02385071ecd408604e805b05b1407e1fe8426a03b088c0338fcf075d406e22584709c6703e47194fff88963ffa80cc3af0e561c7a80bc4f90761405625090138ebe1cc2808c5f30cb9403e39586aaa01b0024049500b807a033a804c0df01c600aa803c6c70d7a0252802c63b0b6a157a801c01900f540060e382369fff13042384ffd8bee14327fdc63b0b6a156a7fcc2671fee1ae404b4ff78a861cda7fac6ab0e560f12727c2671c9e1e327f9c7050ed13fbe7f782369fe33f1c03c4fef8dda1cf27f6c04101153fae0958f329fd310341d74fe7889a04127f2c4150bb93f8e2ad8fe187a611ca3c9c12b0f253f7e28085090bb93f460218fd09fbb11343824fdb8a320f1a7ecc3c71faf161c7cbc77d0e65019602580649e67029c0894f0d81e63e5a4e4c04508323d9a3d0c4230f0d1e6e02580948f2b03b407a82d88f27029c064478f84ce02623c6c54304ce08e23c5c62f07060c223c4c00701291e1e02783c48f0b38d43c1c2671c711dee025876584ce025a334c43f139117fe2ff86688ccf17fc33342a985360aa23a1c12b1e191c761518f328e1f1c74387473b8f161cea381c78b0e051c663c587428e2f1c6438b46ed8e321bb2371c7190dc51b2e38c86ca8d831c6436043fb8f1e0fea39bc78f0e6d1b763c786dc8d9f1d9436747758f2a1e4a385c7950e151b463cd86d08ec31d843d047158ec21c523a4c77b0e911d1e3c487468e5f1e2439747398f1a1ce2382c78d0e091d663c687748e831e343ac45bd8f0e16f239fc7850b791cee3c185bc87f71d041fd47398e7e0fea1eac73b07a91cde39c83d48e0b1cdc1ea42bb8e0a0aea381c70305751c0638082ba825b04b40454e3987ce38e27eac03b0779185630286149db7182476d433f880a0cfa13cc60704f13aa63048ea89d5718247554e958c0e3a52330c0870cc139ee3028e7a9ce318147384e738c1239ca118c6090461045604381148223021c0884117810e045a08cc0870231028e04280a28ce3181c338430f85460c3a186c2a3061919e630386788ce7181c3394113810e044a204c3a70811023e041808e8113020c04446118c0a184233bc6070ced147e304851e8a471824291451b8c12146a28ec6090a391486304852089e30ea427843bf874a0efa1dec3a50779073e15281ce81430214050409d810a0272045c083011538a63058e28884b182c21244278c16109a215c60b08550f061d283c09e07173c7814e81874a3a023afc77b0ebd3f4e307853a9fa30b6407a82af018d3f3e39086ac8783011c20b850907813ee622a8fb89e1b02147864fcd88460f541e287390f1e1cb23bec7610ef93f2e33285889f93050c07981c49f8f015c02c82d89f8b0ec47448558828f020c0a38035011522961d288a48d6b0194040c7190d6901fe03f800d01013f0e2f8865a9f83190c2394fbf81d6133c0d34781809a3e520fec2bb0b7a1e0438041f583fa004c0fa409f810a0174137809e9f7b0ffc2314fbb82e20b627dcc4530bb93ede00581069f6b3bfc2ae4f698dd61b22383c2bb0e3a1c1a362c78f0d893ad603586d79ed21b5a3a7ceb50e9d0eee1d283ba9f43021422e81771f4133566728cd5023e340a7d9c22300d53ec61c989529f5f07a41164fad872618ec4b14fab872625627d4c3a707c13e9e7b189589f4b0e9402383bc9c570a8c71547538ea61dec3924fa388a212327d0c113003202727cfcd170242336a786c1631e193e7631682b89f37190c2ad4a95952a29fc3428a989eb70bc47ad80fa9f3301547cbc03700f13cd60428f349f070dec7c1818686170a8c1c0830a9f2b03ac0324f939f2604740918cd89f2733a40908cd09f2318fc4b14f8f8c86258a7c6c2ff128d3e2e4b289590d0a25827c4c0a10b2a12e27c3c4d108e53cd604e80a1003a3cd27c2c2a306153e0e161839a9f0318f43218d6c9eff17747a283a907c110a630583a708513df611182989ef70e3414a46f78e321bda7bcc1c1037e0bc41ce4f77855e07ca7b7c00d1edd3dd61118e4a80c703ac0314f6d9eda041a7b9c03d0266029c0674f71803607da7b7c01b03e53db6005823a9ebb028404e85971eb93c7e08e8f1e9ed7) (ReplayFast.packedGroup 6 0xfb4728804f1dc23f6a8ddc971237339ec73e807ea36f10ac1618618a36b39f473d8078a3670d341cf50d38896434a8d8c1c71c91195632a85dca35b11448d64391872234428d7c48f091a0f8432a864f08263cc28d6c4d5097146ae0998088872346847428e0b027e370c1cf83908f370fac3cd51a984ce469e3b290e90525464e01f9192a34b054474651a384ce0a4a8d0c14b1d193cfe0258f3ea33f04cc746519d807e094c736519b889a0bfc083800b0f0d46661ec85a0a32f00fc0455195871a048c7df519384a602228c8c2ef074105861c78160a23f151488f518f89b20fc28c6c3ef12113e460278fda872311946f98e150cbe0e447c8518b884626128c4c51914c119860538feb08be19848c3d057083e03228c2c66512e93dc60068f70a30700bc835516587ca45927ebc3e51fae45923bfc6ed0efd46061f7898ea2ff139428d517d807a39b2807d00f00d145ee01a8e6c879f0134725900f1fb5058631f8336820f0bfc0908106820704ec831409382ae068c36a86d30d8a38d404c8093079e001c08140ab81560584089517982463d0a8bbc2b103e545d609a8fa0a2e708940e481f28b0b15142c251718a0a13fc2ee4fd180860ac40fc8025054a07247e8409587ce02528b7c5431ccd45b62a3910d1f3a0f82826c04f1c6a1cac8268096856707dc0fa81cb056617728b5c259011d42de3d0804f216e1cd28b4c04d084640541e25145889a047c0814fc1824613142258fc08f0f38c47358105046a055487740958e5638d40278787012a10848a2516787b6158c2485165809a0f1a8b1c4d507e145860ab900c8ea70ebc3a9846ea2bf1d4439183ac8b0b19942c2515d80823d9a8adc03100c945661be8f2a89c30c2408b41fd89c207f28abc0dd1e31455616782bf01f5454e807806aa0fb003483e515191b210e446b50c7804a07e26a7d07d00f1352601b90c700f12af618a8940956300ec7b34aa387ce1e1a3cdc15d0f352a86293896e93d3120c2f9865893cf12bc1c48676818303046a484f51a9d030627c84f71ac102ce06080b300552796213866886673f7c196c0471ecd0c86196833306422bfa194c329062e279418989e8862f0ca418b831d15450ca64f38aa106522a9a1b0c14906c12a968a88abd154a0c4c5585151a2a22a9c18f8aa2a2a30c641958aa081af036c06b802aa29f14bc4b7500b97ba012c5c74cf385420a9c805477599e6341c1258cfa8ccf187433386470eea1e728a6c223043e3232679c24d049e33ca8a5cedf0f2145261ed91478c12181c2cd501d8096019a776c043018d38be05280c6969300c480e4b4587ae0f74165805f11512d0e27a84f71825272e7178eec8cd3272c3348b43086a10c45a44b43968a10ec5ab4669887a19a421b8b42a1b3010c06580c9054243628a2c155096d1e263c48102a28710342375141870a09d2806c24304ce0a5437886ef0dce38d48068236a27f038c06c807a9c8701ec03e82091c8544f63a984748e2f1c5c3ab513b875e1d4c238513982c6027289bc1631e1544d607b9133855a031a898c543047544be02683c4a25b3ab40f9512b8cee19c415f85c10c2544a631184ab1d29449e22e8114a24b12ac74a85d31c51448e01588a9041e0b62312c6250c4e0f82890c00d003607ea0b6c27102da028288fc269047144767508617077d446e26d83f4a233188477851178bca11b432346678c3a199a88acdbf0c76370a889c5c10b8a12ac21382cf05712cf62c88676861719d4339410d821a0c2a59dcb3b14ca29842938a5e96772cf429a852f16752cf659f8529167944462a38578a21f188c15c4f2988963ca2886c45107c1442e28c85398a7244263528732a20f0e2433c485590aa12d41c48672a20b151c2ba50a5a14a3cca881c451096d44061ed8576a1ff04c422b848ca1fb00f40a68088a1f710747f250f988ba43de0998f32a1eb399423750f38256059c79950f182de027284ecfff08964272877c265014143b60ab80948dc71b8c3b950eb838e0762874ce350ddd439e27a85b31f89439638f90e39c6a42f2870c45d030d1e36121804b0f1a099c37586bf0125437e0188fe89c9f090c1f38e4ea1bb1c841d750db8a8e167a86cc0a505b1417e018905ea1af002403350d5861218c41f04e678b66399a80dc40d2035434e21184a0a1a300cc8664e579cae0762737c2431cdd433e01890cd881a3d943a983aea07f0f9481f50cb8102019a864c17b0139431e00c80cca18b116c22c909ea187116c1f050c1806613ec1d950bf889a3d9285ec04f1e7d42ee3a68f64a1733d943a687511c621c8c0818003075d1d8e264815b07d6013c21184a10ec642de3609074a16b3c241c28f48a16705f478450b184ce08d211bc543048608da857c543046d406e80d83aea15b04ec045501b8ea6406a855c2d304e9422e8458660a1531d043a650a7891e12342f986250bb90e0e31783830ce542961c08116a14705540d050a188c2117c84fc4fd0a06177284ece6507a9426e1f381570f353d962068f64a133084427681cea12f00dc20c89c90192033c2fc80f71d494256072842a8e8b0ebc3a284429cdf150c737426f84de09c416c50938826414a202c4051e31406e262901aa12304dc847c0a7022d42363c08ff5809a0f8c2118ff4a11705d4844c3e1022e18c4184508788a2))) (q (q (ReplayFast.packedGroup 6 0x48762a2921c9eef00e41138f76a45b00940f9522b823a3d0a7cdc4fb050709343b8854305061b8271ec24f1f351b861218e3c85071bac37090eb050640028e1c44d24553dce0d3874f08ed3c8612785b50c7a3c842ad48bf9ee604cc22b90fd238622fa915c11f08e148a622b8490a44f1dc42ae522582b2113c2504f019f82190c78052238ed61bc2910c38d023a0bfc14a82390ddd2bb61c682ff15d91c063858700a43f029c09a8eeca3a711748e950a7a14e0f8290ec2690b0d486e1bd839aa43304cc8e2521787260a6290ac123098a3f043a78f42a123115c8485213810a015401c88a8a42301541e641e583e20792907d1ff022e02b4829520d8a562662864c05b2191482e0bb92098146006408c520787b615e28b3c57d22ce15ea902c1c71cad480e22781590209480615082a306c547fe15382a3022d47f62dc8574a3f705dc04e51f9861e0dfc73a51f784ca3d228fac0a7026a010c15880cea06b118481a51f387b615ea8f8c60f088d47be0b780a0a3db005401481f2a04317042e885109143228481051eb80ba39d28f4c65702923bea7e5c3e91f9545a62f885109caf00cc72b4661825619821b7c67f06dd401e08f9006a0b3010c82c507f823e41fa7c4c0851f11419611f9064a16f0f8c8b4458587ce42da190c3e90b090c5e19083169c9f013c727516f80623e52083c44d020d008673880208f430f9c3d05135848645ba80bc03722692d161648b449e4b00cc80b44ef89de3c928b9c03922e517be1b985eea2330dcc88c51e780820eea8f2c0dd1dc90cfe305833ea3c716e488851e1934e259434989a8a3bf03640c351cf88ae04c4247517787260a528a0c6571b7942c622584a09e4b18c42a84793806e03cc3c94ecb9d96166a787c4231793183c59b429f853e2f22702c45109ae1232701c04322ed0a7e14f917c9bff01040444df7826e3c3a6f0c3cb1fa90a7e11e829f0dd61afc3c1429f853a0a7c8584dbd88ae04f42484d8f825e0c0c0b281109ab709647364d0b89ba0fc264ec4c908460f8c2504c1f8b72307626a83f480c7018c685496b806e3c924b3c4d907e91d9e78591411e9117fe28c876680c717fc0318c9d079637dc742896b1bfe1d442068723075a13d427c896692d717fc0318c9d079637dc831811b239e363c09f8e851b7a42fc6ff49679c0a02346f045ffa39e363c0318c9d006a307c60e8967028e37fc831918f227e380c2ff84c111ce06b44b549679b7a473c6c78063193a00d460f8c1d20c646e489f89711ab6055c473818107e212b44b4842f086e259c05e88b6a39f04cc03190631939018e03191cf1b7947762068ffea3af088c1e751a380c2454e1e683f0a19702c401550a388f60f8283ac04b20e9422e03083cc80c7018c685506f87c23cc61d38f3080c7018c7428dfe80c7018c6fb906f007a03ac267840d011622f405e8978a0df3a148378dfea0ef012c83b8f94a0df03ac0318df7097e00f40188fe90e4a1ca478e80811f2a01240258d5b0116027408d90a29dc3088c8658e689c9742ac0c14e078276115c041808b0022005484548bf829a029c22b906f21ed0f260998fa080c7342c03091d70446381c7258d5b013e018c740915d20d6454c1178e9305863b941e4899f13160fbc77043c98792468c1f788c3086e26221e4c3c9087e22fa8d1c8bd086e26128a9c90f121624441f783c9121141ae2f68610879301342938433087e454c1e440639a1639fc11191d70082018403183bb1ce23ebc487890512220fbc21c890880c713cc6858e4b1ab639fc11e80410116046c703822323ae020c8358e05183e307420583b50bee0fc425f8f471bfe468c35686f10526099473a80a1009206b46de8063120607a46f051a39e361dac23883d30ab1392e11191d720d638141f391dd1c961acc37a91a2a3bb342c7f6811b0096000c09f8e85026636f46ff90071b1d018e0178062a3b7413435551a38486468a703c22323ae41ac7028e0723b61bbc13482430525476e703872b23b301347ed51d7a0d616cc7024f47874a104423c8f4692df14644b7470588960f8c38250f388ba43ca835cd0b1cfe02346f0802f047a010411191d70106013483583cf0d5a1aac70386dd0e5616e42a390eb208e41042798e0308b63d9c8088574a3af3a1468551d5809a411a72bce570761474610e823f009600bc8e851d3814e04628e8c06720cb1aac71a86ad0dce41921e8c26707a1432e8658728a39f04fc68551cd87d61d928e5c3fd084947261e583f2a27f0154785913f1e91471e1a2902ea38b029c088504787c6411a7c9c59707c1191e30f864699ab3e4c66a47db87ba1f6c0d784b89f6f0ac40fd42ab8bce0aaa752c5f51d493ae61798ed690a334e417f8d2a907b17a430848338c3e3bc238dc3870ced1bee1af86a786fe0c3a2ffcd5b02ba380a1cac37f0b3d0086010800f1d5a39f40fc4093823e024a1b7c61d06de1be437d86a70f321c6c3cb85ff072a1314323482b906620ac195883c847339ac7188239046a0f4c7db4827870e443a310c84d10a23ae440e8827104517be31085fe85db0bb42f78ea4a09b0f9c82651c386aa12428e0c4db091946fe32b85789dcf052477351bd874e455a3e1c7c50f8600aa760c2f31d8144fe1c2807b00fa44fc07b820905b13b864c78435118939462f68a4e87db) (ReplayFast.packedGroup 6 0x4432982cf1d1f7d4c0e26a930188a2195c0a7848ea5ff046c7464c319862123a951c5b907e9464e09c9192a4d30844276851e9fc3055c85e455d9fc2157280ac14f014e4a8c8484b31847e49a24f9c3eb0846405455144e1814e48dc04385cd13e2274401c8fc709c2030c07782d9248207240fc802b0bee3cc2270c0a713a2415c90f841f07fe13822e6c5bf0b9927c62ed85c7083d0ca62838de0862f0ca418b8b3113e20c544f94b31864e0c6c4fa4689a5fe1a2458e868b16d91a2634486a116614bfe34e869b0d062c827dbc0431f6d4bf606c80db01394bee33d8962a5f34a444c952f78a9213c2803c3a522193db673a838501393bf625383e08ddb012c0ab900700063bf2142c90f12020a1447d46cb8d961bb47b652f584ea39d2979c2a3054e058c0958110a5e3171c2ed82a1054e107c0674e59806e396293cc65724f1481610f92049c93095472452ef828a45aa976c2c704e54bae2a3910ca5d3108c3e04e4985460a8432b814906c51b9672482690dca0a4a966c08525992e965cf815717494b6e13492daa5cf09541ae50e9a1d20a3a96dc26717d148c6023825525cd38b601a85d90b8e0a9415082530a1607ea4fbc38d0f75271610e823f11f126ae15e82cb05420a9c96d41959c5a48c20c8c191032a06344fb4191938a06444d5494185460a8418fc941128e0c7c4b1527b84ce23ea679c41919e5480604183a5008222a28ffc2a3054e49ea5dec14f24012e960aa82a3054e2e7c5d2815b023211745de50e1858e0b2c15182a7022243848ff52e7854a0a8428381faa5cb011401552e38c6e11ca900c657240133ce0a68cf2a59b015496652e1827a4b5a96fc2bd059603ea96ec14f06bd4b6e07d80c6a5b3096404452d788ae47fa96ace31020d1a8e30786a2a47b029c182923ca04b048c8124515a03e1242275c4eb0a3908c6118917f0a2a07da969c2f101f51ad635a872886431df419051d38e621d7c24f453989f214641108538a2cb05dc8e943cf805e0f3a857c0a724793e1e226811f1f0d0f3e11083ce8b4b14642d2822109ee14e629c9164a01f0134110900f1fb5409632184768ef3475469145878a7e0f942c387770ef21b9c3979025215d4b46829929ea59f04cc7f652cd874a00ec45452cb9fda00dc03d80bd23cd2d8e73d8b62a59314642118986a58f10dc46052c580760f2c89f52c38ba6196a898c0dd08552d6e12390ea96b3092489841019ed20402539ca7316b214dc5ad516987520f642bc91690aed2dde28c860f0b562dda2ffc4f90bfd4b062bc857d0a921442828c0d920a130c632586510ad641ba617cc2f18620b62947c163251d3b362e28ecca57f03640c152bd8232044c09783088cab193c32a52bb8b86154295cc4130152032295bc5f7083e175c28841058202041400583d304754ad6870811686a70d4c06651f1899a47c2959c3e71df94ac6891821305b1025626a8094a55f0bf48e94f298c7e3ca2956c3db09214aae31f8476a5530fac77e4fa389aa3e8a953c0a70256031a952cfcf21bd4a8e1a080cea5431ca40408f94a53f195c2bd45cd8b9a107a8b3c65722cd4a761be859ea53704d4799529985420a940f95297844243aa94ac3cd07e54a4e76b86130bda12427a0c043249e006c02d8f40a0db37dc848906d245149ce1509272a2630bfc898800b02014a463318f8b0d0e1a344c7528f825e06f2901d20321bd3a2627d8e88a51b006c009807aa517174c32c4efd80963bf2944c0250026033a943c3d308dd02562288094a4ab13ec92a8e62a50b1a0433d8b14a5071aec39787a0a407480c38f4f878c763e1a90fc2b1243d48a609b9228a10f13548434fd182823f42940c4c9244908e617f8238a4170bf4132845d2415496e052925a838307041bb833d0e3949fe0a18492a2ef16d48bb527d842a148293dc457023149e60a48492a4e70b9c16c412da4e604b293bc40d227a437a93ac0a9083d447e17f911e9dff3bfc2af5273801a44e2938c09d0032031c17381bca4df0abc065526d9e3212f2935c60b0c0e12ea934c2690a8a071c7f7520589f208fc90247378e6e1dda933c643024211ca932c2090455498e1bc839ca46b0de413a4e8987623a242ae52038e56475286bc6431ee51b0e08e92030d8648d2841c6c52105395e0188e6309f6093410e87291cae020486b5261889a433a33bc95f13460df433b52598b6a134492c519b8242466a92fc6310619497608e920385fe480a92dc0a7030549661c9863b0d453df60e584f09e7b150c79e46af84461abc7be41a7823a069a790c38f1e413f8e127864302463f8a92bc1f9004a033a847c133211d3e6e7cd8e6285070a0c3934f9b9f361c9a793c5b31e4d48de07b9236a28b000c7189144a49b16cc92650ab859e42aa92ac7270ee2157a11bce6b046d494e1bd834d073549462eb850a9f8b00cc27d824d1f89493e15082a503f149361328f26a497052c044524985420a942e385d90a1607e2923c03701de029406452458a324872921c2cd03054906113822505b148fe20d85dca47b04d408b52258846489291dc009208d48e606c82d8a46f0abc7764f7b849e3dea1c0c38106bd48d60ac922aa467053c24652318a86091c8004f2789ea150c1218f27000a3f1285cc40d089a047c85c4f279cde3c9c11b522f86fe09d2910c2412441)) (q (ReplayFast.packedGroup 6 0x1b7629e85451bb216e49518575097e4b8a0ebc13f0666374c9ab808d1b6600bc10e83eb0096099c3b281c7047e43a48d386b90b461b7437390eb03ae400411a84f30a7a0c4c2bb825900c54d5e09f8dd71d0a373c0e88db321ab04fc01e808b026643546bf41d183a24d4601e808b029609747364333827e0ccc82fce851b9d0cce09f83331b8e4d44641803d26ae39b4046823d1b66071c82f4ee180623b829abc13f1bae0ccc6e39351190600f48cf808b234235fc08d8063089a190c93b5351827e418c742919f2342046c6e78d7f00c6113420691fd1bae190c23a87550ee216cc87b51fd811a464e9028db2a1ef190c79e4333827e303460780832362373c1998c83079645ec9308de12682479c8cf91a107e608f46eb84f3097e102c6bf80630b46190c2268eff08dd0cce09f833320ff37644e2c54513890cce09f907f0666457420e8415010646c46e783a5181a303c83d8f451afe0f8422d90f7011a375c86ac5b30a86435287bc13f181e30348ae8415083a3d1401e808b029639b432e91fd04b94356226813f007a022c08d814b1cda0234031823d1bae190c17f8f3d21871b2c3b94333827e020c8d88dcf074a00f427983b521860ccc2eb8459015210241f084210a7a27146ec933d1bae14342d9824302f21b846bf87691c621cac5518d450116052c8cd8062938b16b44e250c389e6088c28185091bae36cc2d990d4866713cc11183a5181a303c04190811bae16cc86183e108b60ccc6d990d5805e2d6e5ad86e30dc1430e6068c0f0a7a3d144e28dd8a1030e94840507f874a04fc6068c0f0106479c7408415083a41fc840d0c5210141fe09f808323623a048f3841d044601846068c0f1bae16cc83f90c30b76298c1218faf158141fe09f8dd7044601846e7803d045a14342e8865914ce190c031906f8296022a0d0c6cb0ead019608f907f02ae000c0d086d700c905e622e90f7211e05e48c990d4960343142b490408c97192c2b1865120dd2bfe26c816f219202841fa8aff16023c62861c045074a0eec1de8415083a3d148618fdea67b151c8205261808a0e941e58de1077617dc86284152101494e2cf859b042a147a8d8c451139210641d29233210e41042f886250ace196a8d7c3cb1c6d3da61bd839c9de310041ff811696df3f9c7b482349603174c22c933109712bfe25b84bb08b64cc2322c61f0c8a452c7784add85d23a9256bc2ff1afd2b4615082e905b10cd63458b6e86470cd41918afe94431a1c3458a90943328845688a19093a2b72510cad7142e125c5104ad78932126c56b4315862a0cbc1938b00a2d30b0416980faa14b0e9427e9042a113088c10f8c84a0730e948b4501f8356494a7d5c23f2361380605390a49bf74b34962440581ca407a070c0e1080937ce0a791ae9b17021c8444d57874a40e2159d24f05650c868ec851906421cca683c62b07c11c6e4f3871b0141326635286b2888f341c70092611f5637ec6c58c991aae37cc1118d07099e01ac35986b10d4a1d2499e844708164574279853b269f16dc03152619a0e362c64c80eb1c0136e611688f8941f09cc5074d8b9aae37cc1e593509aaf341c9a78db91d0a37ec9308c9920c6046c9ab8d571b164d660ab9144a6af418c08d8db91e1605548a28d8ba33e362a8a2c4cf081a11347b2913b228a1d32930ce851bf64d3c6dc919f1d1a362c08d92609693012c5a45355881a2d229a9c0a7214a13829a8c0632377183c8dd534f827e341a9a1c3cd22c5403e017900e9faf02c40f945179c6a3f82068c59f0b36099428b80d09f573a146834e01827e36e26fcc09f02da22826f8cdf1027e36d26f8d063029a37bc2678df10316018c1cf8faa9be3018c0c5839f072616dc7b14ddd882a3d121e8c001000a0f42682c2570aed325e2d986e087ef0fdc03146e58b5a1b924e2c51904d23f5a1fbd3431bf24d441fb8e010cbe18ec9a743f7a6a2271468293431bf202346ee821f192e37c41fb83cb045a133448443f787ee15bc7404c979a0a02349028ddc938b34148bd8e91192e08b44e28ddca6a334149a1813f09b94d3e2668990a69b3b2c139534b8b363b2c7ce53498726018a9a3c9d12021485e2db92169c7f00bc02680eb00d238fc94b53459ce241ac7a953439d0a34129a0c3cb07e14cfe24291e69ce7164c739533d8c1e018a80fc4ad203d400e0089002a67703cc0a081bca67316cc2db8e14a66f3ab40635335889a1304999c15d13e54cc62ca932f870e19ca996cf6d04e93a6e2ed8f1896fb47849978e9b16fa4cb2997c6830d1619f45974b7d8d3a1a1c5be532d8d0619ec5954b7d8d262df2995c2cb0bb6109a994c04f19894c9e9918391264b13dc67a532389ea13e467d5321806e1982874c26721d21d9298fc14b22d522fe20c88be8f1f1ae43c7531d88ae04dc246523d88c248f2809d0472026327284bc03b014e04dc20c9097263740546de531989e6457298bc03b1faa0eec2fb931589ce143274cc4511d314c4e22884d51863020c87e814d186148ce26a9232a623177420a8408a31f0f2c8c7530f8ade0fca986d1fb02ee459402e922f014138f629f85a91c794c2e1ac865ea54305dc25c5007a1be00c402592a09eab3d548035309806a356a8bbc24304ce3fec9119176a60f0e4c806442989aa114486480851e9216542c784b50852) (ReplayFast.packedGroup 6 0x55c4ee406f80e201bc4b64515a38a42bc2978fbb07ae1912037c071017e0efc19982b100de073c1a383490112346468684fb19ed13b619291170c3a2aca051c37b06f2028a275c0551c8639d224bc61f0602452c19240719d5a01c2235c609067d119e54f92a915c50d9e31a846680e301bc0e78333068e0d241a58071037602fc158808906cd11a64f5846b08d22b6a235c46d08d62b221b3c4090932125a0e9c6910cfe2baa038c06f039e0ccc1a3834906720d2c18882eb01f60e8405f80b1056201dc1b3837b06fa0de4044811100e2074c24b849909d60fbc27688eb119d13b6236897d0a6225ea275c91304fa24ea038c07109320fbc494892b0a6e23e2038c40907de01c224bcd19049a33da234c46915991026491892b0872247a1efc3dd07ae00aa159ca49046628fa0e9c9a51222266446c855503a6360a037c0b103ba0ccc1a4834b00de135471484030a2901c648b8929125a24ac49785830bc219f4333406f83ba0bac03782d10c8d01be0ee80c306660d241a5806f06fa13547ce849080df0ccc15a833306960d24061849708122ac495681cf068e0ce417582a107be0ea403780bf21fa184c15984eb06f213b4038932712d913b61d4802b09da16842dd833e89d70ea415092731f8e073401542b3840e08aa037c5d10752175c01c82b300de125e1ee8490881307740dd906887bf3ee4204420ba4d6125a0eec33306920d2c061849280df00e403781dc839f0ccc1a583470bc613ac3c383df130215ec1f8854900e20ac40e7820a89d70bac199834b068e178c2be8ead056216e41f7822b0af613ac59d47878bc64ad4199834b068e47cc1a4833920d206ec0d78397022a235493984978c0a182c24b8bf7185a236c46c45e38f0e0ccc1a5834713020d2419c831105d63ab447980c322ce02fc05882b10bc614bc322c05d12f1178e16686470aa6126473c88cb12262414488890911fe237c2f1869106e203fc32244998932432a479c2eb059a03cc1d048db91e623d407f88d70d22236a47ac9510d22252a479c8ed0d2223d246cc8d9129e03fc4794983847e33da1efc3df0af525e616682d512f126061ec857a92f302148918e7491ab47cc25c4787841a1e1c03b8ead12e22a844b647879dc60cca323c1bb0741119e50189ff08ce2802199c2eb1d0e0cca180c37106010c96192864686671e1c19940a380aa028a199c0bb01860ccc46a48f78486111a475c27d1195235646a8ead22a123a612084468fb7147c59d433386661e1e0dd839e86670ccc1cf46358c6a11a42358b4c8c6b2d1c2368b608397072c2ee449b84ce488224cc11b252e27b2199c333256a498c99082d106f62614756811b238a030c24d87db097646f431a84990f0e23a43128eb091d3260421c89a48f0f1e1c19289490872253a3c3c46b00c6362434880ff129d18d6756894b131e264c25c845b1d62264419287868937046c8e2849b027e263224dc4971c5217142e9865d0936252c4bc88ed132203fc23683251b11126e24c849b134e10e44c1449991d210e447944978c6a126447b849711d526367cf83f6930b046c06182eb0542124c2fa8ea5130a072c5b949858186028407989851e71126624c849b1319261608d80c3130a0f7402f820aa6430bac1ce526385d6498a971c1af06f6060a297c1af0a5d4b1605f808883ef07240fb498587ae123231ac993130a1274476452f86f614ba204c4090c6a177295ac60706fa49ca954c3790c120854939452f8a5e05fa5bac1bb01f52dce7dc848c951b19ec54047878cf6018a297d2b502210cfe19f8a8d16ea14bc5b94251824609443218786a52f11b4235897886670ddc79581af036a0ddc1998f3314a90cce1eb8332a4bb017404e50cb93da235c23388d493db236c4c08469132127ae4f689ef08ce27aa105c0bf2195081e1058206a3bb47748259046a4ab10d4551522581e64c828afd06322f6046c11e8eff08ed13160ad84c5089627ca2cbc3db097a165c99750eb8a9e0f82874c5bb07e52cce2128b32a1ab056c95440d1809e0f9c0684add8c2239c42f4857483cf079c56e4207840e00aa841c62b0ce1417e0a791669e2f108c26384409cb7021472d4e89813a016c2154e79843e088c6444c9d82b2497422786c50eb63272731ce8f23cd391e264844f02b20f8c91290130eb6001c8414e3f874a0f326d9c41d22b92dc62e08e7896df13a40e744ad895a425256bc5d70ba2118a2aecf1b0ed61572543c2211c7d2a160179296950710348af84768f0f398c3c3872507a63c5a3c3c0331d111ba62eb85c3083d1b7606c84af030514be2968a86867f0cfc2978a850a4e2a2a297c5350a5e2dc219fc5370a5614c454140e7867e00ac073842a8db7018407d46c789ca3b6a199ca550612029c2308d8a83af04fc1998dd303ae320c742919f2342373c6bf80630d8e375c32f86430db635140c0815d11e91b6e09f8e851b9e4684031919f0d8e375c321917b047a303460792c521aa371c6d985b324a91b1e2258d7f22f608f4831811b181a303c0468db315ae071c3638d45258a1e1c6e386db1c8d1b1e0ae826716dd075e09f905f26ae04fc1998dd3007a112c0468db3043a00bc0eb8d450116046c0a581331cda018c6bf823d15ae071c3c386db0e9a43ac27986dd04761ba43638fe702aa028413283e31fdd)))) (q (q (ReplayFast.packedGroup 6 0xe4163827b0b8e0a9415384df07de01cc03b861325b61f0c49c843f1165137e1648103058e09ec96d81031e06171c2dd89cd09772bcc54d8af50ade149c578446785420a9c72c43bf84be0d720eec3e704da469a081c5b90205051637087e30ec9040e0818467057a171c30982c9045e175416382a103ba46741ce865b028a088c48888fd1202244c195869300c507762ec85c705920d24286851f093105165cc81dd1721040e08180910bb20b24233851f0b46171c16382bd0b72418c1df850b097608ac26f814502a204e4139927b20c6046c10f8c1317f630549ac8bf289bf0af4164822b0b8e184c2ea82c7073a196c24c821f09d6077460844bb8b8e17642858091006a175416482c7057a38b49248273073a196c10d84bb03ba30cc61284f504ce24d225dcdf1088e13d426f43bfa2f617642e384ba8207119c2ec85c70b72418c8bd8103077e12ee6f083cb0a1a07a4731807e877f2fb45f385d90b8e142c5f083bf09ea05141a6895b07262f6a081c2bd0b8e184c8bd90630b7200d40418f091e92040c02a901f0b2a30cc45487bb0fae1a1c3e944678b46119c2dc84bb09d22f0c5e98b9f17522e9498344eb843e306a274c5d50b8e0b1c15e82a1054e00dc07980c70286050432c839d17a607745d944bb8b72119c2d18bc3057a0b2411784bb17022e7c11184df84ce1b849118292897713cc27b84f5175e2ed4023924e88cf16e423344938dce4002233c2c9057a119c25d84df045e492424944df8bb20b2425d851f08ce171c28582bd0c26021402a88a90f961f2429387d28977171c2ec84670a162f0c25d803904be2d0c49244bb801a0af4164822f0b8e1764233850b0c2639d42c9849904462e0224cc911121a149c4854467857a0b24966822f08ce011c2494467a59a119c15e82c9045e0a9415081f909270d2412f88f888cf0b2415e92cd045e171c30992cd1702176c16582231222240c1f783b51e32273a1dfcbed17c22f7c27a83be8813418c9a083cb267d040e16382cb1e12102408181470852060a204c5c7259a418c8bd82bd203e173c1658083058e0a9c01a80551e92448c13285d50cb204fc7938bff184a308431d839310a50efe2ea85c7058e0af415182a1062218f41ce865b164a2c141898b1086cf2d5c1f78b368693088c10f8b8e866700fc927423384ce2bb210cc945062625420eec38f1281065613381950f0503f62819080817f0ccc1a38349258a0ccc0ee80fd1d5a0d1c1a4834b01860ac405f41dd81fa0772037c0f300dd02fe24c8983081101be19982b100dd028e05183a080df01bc2fc80c3017e086428883cb077d0866199834700de0bac0ff83490466030c23380fd0696172c2eb85d109ca13a4769821906fa455c25d849309be0d9a10cc2a124e63f1c10c44698ac24c521b3c49308d20d9c68b44df8932260a105c6070415119e03782eb08cd03f60dd82eb00de03f4233c1eb06e30e84192c2cd045503f61b883ef0666030c05f82b100de0c9407e85f907761444272914e86e711748574325864a0dc603785f906660d1c1a582eb05620dc45ba8373081f0f2c1d143738af20f2c273851086e302fc06183bb06660ac403785f9068e0d2c96083a2867319ec48a432587de240a171d2ad237d08ce6ff931f074503f617180fd1d5a0ccc19c89390466253a171c2eb037607fa07ec333068e0d2407e88cc83ff0de41d040fd86660d1c1a5892d1d5a0ccc1a3892b06660d1c19c8919081e0dcc199834711f2187c14e85fd0bca11b4199834706220b8c07e837106021c343878797064a19ec23392b5224a07fc38180d515a60fbc55f446786660d1c57383ef158903f62f2846d06660d1c188846709be03f449744df8e1e1e5c19284978cf624ba233c333068e119c47040fd8c3e19ec88b87910f3203f450e83ef1425103e0dd80c31d5a0ccc1a3833906220bac5158acb15520b8c30f84df159e19ec24b8465081e1c2c3ce85ef092a137226fc0c306660ce41a38aa9053a3ab456585fd06224ad4892846703fe2b1c50a83710602035438044978376030c1998339068e2aa430f8ead1596178418882eb064a1e4476f840f86023b4c50a437381863ab4199834709da0ccc1888339068e3ab4061852f0a2a17941b9912508ce103c3478537144e125c504440f8bca3ab40378333068e0ce41888aaf15aa0a7430f860307f2287c180870d0e1e1c6439d879709be19242a985f90562103c1d5851288cf0df425782b9247a4b8a1b9c5e51d5a0ccc1a38339062213ac5578aeb0cfa0dcc33385830b02119a275c68f09d61e4476f87990a6e28d4513861d01fa0c04504452f9d5a0ccc1a3834b146614dc574451588da13b65158537159503f688c85ef01fa125497144eb8bca13b21dfc3bb0a210d9e24a8e95143101be061806e839f099c04940718a8645da037c0bf06660d1c1a4808900de01c41df82b1039e0d2c1b384eb0a2a06ec24c451599da339c27d8ce289d70bac199834b06720d241a381cf00e20ac405f83bf00de02241b384eb054202c428a852f19ea335c6888d15023e093431d89ee8a5f234c08f8cdd09f6334a275cbc7176213ec5db436786660d2c1a4806f06ce06ec05f8347011201c41df82b101620ce417580fb09d614bc8e2855519ce334420689ff144a03fc587455592f6103466b8cc5023e) (q (ReplayFast.packedGroup 6 0x28a223ad1e71d02102c2798eff08e928b69438ffa94570f947ec494b85ea252a514c489202128961778ef4905317ac285482590521a4c4124a1f9eee009491b4a1d8d261a1c54c4a1988ba4a8250ac3b50bee11e4504c3ff083d280e1bd8379014128062438ebe83cf0d540f349ff85de0e720dac1b51e5527be177839a906711442474127824e20ca185cd07061527b600f800f018d27ae4498881087e1f9a4eec2e7068e0e724e7c0ed017d272e777921a930f166c10a859e930b141c2bb4981a4d2147c1d4802a92f7134495549798826106c7bf47679e9208243b3496d847a45ec4a8c243047e33ea4a7c03b07751d4e2068752929708242e745e78bce0eca171c65705c5251612a92d09283272438c8fde8bfb1154312849085c746fc2fe82e28f930ac494487c88397193432990230a0e10540e587c8927b0ac412a836492772d945b38693163524de4c8898f0d262562499c423166d17fe10f85fe923f183c78b49198a423aa410b8e7491eb199448a48f3882223ae7dc90a691b73f3c7d948d99f7210447a2904091ab0b0c15f818686a70d4c06448d3808a106498d48cfa18a4cf2465c2e705de07e2459c34f073d15662a182470ab11f8e08384b08fb7005473647c984aa3eda3cec64d0ca63cc23cdc44b0c76419a3ccc6251e251e5e16682bf045d1e462a1824321cd1e1e2a385b915b91d9622e81128c3f04dc22b8df71c02061a180c61f06011cf64e5879a8e7723a411e8ced047e36bc01f924a8e3302a4021814f0562104c067470f88b20f82386c13d1b7a17f61ed9073212512c62588243048233442fe8d7a8e173db40c147018b724a52258c70119a212c46bb808d240a35ca380c7011af51c0e0258ee08e0312c46bb91351e4e318c13282671e9234aa333c2671e4d12c62588cd08c93104485244b18c920f2c63184b1138a35f2258c0411cda022c2588d7b0b72151c6ad8d751afe46cc56e85b70c1e0e3c59444b18082022c736864901062fc45f785530b6612c48ae86091af2199c1f78d7f20d6183c31d84cd26162daa333c5b30aa6020c1d283f51afe41ac307863b16f218944f444b1808239b432483cb18c6088c7d784b11afe39c43078a9089630104736864907963ebc1da808b18c6088c04183a507de35fc8d98e710c1e293473b8a7d09621a3454b46499d02479c33386490b46479c2058e8109e645ec2b78d7b08124d046bf8d79097e18ec8af46498c92088c8e48c628c93472474086490b6616b46bd8e371af9199e63182231afe41ac3078a651f5e2b0a324cac11f5e298a323c5b90b3d161e28c82690b0d19162258fff066211ba31ac44b200a18ec26190f50edd1826242848109123d422fed31f1ae917be20b8f468bcf412439345e3889a44ea154c29b06da38ec15445db85e6184a2ecc2b10086495a2e7c38524710aa62f3832b0551172e22d84b48b570d5c75845a586960e722c1c40b263116061e984c1228515f62a283e50e790c862d583208aab190c541452f8a5e056c0ac8be323fe2f62297cbe51852055c8ff8bf489db26749638986869340fc39643338a32108c53942b385920af4117924884db0a8415392df0199077603983f483a706cc04e407383ba09b40e9824300e5074e039823d05920af460b8bc303a645ec117426d858e0b240ee85b904ea168c1368bcb05663d245cf83e50a32013c7ed8f9724390ace0ee85b904da2f2c1348baf17a60af42e38613058e17543398073047a0b2413a82a3054208bc5c081f5044615b41598a3b0cf628f2136c2bd0b8e184c16385b900e608f4164827522f608bc0468c1918360d24134860f1475077611f807283a717642e382a5054207cc0fa80470a15040e26b816f1e2901ce08182c700e60b24199810303a613b461b82bd0b8e184c16385d50ce63c0c1648b95045e088c0ee83ef0c1e28c454b8a7d0ae219fc54a41dd8aaa2cea0e9c2c7020601cc164826d058e040c03982c906660af427685c70c26040c78182c9045e07741a4852f03a61262297c4ed057a0b2411781dd0692171c309852f0aab15bc514452f8bb20b243ed451584ea02820e9c2bd059213b411783ef0b8e184c16385d5020619cc2b7856d145a28cc0e9851483bb07749274515938a2e62289ce9f152a1a04349869916d913b608185ba89d713dc5ad433384ea3d22136c00d25e907762b7929880e70b24163810304f617542e382bd059613ac96d807303ba30bc3398613066630da0eec10309d64b6c16482c704f613b2039c10300e613ac0ee92db05920b1c13d826d09db146449b426d8aa60b24163827b04da2f2c01a906324920f2c1dd84bb817a01fa136c5530bb2171c2868c19043e13dc51c41dd89d601cc16482c7020609ec2ea85c7057a07741368be7170e088c339861317da4b6c51f84bb14760fbc3428a3684db01cc16482c7020609ec136822325b623ea136c1dd09d60b24163810304f617542e382bd172a2e4c13686730c262e64199c4bb07de24cc49c86851279077608185a306662e7c5c08223009607745e543338206154c03982c9058e09ec2ec85c7059613b4199850b00be4802276c1030b460d24276851309ee306480581dc8a27040c2a985c70bb214341a492db147113b65f48b870b4a2f72275c1031e0513a60a5906289bf097c48b407382060af4164822f0456) (ReplayFast.packedGroup 6 0x1fec3fa88790c0603540af888d1d420a04406415f828e1a5c73e880d1d5a0b7c100882f03aa0aa2094c56f1051049e1d283a7090a1fca08bc1470d260e2c00a802702360cc41028343109621b408b815f018e1fac82b80c9056a066441d8369024e1ff41c484af167a04a2093c3a5074e03fc0938465083d057e08d8147040a212c436811707160d0c198869303621ff40c782bb06da030c8f28831060221ec14d82dd055620ec30180d50df218bc18386a90da24cc424a815f04d6207a15dc18f0662046c00a8027019e21cc15a846d10760da407f8126840b046c00a8027040a394475680ce840b046c00a8027266d04a63ed836b0c02046c0a3884b10da045c1c5834306621a4c1d483a708ca106c753883b053a0da418080c30fd60b840cc812701fe1ff443584050b2a21ec40f80d3040a0aec367812886030cc408d8015004e20c406382dd05561be476f83010ffa06c61c481b10db90dae300814710da212c1c583430d260e941d3841f13a217ec8899331106221ec40f829b05ba0aac1b582050df21aa406a87fd01730e2405c47e58fca38fa441c883113a1a8444448838d2e1a6444142b587520e9c71582b51d4d045e1eb8027022e211c089486d90da1a4c34388aa90a7150c7f98f3c8cb7181c31180731e6118a61d283a7083d0d062fa86290682196a414c3a9074a20a23f0c029002a1f840fd484f87de1ef2422c343109e1a4442283ef107d20b642981468feb0e9c41647f38bda107a248c14707ae005401387f509221a4c3f98e51266d221e218887890fb090c688487787b221d61bc929c908f12bc18345938752211a0e9c01d03a5148e1d485930a4521be43788ab0d1a2222437c6990d02222a425c84b11461a7c444486d914e1a04451486b828e212c349868113ce229a434c269146d218e1c783931b691f9e75087e690a71a4c3e9484b8d261a6444348478b22146a420c2c11d0d20b62558424904b051c2db87ce90371494294880c902b181c3118f308b43206c293881483ff0f6451282ef03fe168240fc825103d1f9e1d483a50052005489685eb0a2109161228d008fc33a840f947db912a224c34988468f0320fc431869310c909161228cf4891f0bfc63443438686227444c869310950ec61d8868b0d2e22aa1d8c89f0d0222721a1c34310a61a3c42743438d3a1a5c45141d7828e1f4c34787d4828f0e940eb8d15091e075c6278031028e349c5eb8bd306860f641d391d71a5216e47298a3b0af240e43119170828f075c1d28d1509ea0e940eb8d15091e313c01883b10e5202041d281d71a2a123c6278031028e1e0467847cb8d8a1b9c5ac448f891e0ea43de83ef0fca1f3c3e985370a561ebc76d87ca891f123c3f287a3874e1f4c21f84330f46455c3e0448f8052005400e80270f850d0e0eb848f1a3a051c67887e1081a1efc1a18c4f0e8b00c495287808687075c2478d1d028e33c426787e1081a1f6c1eb83a5002a0e9c013841f105a415c07487a7146a0d0c700815509c233fc01983af0e8a1c7c2118e351a4642f43f38cce905b046c09a8ce1228a4d640aa8f0b199d123e3ed814f03ae1f6c1d483a717ae2f4c32a83d7091e135421281d709aa4ba469147e782ee0d0e1eb83428fc30e940eb8d148fb7018c0eb8147073e27dc67841d7828e1f840eb87db04b21f9a0ebc14703ae1f8600a808b1cda46cc3dd41d78fc2075c8ce80628fc31f843f3c1d700c51f8600a87792495075e1c681d68ef3468412e45cb802a39b41a6808a828f172c0a34709887610f453e45cb89b6136438485cb074e10943bc92e91c391de620687be8e130e9c21283a525d2384a35ac3cd1e6d172e09f85ca828f051c1d291528b97051c1d28015074e009c68a8c4f009a00c43f085cb083e347482b90df01d21ad22e5c3a51a2a051c627803117ae2f4c20583d907ae0ea401184db0e12106c6f98fa90cb6188c1d7871f0e56172c3bc47e18286046c1d28d15028e313c018804d08160e9c20f8d1d017a04ac2f690df23ba338438f8d23089a1cac57f913b199e2a8c21a84330fd5051e1d283a7028e136c26c84250fc204fc20f8d23153603142f98423028206e4416887d00c60cac42047e1828e136c54d8aa1074e051c26c8425002a007455881b710d201e43f08e7d086e21ca0a3c3a5153e04fc0a347e5802a00748da4147828e2a6400e8d1d0fca21ac2608d2321e2333c3f392a31a4e13d443683ad1ce21c7c439872b08662a8a3f3c3a91a52146c43747e587ea0ea400a801d20d603cc3f280790b723b6c694851913d5051e54c83f507520e9c0a38ab320d61f942dc8d290a3614644408893087e10cc3f3915710ed1f961d483a5074e349c74b84f510fe223c21f84330fca455c43a4ab397ae01cc1eb83a9074a008c245864b1a4e13d44368aad8be2142a54cc40b154210345588a9915592ac62068143155b04fc68e4aa1874a2a7e09f8d1490df14644374a9b874a00541d3802701e6461a54cc3d7238129ce042845b21d5015e02b8f1894c70b0c7754a4d8b8a4b0a2e5d1ad0b9605ac7724a4989ae3f221a1c02702260d0c08c46478a8e191a51fc0cb24ea031a51ec51b1477261c755859a9473116c8b84a3784ce358a513caad144e0a345534a359a3a338408f8cf0946715a498b83a286a719bc2cf42ed819a0d4c1764a3186b2))) (q (q (ReplayFast.packedGroup 6 0x40923e0c1331a691efe16b82d102fe3c1a3dec5851a3d0f5e04183d68927124c3c141058d8a1b9c08244f189e23ee23ddcf091e9242d472547b78d02268a249c23f04ce124c35c47b58c8601048f383bd081613cc7da90248f67190c78847af82661eae05387a79c02172a3d1d15d1b663f920d3c38d034d1e76091897a8e1f1c3c70d4799871a4d223c0d1471caa0f8239bc123023e319a387c15502ae43e46ce40c3818607e237cc5ed08c5005600a8a728dbb005481b45fd802a17f2368c01511d50c2e00a830a8d9700543cc46a9802a428a33ac0152011196e00a92b082f300540bc4207802a081a06bc01501ad18be00a8e5a81cf00540734629802a41c2312c0151df9186e00a92ea83cb00540f24603802a484a300c015208517fe00a8f928167005405945fb802a45b22f7c015115117b600a86248bcb005488645cf802a448a2e5c0151b15169600a907a8b4300547264599802a41622c9c0150ce907b600a81ec87c300541f040af802a02ba015c0150055072e12a81cb0af516461c484b3063915f612082690a8a409a297c40d075908d689e83ac82bb49047f8400b84ce002a084c44f2665002e17f844f02ba416c35c86c50dce042400582348a47464c6e344919b6a48146d444898c660c32236c0330bfd0f0600a83c1010a0ef41dd85010c1217bc47944278a8a113417f86cb0af910162118cea87f302048c1437d86fa443a1ecc2430e750f5e452814d1aae27221d8c13309610ea6099844d09610e9e00a80a725c9065e09591c483270f8c2a282690e6e3f2a0c8c3551d49063e0c881970326063c4d643a5829a43f4041845703c10dde25f85a307e90db6226815f2175078600a80a7007a423c0898e01030e235406c80e320ae0784063436b8d021a1c4d2436981d63ad47df434b91aa41440c3432fa28241b2192c2ff0961085e00a838325d60c1a108c0150422085c015431d802a3e7468382b885bb265c29a899e859f112c7e642ab843e323a0fdc2dd0555074e0428276828f0af41cd40d3858a0b441ce402382724b6200ec2ef13de07a419240158f7a20941f78147002a008c3dd801d0f89008e06985e9004500a61ac8ebe8047008c3e24027849e1cea011c0150f76034c350868d0f9e196c3eb401d8d3e1f4a00ac34b003a0b9c1ce80d3003a0b9c14d87d70696074c3df80c306d207ec3d3801501160f5c1d382cf06f6380493681bf0f56109c241832f0f8100761a580d303a61efc2f981fb0f4e005404583d9075200a4011801d004e1ed431484830f860dac16882c706ee40cc3db8261063a23dc3d9436b8696034c0e987bf0be6051c1ce82bd05e620543e986850fad0d2e1b480d303a61efc2f9801503f6022c014801d004e0d2c1a783970f660dac3e186290cae25443f087a286d700540138343018d0da606981d30f7e17cc0fd801501160ea41d283a7073e0d3c3d9833106d20e8416885dd0caa27421b4c34f06960b14177879d23da2542198c2bd058e0e820ffc2c505a20e6a0fdc0d303a60e941d387bf0be6122420f41d585e2173a0e9c1d301a60ea40148015074e0074013814703aa181c311837d03fe1f0c19887cf03f61a6c2ee85e90fa50cc606986230c0e0ea41d380730bba17a43d141ff83fe213c3e741ff81a6075489487c106fa188c30381d307520e9c0fd85dd0bd210bc3e941fb81a60af4144839d069e1eca0eac14701a61f5c0fd87cf0d0607520fdc1fb109e1f120fdc14701a61a140eaceb90fa5074e06987af03a607543eb81fb0f9e034c0a386831d9e1f4a0fdc0d303aa1f5c76781470fa61ef434283ef0f89074e3d780d307520cc40398edb1d9e07fc0a387d303a607ec40a41d38fae46643428ed903a61f12198c7af066221dc17780d307b20ea400e910f074243c476c832283f7034c2fa85f10b7e3b3c1d48edb00e600a400a8ec90b960d3c3ce81fb12a2168440b434383763902198c3d9002a008c00e8027130e26042cd432f893a2632191cedb0b390aae19582aa86030b0c169822e85c33c6407284b885bf17e428842bb80c24a5215ac3db10a90aa6120911e853b0e9c387429b86fa169213cc1550a5d09ae302846a840b0cbc191420387c64a02100c451246507f61ac8a0083af0f2c4a741d586fa09e20d8c0f524e1057e718919a825301747a04127823e4d6208bc3db241d034e3ea814701a6045c0148015003a009c3e986910f85045e3de83ef022e051c34787ce822f034c0eb889881a73a0c08b80d30fca20fa08bc14701a6211206ac15d0961034e0a380d30d021f52069c1470716034c3c080d3028e212c1c583ef0685034e06987e510c9034e0a38699105a0354069886f11064cc42e089cd02bd034e06a8117105a049c09481b107de148c43387f52662170430d862f149e2734403885710b61f7c42c883510ba0b7c10185e501a6180c1fc829d06d207f20d8c129028e1a5c1d483b1111a16644488e7d103504a60a386970bd6293c09483b110e21fa43fa888681ab20b40a380d5036239f40ea83b107de219a0eac1470d2e0f644f387e503aa3abc094859c83ab217c403885b0b2214a442e41b1828e1a640d840d5905a051c34c80d5036321bc4418e7d02bf057c43f812982521f9a0afc8090b2614a44404127874a0e9c2f681270922107a06ac84f105a051c34b83b11042) (ReplayFast.packedGroup 6 0x47c226824903411de63bc8e7e8fa7048c09084b08c6303544fe44e18c6213823d7c35b05d60712184c3090c6224fa3d3c45d0f4d194e31d87d2834306843d9463388ba1eba0d0c2ff0341138631983e086070ac412a91f5026a1adc27086e9206a0c0c32983628d6f0ac435b4a7f89ea0e8c4774a738c8613ec8608a730e4e0f4c9134a73a27a430252ac055010a42cc7a48e8d04ea3d347cc820f015d294e0a484511df6135c7828654948302dc0154a3d8072490403c40b181621fca51ccf811aa923a612188e8946f415c50480c88b1319942c444eb843e13aa51ace7b1d5a39f47388d4e850700cc1414a2785fe289a512c7330efa2292510c8c3131210dc218899f0c2e25f24f7c13713dd28460189076940300048ee49fd98a6056462849fb899227da09ec457027a37dc70091df243d27e62d9829893ef0fac227811d0f1248aa141c4fb050643024f7cf331c02491c0c3423785960b2402f85ee828b05143b48009046d27ae01989e7881a40643d0478f88960fac0ad8ff70f1d160602783e30f420b3c8258580935b04ac0df49a789ee352a4d2d0951d110d261a4905493431d543b890f693332904522831314a5263628c8a8a930b056c90a498189ee378a4bdc15724551b4620d84130da120d60268123071a20d472f494f871a093c87b87730dee3cb24a6c7711e791bf60798824866b1bf419a8b1e8dd7420c338862d07c10aa637582a88b1309a42c4477f8896064e2d781928b1315147d5877f0b1125065298a211525224e7388b7c8d131a2444989410d3e1a345bd494191261a245968685165124fe4488a55010e0f8249dd06b20450d4e1388352872b497c1ca48a58b5a4912403d2e1100d0b8e5de82e28b0f090c2c3469b9ce21a6a37ec6971149072e91881ca842f1bf410b43a7810e0e9a14dc2e70535164604185930b2a1644050464b80e6192a214c4291839242e2728a3c85c7053c17145878b52161a304c0850c1105e6043817891ef021c81a83e0831319d40c448f3816a1fca40ec5c30ba21972400c2c505aa08ba037c03905a60b04112917300de3fc224bc92b092e24b213fc747088109f613e881d0ffe09fc400481d850e0a04407427d9022201413e881c863f21d418f48eb91d6357c6e081571b2523ae06a8d3b02b234ba34ec5d313a22792078c0f1017e45cc71946938d2623ac34b869d134923ae4b0868f12c522ae22c8a388d373ab473e81f48d2b1a5434d48a99f164a4497c869f134d1fc64cf89a30cf626823f6cb6916ce1a0458d47d98fe21fb421e87d8802302d400847b792be253418c89a08f631ee43d8828b0f991e2e4af87b713410046008922c8b3f167c3c5869d0d16269a3c5c99f0d0e268a349c9a1133e1a4c4af46a193fa27ec33d89f88d371a6c3508b2e872b1e2c1ca8a54914f24ec4538b6b0d3a2c7a453c6970d2a1a3c58e48a58cfa1a5459048a3a3c20dac97d8960913f06fc7b481c48673244c19c8910913b2a545468a7c87130e2418e48998482018a41fc219107d22564b989710cf625d241fc063064f4a448f0431b864e0c6c55e4327927e0c9c4a3459f92be2584341896485bb20fc16e85370a66266218fc98704e6167a10cc31f04320c64195893e870b0e241c2859e8fdf018c3f78d1c91271a2474e8b650d0e2c6a3f7c12119c10c563f887ef086e1f62102c315154a0814581831b16190c561c5831515491ade053804326a6033a1ebccf307ad08d62068234812f012c1f5901d0d6e025a005c241001522463198308911f1e2c1ca830891132224528488d807a46aa445c389221d222653f86811501221e0048e5e9107012c8e6470b8e1602723c4c6d50da61b1471a878891030e7c508487f843e3f4a11cc2ff047103b602182b1028203b4717415d828603cc01c8457014e02ac700923702b908e6120812102c208e4388487b871e0a423c9d02110620ae451d4661840e08aa0b2c03901e61e4c095866102ca138243ccf65219a1d3400192d48e2f3ca438b8160828f0b1c0a340d582b60352438c04f10e121de010886090e7095441280251f6d065e0b181968f031f143c041a3872613440d14871a50640b2437c3e308461304858464589821912436d0fb1ecd21ae133823f234d219e8108ad708c6171428848658446087c620485f9d56213a42ec66b09b9216e05480a708c52166311865c8f5b1eb43e6828d0f71215e04380a70055215628f884fa69a16721b4c22302460e341b4482f84ae20ba1b8c2ef06e1212e04390a107c121162118a70907f243c4858531122120ee00c8110906b4c143584831859a3aac765482f8a0e394a416c241198520a62a382551309209615881411dd92086108851c903f414c1f0481ba47a43ec8fa41cba046107420a90530a0e072a40bd32d1ce92056079921e901b038433448098836424a403c71923ea48f491f47fd8832234c83645fd883217f44a047fb84aa4a7a3fac43712e104be2269266822b04bc18281148fe7004486347d58a961f52201c40308491fae22a83e08fd31dac79e42ab84460aaa3f3c0ad02311f962288f051ea91f86188838d073e292a3efc38d04823c7a1efc40707bd1f6e22381071a651f5e93790d88a5f13d429747d588b60f823e9c64300c5109e09084268f9f0e7c3cc89528f8b116c2a783e08f871b648ca45838b06)) (q (ReplayFast.packedGroup 6 0x1b6139830502fe311c66c80eb044601b484d40d78b42153409a90e11036035a0bfc27302fe0244182813521c22eec2c28d170b42035c2a6881a860b05fc13988d3029e10647d1827d8122060459a8ab3115a088c8b48e9311bd09ce0bf8f231a3205fc1398f2319b2055c5a18d1c84e7075c20a8de10bee0f2c7918091014e04d487090170c2648f409a80a707e20fcc25f8ed509ba0dcc3b285a51da6211c615417f82fe09cc13e8d0d188e33648ad81570d5638d479f427d9a323434623803122b6395c3568cf70e423be48fa4273812214349a18305154906466d08a1118dd05fe0bf8d190122053c2868190833b16146d0419199ba16147f08d1f0d7e2ac43b086371a4e0e4c26985b70d4505fe0bf818f8cce34320bfc091029e14340c784bf0ec611441008ab10f7e104c3278b470cde05fc25b91e51dca0b2c531819d12f105fe327814f006e3bbc769817f05960b4c05280ef12f209cc06382b1032208ac13e476389a61324691418f812214340a7876308a213541008ab10f7e104c3278b470cde204c25b87f923ca3b94531818e902714340a7803702fe204c05280ef12da0ac406347f98826114401b84b70ff2015c2f789789027193c0a780371dde05fc16580a501de25e4063881305620642478c8e711db23c4476476381221434048818116d2055c476876311ce16d4478c3ef11e12da62c28cda967b199c66b450d88ae4b840c38b3d0a19160e78d86430b0615724bdc157089a25ec1f387888d7b3f8435d86bd0e5e3c749159255033d2d9e1cf891a96c31b5c0cf4785881a11dc3c2874c96b704bc3a7897a96870e4c5a1493784c223a448d48479146211c49b4b59899e2b72204c40916412d362698fa6968f13542288f4f2359285e0ad8423142d2d0e2da900c967f0e3486b4b3d89aa3c12540c03102ae4aca32ac3ed0b0a34822e5c04f187a2a046214341829e1c6432a8ab0860b2acc59a80eb00624aca0c3c08708ae04dc0538df7212238042e58187060a477c16b897901960d0491447639a461d8c6704a8782ae056c6368a871b010f1621183c48a1b1354043850c966b312461e8763889e1d8a456c0eb11592a061f38a80950b114426a84191392080484385f11d6e2a1425a866b1f852a160728a4d1e31091e27b824715092cb62628d20964313749a040698b6201a2588c76f1cca3e1a587c0eb00c921b62a7854d10d92c1e2628d0e960b18ec3078b4110c217b476a4ad395a641d2581cb79112e25aa2fcc4c5189114363e28457010e25e498e44458b0a32a206bc08701ae16843e2854d21f5035e7a98045014e16842a6850d0bf203348b48b6f01ad0f161e287310e92111257dc4b11b6a08e46e34a378122044e44681331d0a4c7c8318aef014e04cc01e81e1146e45548ef811295eb04cc8314af1871a3622577d31f0c651e9e05387a689bf09dc4a884de912345ec6f083cb261d044e09980a70226224490c4009801231a2576c13d02012bae94f880920bd2ba622f846122e24402573cfdf1f492b8e16b82c501f5035e04380d710ad2b7646188b707de22f22aac4f50aa903f614e80fc95b7460459c430383960c0a2f3c0330bcd1eae03087aa8f5f0e643d741e182660782566c0ed1fa128d601c8a34957f0f8c8694a9b9cf62a6a452c3db26950f961f288a4905316e441448d9882e2362167c3e3059d078604381e08fc3062c3f0457d87ca15f21e0c047078111b62d6846c949303cc0a18a49159a2b224fec4cd13f925ae2f68658901b41ac738832c81af035c02f46fd8dfa00644b5411588c2045202cca9b101a032200bc03b1bc20f2c5b880f312d6400c03f801700b21984750905d057e0ba433c80c7254e05047c285bb04c62afa569c6bb0e5e47524cfc60f0cca267c89589a2959f140c20e8f52938f146459a8b3f086e271a566c4db08a23c141104ac98b76307254dcead20d6032a147c38d04960a3a498c3110316055c47189cb126112ee831917b0796075c6f081e9097505ae0b58a9a958b161468b4ac38dd64612560d08d1a452afe7e18abd96fa0814031416b87da2af41f2816b0a320f942d684d50afa4c046614abd8b0e332a559c15b02ae336a004c11d001101a6017806893df115c4f74ab189aa20ca552c5851a1d01b603686ba954713547d186cb10652a868f384851fd928965128d14953f108c5774a9b87da331a512c38f1a0105ae512816a8bcf087c27c85e68443136c2288c1d23d23bec44f8ebb0c9501a6307806882d73e4482a8cc880d3088427b8069193214ea0b3c4d508a246b425a816b1dca3c640b38a4d210d2a6617f8b0694e74814671488782aa4aba371c123081a29ca221c40d08851ade09a86b68bfb053c2fe43c78e5e0f1a2acc6e30ab1051613381450dc1076644381d8952b1b043bd46e588ba0f820e3c21f038e08fc3724a8d92a2097c111822d145d2a2e4a8825f044636e2005cd5d1c1237bc0058d908f57088c116890e836318dc1b24105813a00340d8410188ae04dc3d5400985fe055c08286b921da0024003810104751cde39b8c9518f6047463547378fa61cdc63b47cb988e048462144d7a1561c2a0e0c7cb0da906862a181a08207021422891ef0bfe040a0b3c1491c0904c609884d702ce449c0e08efa950304740ab90ed0f961ae24fec60f15f524fe16992428343) (ReplayFast.packedGroup 6 0x313468484cf0c8603ac8039195071a093c0918b671ee6344c36a826308161574279832c82b7038c05d800907da34946268d0901d60e34127813d1a4230742d186ae827b03ac264815b20ea41e40d240e381760024071813d07da349468d8cdf1a12133c5ad413d80123c8c1f68d250cce344a077c3ed088e369404c8e2481c702ec00483ed01c603bc6928d1b1a12133c321824f024604f40cc8476827b048c1c687550eae1c5436c8337110e45e2077c0bb0201038e05d800907da038c692813d1a35038e07780bb012200dc05381371bee187c4f780c711aa038c827859900f103be05d800907da03bc69280e9099e34240918b3f0333102c20681d71a2504f668489851a4103be05d800907da02440778d1b08ae04dc848861f1c021c7455840bba3420fb400480bb027a346c1f68d2519be055c1398d28832b11341f38187809e3fe20b9c26711c504f609a8e8d02e6487c004813c82e704d491e80a7010e00240488187032a0dcc3b281731d1603ec44d82ad0332010c372855109de139c0fc419984be254426f891b050223e20cac0910012061c8aa916904f6477c13383ed11c6056c6904187830e00240c8c3cb21d1061e91e8087017600240c386e90caa15443724187801247d409ec09104ce137a072c5b31ed5035e26484cf1c3502ee8d28009012202ec564818107da01c46928d211a5213242da88f08177053c04890911bee02ec19e8ed31562235205dd23d2122021c0a78009017613543728ab10aa213bc1a284e71f6e254446689230336246a05dc009012209dc0a784571c0237dc09e861f23be23544a8825f01ca4a4c05d80d70332099c4f140d7956a10dc55d40bb812209dc13389b680e3055c0ad8da280db1034141400980da0e7c03680710012035c319819501061f1432f879901d6018474688b5017645547c28219088e018c26985b51f4d01c6036839f030e06440368070832b020c0a68aa280e31e64742807112b23d8c2d985b719710646004806d0c66418c0a68799073e06441fa89590b46134c2678d9f22c238820c8c00900da0e7c3cc9063029a197c31987cf22f6020c3e28f6307de0c3412e8a3512c21a4c03182190a6207bc4ad418780da0e7c06bc06d0f3224da038c4d3099e32ba005c15319aa2342004c06d0012061c00580d7259e3a1407580711c3206740c7c3e70dd901c6048818107ee0e340c7815700e1063e0c78d9a82ff3c748ca40d78012002c0bf80d700da0fdc0c3919f0321035e0308e11200e035a0bfc06d00160fdc0c3800901220e940c880eb00c23844540817e83231c0c6c985b30935061e004800b030e06540c887fd1a2d065600480610a2d0646030827c830f01b400583f7071a00240c381011a2e401c687418781220604559807180c223947ad88ac80172b4c004c00b001201c42048187196206546454187801201c42048e85098a1112038c00b00da1dd413180710322322c116821f11f101c600580711a3e065467c407180da002c3ba82630012075c8e58f2300e20e340488a1708463e0c55a4071898a340a004c00b00da061c0d1800907ee32c46508c8b049e1b8c6548cb11942322c27d8091074a0604636822d0746055c03840098016061c0d1806d012213240ad8009191a111c651803313ee31bc1d28cab0246406a0d1c06d0122418c0d1811b029a04cc68583a3030209441fb8279099e15544c088eb11dd09e67048d9b02ae29fa128c4c902b616cc4764187801601b43ba8263030e31240c8c09102b623847c1891b071a310a0c3c06d04c61dd40c88d1f00da02442628d19020206040c3419180da06442c283f719f2343c68b84cf04a1064603682630eea02440808181030e33e46878ab309f6284c2078a1a830f056c3cc88808017002c0c8818708121614658419180da002c2238187034632c4651919f0992056c4fb8190834701b42239063029a04cc0ce80991c22049c70c4187801601b44748261030e34642628d1e830f024457680910302068c0ce400b80da002400584091d0a063c222400b801201b4005818f088a1ff42e5400b9e46063c562400980da061c005919f0486002204cc15713f5002613380091e4e3282004c2670a86056c1f580990d721dac73780091925002e831814d0266063c04886670015061e0368187031f1e3c1fb85b3129d061e036826104ce090c048818f030e040416382c904f2060450741878122061c048818100da09841218b3d0347055c470417f8322365206bccab1c16284470c4071843e282a036d1a102fe068c03684cf268a01c46258d2701d6088c30785b7060a25c2038c17f034601b428b80d70b4a01c407584cf00ca33822d2cc3d189e055c13940d78122029c09a83730eca0bf40aa80d70f1a2e1228bc4cf08ca342c2fc80eb044601ac3558e35060a41d42d98d1e860b2b748b48e93231a243a0d1c17f00da0c1403881a2860b34448038c4a8347313c8038d1482ff05fc0eb840b00da1194182851719ba055c08f844d07ce1e240d18d268a2f133c2d291c30a2e1d322d2c07119c10c160eb8415083a024409a90e116420dcc2d282fd1c9e2f1a0bfc06d060a02440bf8cd71a224ca425bc44d07ce3fe20bfc12702fd0c160368465060a117435b89510746097c9938924860b01b458386670f7909ce08f8f870e9e068a0bfcb3d19b9))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7206bc63b0b62155a04cc783028a469c35d8529078d01962c98b47096a29341fe908680473a141f6800919de00240328099187e008c025809513922a1435585071cbe338a04ccf2300c9024e043845707c1019603285b90012008c30d878719e201c630785b7112d008e0048023096200244388cea80cb0024676866719cd008e048808708ae0f842a3850d020100261f6800900460264038809301de4c7c032849501ae049c2678b0f263e0fb40cc4127a63e0fb46fe811d0345035e6ce8c7106d23632032c3ed263e035c0ce819f01d601942628da281df008c04c807101260fb466f8c4d02fe346a049ce8502e501c603880091122024c0388009013206449a283ed179e2f2c69492610c1e074c133882281273c8c038c099004600241f68091024e01c40e780ef263e06640ab8e0d1bea133c1c688690125055e803815682ff03ac0c7415782ae0fb46568dfd01d6456c08e838d16c101c6093807100460024048845102e600f40a689ab09aa1efc618412780e2125404c8023001203bc742931f07da45ec83182570236049c6fa838d0335049e1f6817f024e068c6fe417fa40a3612077c02301320fb4077817380e20264004802308a24c0c26a83ed02e612e4715809104ee337c684815704ce0bfc511417381320244004930307da008c4e586cd012209dc66f82331a1103be68983ed19be049c68d4071804602640488181012209dc1f6807102e5026600492a301de00242a385b9228e024426a8281159e0264041931f0f8a189432e90db130e44442ba92ed1601026600480ef05021e1c26a80990b72151c011817f094e261c2cd890b0a3e15d440e8829045a0b720bfc78709aa16e42a3933d04da394c2ba82ab05c633540bf426d89fa4cf400f8045159e151c2dc91471c6e0ed451d866b095609b498842e3869e09e43d242ab84ba054a144d2a30427151c04183e10b72451c1eb8ad7007a08dc929885d10b61e8c10982111d5503be00492a301de0a0e74284dc8427166c2ce884f10ba084c107885b005503be00492a309ba002414080990b72151c4e4902b026603bc139428181321c040044099801216e42a3809901064c7c0e083e1254613742538a3b24a609f640e857481c72014424828910210266011809901c609ee1cf87990015038e00492a30012151c2dc802301c609ec12e88311476189413e81571d8509f667083930f723aec1d0427b80124a8c00480e30b72151c13c827b1ca615d41a787a50c4a034213dc00901c609e42dc8547147620c4312801f202e0e843d242798b72151c25484af07c21f7486d427384b6444212ec5b90a8e394c1ac857483c316e42a381330f26095488840e38012022404cc0090b723074004809100460604071814f0a8e2da40ab8099073e1e643fb83e081c7008c00480910302038c2a38099073e1e941f040e39e46151c2dc914705c6095432b85b90a8e038a0e7c3ed1b3a365c8038c708333066464d41c18a8e020c1f0906308fa4a8a0bfc81d24a612bc25586250f4a456418a413d8df20f82099ca3b1062443a077c0910046060400485b90a8e195c41491bf0aea08f42798a3b10622a1c3d485fa81c71e4c2ba409988aa16e42a3806b0aea11ec951406b94760ae445282cd1d55008e004809901de038c0208023117e04cc830906315de0fb40ce82ab033e03ac1f6813d00d600bc358817f1bbd067e1f684c5196506761f68dfd071a0972071c0e301dd04f602583ed21aa3e548328dea826f183c2f340ef8132021c00480ef027a04dc22e80a70dca15243ea8acf07da2f3c5e58c4d262243ec210902307ce44bc67e819587f21cd209ec00901de026404383ed027a11741948de10dca1b7429e85611ce2065493082c50c0e3c1c61c8ed316f906562498c18827b04f404c819187da2cb468d413d801203bc815909681df02641f6813d01de344c1f68d1b200e31320adc457010e0f84404832e827b03bc04c800907da04dc09e8d1301320fb468d840d0f061ae478d879d1a5104f622e83ed179e2f2c68d8d131a120c0c94d8cfd02aa00cc8728fe8826f026432a40ef88ae0024043809107c2152409b9091065e41cc870841310123a9c16b8b470c3d02ee2a3808707c2118431485b9014e04cc44780ba81c728dc00440bba4320e141a540998012151c04383e108ae18a4044c4dd254500261f680090176038c0ad8089032a0e340c8809901de133c09e81cf1b4904f609184cf07da093c5ad8c71200e46541398d9681df12541c683ed195a367470f870f01d604740e0819e81330e341f680ef01ae026412e8b5b027a368a0c8c0090176038c0ad8089032a0fb4831811b033a12540d184cf032225ec6d24191899e418c08d8b5b0322190c26783ed0f0a365a0d1c38d07da367438786bc833b038c831811b001202ec0ad8089032a0fb403880d71e86438c369419587da37f46c68195088d022607180bb02661e9c071803d026602240ce81a3071a056c00483ed0122035c12e81e1089209e465b813d1c4909e61f689850f6632cc3e1875684e7160c36a425d87da32b409e8e1a84a30e7c10c41a382b6038c05d800907da37f4223878f0c660fda0cecaf501c5066e04882771b2e21a44984199812209dc1c68c7104ce24c204cc3ed18e20264659415b9d0a038e0ad80e3017600241f68d251a36) (q (ReplayFast.packedGroup 6 0x10c2828a3f056207bc8888ebd13a241142f6419f9c6e0f3426d85b90a8e03cc3c981e1147620c409981bd02ca02e418e884d0fde27443ec419d8fae0b7c06541918c1e16dc548417f8b72151c2cd8ecb221d05ce18386a70c8d0086004813f004104268358e7122b9041e92f848907c1025e226812124ed00860bf8021020e002426c80970446349c30785b7021234642668173268a2b6a0bfc021020e002426c918f012e32e43078e99195613349a2898e812f05fc0c885b50446025a0bfc1070012013c0bf90f31a3a12dc670419b9212244421c8433087e241448391e5115d066611185b3012f090c04b4191820e0084004918f02fe43cc6238c3d0b6611341f38199189d06261e98112830f1714945417f820e0084084ce990011041e0838d1f0312041c010810919620f2c8dd8e268213041c0108c4b1bc20f2c0eb8e7123963c3c69341078042061c2d983e7009e041c0bf84651bc20f2c8dc83f31a46183c31d819102122d020c3c10707d6112c0c341998c76214a0c8c80d1f4a21dc5a0850912d5059e4a68754820f008400481071a2e16cc1f3804f02ce05fe6248223048646a20b3c3cb1e6d041e010800907d6059c08391d5152a1cd2083c009188e2e145c084db020e21c461e41678796075c8dc8f371a3a183c8e5893282132dc476a4107810e43fc049854d11b1034688d8008812b2d4441e8b4e804302540108d0d0012034426c8107188a0f341118d15099a183c52e8e7d1671041e6888d0d09b23454266863b0c1e041c6888cf5264a0e8c10f8a791cfa2d7a083ca3516d6026432f4021812a0344133800910fa446c68a8167020e183c2ca880f1046008412f40d19a1e00243d087310ebe042468684c1266a2afc66b815501a2343c68684c1084648947f583cd08be2cca068cd0f0212343426084230f421cc43af83e70896127c3318abf02aa024499482cf0a7a4cd466b80091fd6117c068842507de25a2084cd0f0012136c68a87a10e621d2400484c7123e102c87f810919ad05ce53d8e7d16c9025e133817e812b025c0b9804b012a1c0c9aa8d18812b00c404a86ab1ee905ce04b81731a3e06268ea87350d82220a0b9c703012d04962d18c1c812f025c3338cfb00664c8c1d1821f0f8e049468c8fe90e4e1a94693860f0b6e14ea092c0092236168c69381070c1e347c29d91090f41044e31d8f3a820f446c228859302cd03f6393871f0d4a1cac3d08cf910fe348a076c63b099a28b206ac40d0012062c22589e70b02477416793350f42108c00186430c8218e409285410e5a0fec367873e812f199c62580090122025c1338d1902ca026466e84470472349a04cc0f30086050407682b1104a4bc40658a3f003217342f98a3d072e0e0499d409781e6136c0a18fc9037e0dec04b8261143e227a04bc14308ce03cc02192b90562209440a89ed004a06242f2854d14a5008e0a0913280130fb40048097004633bc04c8c81011a47446d8409987da025c0048023013233bc0418c09181602446f083cb03ae0ca48bd82771466099c07e8dd123962a7a04cc3ed0012025c6e2802300120fb404b8cef011a48146d8402380120fb404b8dd50046044c640402381320fb400480970046375204cc00907da025c6ea86671b89008e1f68009012e008c6e68de107960fcc7388b051bb1025e04c8173009616e42a3809723b6397a04bc091012e035404c8191001205cc4178107008216e42a383e7209a088c3bd86ab203a1ae400186c5263e02ec3f18da8832305cc04c85470b72451c04b80230012034482686ab2306338c28381cb159e21642ba417382e603540048099012e20bc63a821f009e0f9c43585b7190505ce06a8009187d026604c817300120f9c02582230e76099c8d385b71bad05ce00481130131055e5bc8145a3022d02089c04b0446099c2d983d905261bc437786f30dce38d477b83d100cd026600480d5009e31fc1f382670b660f6404c4107804600240ab8c7a81ab025c8d7809701aa1de404b84bb01ab025c0048de109e633b42d983e70289025e00480d50106041c0b985470b720f840898c7904ce2ffc600822323a236ac12b90611a0a2ba408d88ab0962370439e8003012d044e0b980230012041c6df80d501224c24133811315f505ce004810707b2099c6e185b302e631e4111817f85261bc437786f30dce38d477b83d1203905ce08380091b8616cc0118dbf01aa418c1f38dc7222a0ea44294157a3a236b2083c0d50106008c004810702ae151c2dc914707c211240b9840d169205fc0c7d20518e905fe2dc854704ae41846829111023613cc31b823482e7300c63d8267006247441118dad012e34144558dc882af041c0048173081a199c5a48c7e820f035404180230012418c08d81570a8e023498492a307c212fc224817f081a44ec238800300661d346d48e31020e0ec20bfd2051b59055e06a81730046418c8bd8009240a199c6d7919d088e375c51a865f2366183c1c7863f165d03560048ce700460024674840d01aa2d2461f40d58012008c6748a73081a055c2dc854701aa33ac3c38cf1099a183c2db8b65169e225c374862524a503560278009004633a45d485b90a8e451c260844b23ba27cc08d815501aa3ccc18191c508c2223a0b9c0230012199c6e541578012199c67641278c7633c2077c08715d2) (ReplayFast.packedGroup 6 0x1fca15ac2b5137a2b5421e8ac6856b0ad44dd843715950ad6218842f137d0a7e00a8fde852b25544b0842f12ad0a4e1438977131610f445d4287850e25fc21b88b8850f10c421788c4850316cc2754017849e048c00b87150e261d543b78fe284e7006400680c684a71d743979054842b108c8e9904683c329540ea40f181e20fd20ead19f0f75028e785805520c600d40d4876700f101be2c380a300de07840ea81c71bcd07560ea81e11e9216b42bf927d0a32249c28c857d088e094c68c41e183aa01542bf8f490ece3db48558275042a07841398519124d09ce7a4857f00aa3db413a82d51bf63c2c04285ad04e60f84140856f07ea12a4433913709b90a062bf8f4900aa3db413a821505821d9c28c890d132a14d430c899c84e73d2402a8f6d04ea08543b385690aca266c4878529132d07867a4820f05920b5402a8f6d1e16021401c8a3d0056078413983e10ad202c2139ca3d016222ac786925a83c300e47eb41d5801235a4004857f04ee071c6a581d504ae331a0eac269122d03c674680551e163d240d690ab14aa467c38540a38b5a028c2c38caa814701bc0518269052a1bbc3ac83e48147028c64a81e104aa3a4462340a3871e32ba037c06f04e60a1c051857f1e9249f428c87671219028e004823d014501be004823d04e601bc051d17b198d01be2bf876700aa08f48bd8f6d17763d247858bb9014624044c1803900de075403c40a380aa15fc8bd8f4917722eec7b6821f19ee00e403c927d0a32257407882f1014509ce11e917d188d08de11b83e084db175c2e184ff1289099e4b585ed257508de15a8233096902ae2a9818b08ca197c1cf87991f5a02aa11ac5d308b608cc17084b48467116c31583e08443175c2a8829c82cb169c4cf415da3b230fa056c15d02c9007e153801f015a40d440f4211808a021c7a982372141079e33b89a307163b1c895869283c3071c64441d9908248d20e9c4cf034106fe28c85ad0af906662a2909c826f46547a590de81fb08740178ef70dbe076206ac24f13f1034663f8b8d1716151c42540bb8b720e42055cf8f00c502464558e5280b304ac055404fa2e23412025d31f007a223412b80ba804316e47298ebd2221005e1c68643066d003e3fa89688013002409f83ed001e013c02c8009027e0fb400780170042013c5e7822307ce2b3c02580910a0e072c684827704ce090449a88fb234e14c44e68938809f0084007800907da04fc62683cb03ae463c8e5906b1a42108c5e48d288043003c00483ed01a2013c010840d1691034609f8d12809f013c010800f00120fb409f8059a3a233f2027c017001e00241f68091011a346c0a1827704ce34a454d860f127100860078009027e0fb462680590012008409f800f07da344c67e804f081a259c2d181371a51016601b800901e6008409f800f07da346c6898cfd09b6050c52480331a52016427c85b7081603f41d9404f8042002409f800f07da344c67e89eb1a410086004813f001e0fb46268009027e0084232809902ca003c1f68d0919be099c11c8d2880430024079813f002e003c1f680911a362f3c26d81431f9206fc1108d2904ee099c84a8d21098e108c57c4017809e003c1f68d25002e003c1f681991899005e010800f00120fb48c783cb03ae472c0e980d100120084007918f03ae102c6f083ed002e13cc6908d091a36093c31a8d28802f0024010800f231e0f2c37e801681a33c8c010c021009f04fc00440218042003c00483ed1a262f3469280d11a3607840278d2109b2346c6898d29107a3acc30784cd09ea2d7a068c00f0b760342010c021001e0fb46898d2503ce084468d404f809e0fb4007829f01a90846694860f0421079e00783ed0042079c0044211881a18ec2668b4b20d62daa0f3d1cf19be21c469081431065078601083f483a725a42118e248043002426c84db001e0fb468d8d131a4a3484694863b0b01003e01087870042003c951419d8ba2188c92940db8cae11fc811825a801f002401085470b72003c26c819d0122017c09987c70f9a14c43e8405f80be38da064c5b90a8e067a02fc5b909b2151c82088a509b604cc02f825d103a494c28f82cd221d017e2a385b909b6136482081331ca6229493483cb0bda03248088fbd076e216c1aa88570422031c06d805e819313642dc854702663d4a007c0212546008471b81d3004200242a3819d0b7215d488883cb076a3ebc00781b90f59003e007801f0012033c06489cf0f59074e01085470b72002426c8575033f28ec418831c833b002409f80210f0e0672071c0e3033e1ffc145880a839f0df418f41a3a38e0c1c323419d804216e400489670042067495140c39d26030a0cfc0e3051a0a1c40c419d804216e42a3800909b606740958141036e067c72985751d9a4d1c09e801f001e03340f382dc833f00240ce81410042136c2dc819f20423af4139419f801200840ce81410372136c2dc819f0ae63af43d885ec833f0084004819d0b7206dc0dc8e370a8e44440f781e9033e28543d683e0833f35241e6419d8042002426d85b90a8e067c43a81bb033a394c2ba89dd069e4d1c065419d8b72151c43a91470346408495b8e95130e166c272819c837b17cc504419f804216e42a380910012067c2ba81cf037a0e144458ec50c8d073e0108e37001203cc1e641a38b72))) (q (q (ReplayFast.packedGroup 6 0x4c7c64e83ec82d712540c5804b235e0a22098c54701060f842dc914701c6125409f804b093602341eb91af00a2084c1f3822d096e087426084031089038e0718131027e3a141f3413181c604c4073415983820222098d31f026205ac0c5804b023a0562098d31f026205ae74284ee8263062c0258131029a4a8c2c484bf0d8504c62dc931f0316012c1ca8495030204c40acce850b1104c60ac89da81cf025474283f881c70254073931f027e15741fd812301c6166c8318c9d0bcd039e09f849508ca0222071c44b219d025604a917c81af020c0428004812b095c12c81bf038e137a033d1350935014e46d8e6880a304fc1b9402f809a00c41c68f5900cd001602884210b6600142c08051084211dc017843d09ea14bc20687270e4a1dc4732818901ad00be23b860f000a16042668051084218ec017880d00a61424581814512d621841f7888480a70cb47d2809507de22140298b6a812b225c5b28b790bda27a2029c5f312d5014602984930a8e16e4017809501c6394c12a84fb00a215541ca82ff01ce0f843e388030a6620da073c02f00a6124c0718e5304aa001402885b9012a0e542a3857507ba04c42e280e7027a259c1cf413180a6124c2dc85470aea189c0178e5304aa001432e405180a6124c038843d000a160431480510825039e01780530926394c12a84fb0b72151c2ba85f50bd211dc2db838f13322ca429a8b2281c7014c2498547005e0c0c23884ff0a0a23dc017850509fe0c0c0298493012a00142c085470b7215540719111047a09540f784fb072a048417f80e70f02104c38b847681cf20ac4018837063e14dc760883881c700bc0298493012a151c2dc80430ae6039c72e83e103e6038c14d831e81cf15542b9802f008611c41818053092602542a385b91156073c07382b11d4613ec2fc8a2681cf00bc0298493012a151c2dc81f30392217a04ac02f00a6124c098863700e210f42dc80050b02039c20684770b6e183c04a41318a8e16e488881e90ae9039e03880050dd2014c24985470b7200bc073822510a9039e02984930a8e16e43cb8ed1064501c602984930a8e16e4002802f2046141c4148575033a4042029c02f00a610f419489c50911014e23b80050b02014c24490df0e4a1d2439386a50dea088c20685ad005e183c8f8853b01d203ac27985a510e613ec2fc826910f5014e0388477005e28d401c80050b0216b42bf851904ee09a402983ef13f901c60028581081a0eac2d685190afe09a413b8af715fa1ba428d40538afe00bc134857d04ee13ec579825504610016232805300e20014244804d223630741fa84770b4a104c25f860f01d60f8c1e24071800a1224017822300e239f404c91b7101a104c1e6902880e311dc307897108ee183c00283cd2302131c26984131d321692002c02f00720014209842300e216e42108477098e183c51a80e707960fbc21e8b5709ea10945af85c524a1039e4308b3722624a340734071800a104c211802f223611dc51a85a50c1e16dc1c98b5d1652298c215400589aa01c4210824308ee026430780050b4a0e4c2698b1d15b20e7c459834d156100168c7843d026200142aa40718c3616e423b809900e1001627a87910a86090c73780050ed21db4735872304760eb417f840b040213ea056c5b922090266835883d210d00be0178413084602b421e837d043e02640eb83cb0076472c52d911d166e183c23b409986fa00bc2098489032a4752017c37d005e071c249402f86fa087c056843d005e12248c783cb1faa169473884770726183c5328371162900be1be821f00c200bc116809908420a041be40ada40a0df204cc5b908ee1e1c0c8405382d6124a028c40d0982112c18285a70846191c00383af013200042d2904720261cc40c687490885001e21183e3081a1304225871f0e4a1cac3a087491cca411c1e18abf093e1104221846f000e014402983750c3a178417287050e721c1c27185bc8133480c244840d0982191c21183e3089611941d583af00660df405680990aaa048427d40ad87560c0c2389225015a05541be84a1006643743ad46478896280489d4641886e24aa31cc25504d918d62fb864884db09b457587190a0a1802319c0850bc9187e2a190f7089a430a004c009147117ee00489a68bf3002441645e780121f022e5c0090fb5170e00488508183002406045a780122e822d2c009197d16760048c5c8b37002462f4599801235a22c4c0091a6116160048d608b0700246a045818012331a2aec0091ab1155e0048d2e8aab002465e4541801234d228bc00918a114360048d2c89f7002466144ef80123552275c00918b113960048b8889bf00246a344c58012315225bc00918a512d60048d448937002469d449380123332244c009187511de0048cce88e300245d14467801234ca222c0091ad910f60048cc488430024665441380123322207c0091add0fee0048d4287f300246b543ed8012354a1f5c0091a710f9e0048d3c87a300246b243c78012358a1d9c00918ad0ec60048d3e8753002462d43a58012357a1cbc0091acd0e060048d7086fb0024660437b801235421b9c0091a6d0d2e0048d4a867b0024630432f8012357218ac0091a990c360048b86860f00245f5430580122e72181c009173d0b8e0048be885c300245ed42df87d216bc2c442b7856e) (ReplayFast.packedGroup 6 0xe9a07fc0ff031f023461f40ff8b72151c07f80d10aee15d463a81fd026e096c1a2825d2389034625b862f08be11842a98b8d171603448b8818f18f105f64338137187d03fe0be80ff096e151c2dc8085033d05ce2dc84b70c5e151c22a806a81ff05f425884b70a8e16e404285750bda320c0b980ff0cae31dc1cf85b705fe0e3c58540ff896e02142dc85470aea17b40be8173190615dc258862f08c63b3412a80fe82fb05f425b80850faa151c2dc8353061e12c4641821504ae30fa10acc75042603fe63a85b9045a087c2db8a0d148a0bfc07f8c7704ba2782109c4b7010a2e345c588cf03fb481463c417d896e18bc2dc8b8d1716394c4558c83045a31d410f85b7047e28ba073c67302fa039a0f0c99312ea0fbc4d141cd940e2cac8d98ae483830bfc30f419d8036232c1ce822f1ee20d1c83e41898b76446a09bd2cf026e4574020808b02120c4404181890a8e16e42ba85ed14510626020804b011604dc8ae80c5082a2b3c09f81090622020c083819d0146006c02e852103124bdc16882c7140617742f68218833b04dc8ae8041011602dc0628acf027e3a0473f8891011a04241888083033a0fd42b88250837f006c0e68816833b1f5411683ef0c2228c42ba854910420cfa09bce7f1122023411681090622020c28185690ae615bc82083f507e6285409f919f020e0674252839f0c2204da0cec13f010639fc2b490410ade0fd4020808b08fa13720cac3e3042904e62968537164d04de09b8295051a1eda09bc50f11fe0c644894109826201046ad813111220424031410ba156026c38588170216083c0154109826239fc020808b011a020c1169089026e04e41fb81090b7215942b8856f0dd641048ae8e81090241ac1f78dfd09822272084c139011a04c40209089045a022c04183f51dd20a14084859f03230e1c18e4139809602340989089045a020c3ea8aff02120e7c09c83f5183a0a14567865d16fa12ac31284af0b2d04de025808d0262422411680830afe16bc09b83f70faa2bfc1cf81090272250499782848273012c08480830faa39fc2b285710ade410474083ef0a264cc425980a0826f012c09885af0afe0234844822d1cfe020c24a86650dd62a4c2b7891922ba2a24547906b0a4e2a5a098c083026217042e8854b0faa06441fb808d0bda0f8431681390aea16e40318137045a42240e086651512065442085db0a3a2a5c2938a8e832b296450e8611152d04e609c81308323152c12c864d0af604e6046902082633a1404a40f18a8e18bc04f88a50d520672051c4d71ce9025602580950a8e4c7c05180f115fe02342488191011a4224116890302624d3c487413187de018c1cf813881474c7c02580950a8e0fdc09880a3037e06520e7c7470eb906fe0c5808d0a8e03c40df844b011a073c1f48b31190903c62a3804b22f6159407841cf8096078464d41bf837e07066fa92051bbd06fe030822d044623d40314195811a151c0c8cddb038e37f2051c3f70a8e028c0c88dfd192a0c8403141918a8e028c0c883f68147012c05181d4832304fc6da920318ed04c6883867901cf0e1c0504095810602341f080950b8a175c14e845f0262039c0c881950a2215d442c9252833b3aac2ba419581060f8404a829d08be04c4073819107e604dc1e6419187ee175c2e2804b011a16e47668063026e19c411690890a22130c0c683ef1232184459d418d913a176c4444189902e016c0c185148263012c9778d5b001a1c2c169813125de05ae26e83f4826316e440b40e78106025414e808d07ee376c07385b900c60b7c6fe40e7811a175c2e28ecd0a2215d204ac08307c202540738137026237f464a808d079e376a098c08307c20254098813780963c2483180551e92028c52a810f09ad04c604183e1012a039c046822d211204c41fa85a300c604dc1cf81391b7636d46d4853918ed04e63cc84d114a104de025812d15fe118a098c04b01060f8404a80e7079a04c409684d908c504c6041804b07c20fcc03186ff011a422411684dd09520274050925d001a09d40458e6d057e07f430c833881cf012c984916b1ab604e40068463013a12a48a940e380de32b204ac04b1c6e4a8c2dc808307c2467c231896704f2484404e404f8a3e2292025c04f012a020c2a385b900961794314896707ce162498f84ef071a0e5417f839f128d012e027804b1d0a0e5a027c0950096013c98f813f07ee0ec40ac83a901c604dc1d240e3809e012c04a813f02b20ea41d8931f07ee20bc41a8314809f025404185470b72451c3ea8629053a259c07182e1009e4c7c02883950b86039c8d792050935039e2dc89670a8e020c14e91470faa0b8402784b7043a259c1168a450b6e12d2071c095010611942a383e101c646bc020931f159e2d142dc8547053a1f548a388cf04fa1772071c08d012a16e44b3862901c6155c98f83ed072a0e7c1c682ff161616dc1e840e3812a18a404a80830a8e0f8422480e30246434443c850c81c74c7c1f6920509bd02560258095060e103c171931f027e2bbc2ae83fb0a82047407183c726260fe42268095219e166c8bd8257240a0dea071c095027e0fec98f855d01060b8c18383d724c202341fc859b106a0dea025c0950096039c98f813f011a15741fd837b024620d4723859b0bce418a025c0e3026205ac0c5804b0aae)) (q (ReplayFast.packedGroup 6 0x5642cd8cb3010a13242db86eb03c2079a0acc1d101360e4c02c85af02b2021437581e109a6079e7b18b1a83c33a0c1cf834f0fe105660ac81e683a3004c94a41a183160e7c0c0c255038e3242043c5ed1cc1016602c81bf01fe18a402f808301ae186c623811f0a8e16e43c38c4f072616dc3078b29140a0e7c1a891b30af1016602c80130e01016604380590e01021e04d8547075238dc95184c909ba0cf404985b7010d05d63bf8c4c82c302141f0415f8106046c08f8fa118790346184817506fe0282043c3a9030218c44764083827e020c04681d11d0a32240b98137002e042404d92ff233e3194120836c810704fc04d8e852342467c01e8e6d047a020c02f873701a2021c223815f05fe1c440b08cb881a3026c02f84cf0342034403140838136017c0418c95071a041c17f8c9519560e7c32f8caf0c7a2c320eac2ff1e4107460e8813f03aa042412592ff026e078438080e283c3026c09b8017021205cc1b6919f00bd0756041817302120c44703810703aa026c1cf838d1f1a017a0eac1370d6907360258004837f2bfc0d1c13f0009067e3218a4714860c4c52b419585de2b44102418f9896313c2da86e082df17a432c4159867a0ea4332859a826315bc1d1410d9a460434713813f1d0a46846e980ab1c3904361c0810d026232d4691815903a904c60868dd31a463a1409b808d0262387441a8dec821b04fc69140db87b644e40b18019014204641bf92bc80e3154c038801701b638e4116810d098a0cf4307821f072624447418900821b036c71b8071002e04dc71c8919045a3134432918881b732e41c9860f12a63a0c4b84089810a0f6c2cb8233097901c6038800500e2312c71b8919011225bc65d40899c6e24640c5839312a6280c1d082f305de0fc471b8085167615842b683e10dfe2252043c04b0b3901c604183ab00be062c0388cb90726021c8ce8447073e041c54c4087875608b41d1914d191a13e452f4071831604c418887ce80bf017c0388c3d010e31bc046813118ca08b410f87e0810f154c0388c3d0316021c6358c730c760e4c8d0865f073e2c5a038c3cd00bf017c6378c7303160e4c2da84d300e231ac31d8c3d1cfe3fb411e91b302364684633865f039a2c7c1f787b507a611d2038c0710a2e02148d840718a2e31b44d2842300e231ac043ce85187901c663984d30726062c23284dd187a2c6473f91b31fd9017e09b8c3c80b3016431785470b72021409b80c91ca6036c2ba405980260222027c6630329004e009817315fe04dc6244013809e13941868013010e125402c83db0892115c85084eb00e216e42ba863700be130410891cb0816108c2378b5516a61d44298827e80e3013c02c859b08920d2202cc04f09ca0c340098087092a41042a58549159e0164053842b2621013e24a8013021a021c2dc85470c5e032488085750346065a009c49502e6004c0278070802705cc24a8085223616e43758013025f2e6c5cb84c7025d004e0b98085223616e448c807309b605bc0be83db08aa114c84f8f6700264bdc819927e82fb0214325848a82df021420b84110c6a18040df92f6809f013c3174071821a01c20b2c4db1dcd01c609b8070825f19942d181e0821b04dc6268c4f0cca131c0b2404f95ae16e404f804e802f4a540cf817d194a07f464980bb0b46327c4d08017194205f46528ca7098602ec1d98fc1025e026c622812d18d1040e0b68df9013e0e640a08795055a4a3c0e280cb04e6274473a89e90df5005e00b821281a3090c2a18b111ff5005e0c78ca302fa32941d9831101a2168c1278103193e005c0b784d902da3e247bc845d02360704634401781a2063c0818c9f194e328c2d183b30136134462280170792123a081c17d194a0344653838f0622063c1d980850bca040c26a8451154600542c6839f0972043450c8f8d18d1034610a8c69031e328c12483b3183a327c0af874d01a204ba10ac18f1946150c1d98ca71f42459408d82fd1e41063e0be8701194905f61d9819f00de05f4622818f079231a41348239194d063e62283b302fa067c0378ca107d2063c651853f0b52093c71e8f010ed2026c0968fdd18d1063e6508c45011a063c643417d988a067c0378c9302fa328422583e9233a2cc4643417d876605f41e48c448427324c0fed1a11889067e7428c44831f0b7c653417f85a6016c40b417d988a31a4742806f194e46846498269047105ce0258488813703fc63e809b1902320c33284c70136320407f8c7d096e05961f484230a32415439987310efa1d7c24f84a307a60554877858a829b026c64080ff18fe31f425b817302ca05341fa41658136320407f8c7d07de0594641417381fe31f404d8c81096e02145618c82829b24644d292c881ff30fc74684b7079203fc0aa91a1029a12c463b82ff0236026c6408c7b1fce0aa436440ff896e0f24258809b0142027492e800d1cda08f413a8387235a31ec8d0809b1902109c63b409b987e467c61f80ff01364d4207fc4b101fe31dc17f809b18fe150c61f919702363c8464140ffa33a30fa068c4bf07e9026e0c784b70c5e11242a385b9010a31d404d8637187e04dc1fa8c79097e1aa4019875318f5026e63a84b7013618bc2a385b90aea084c0b9817c813712dc2a385b901fe0e1431480d10aea063c63a81fd02fe443c84c90db0136) (ReplayFast.packedGroup 6 0x53656b81608267048412481c082630b0c842412d81ae19e431587ea8257229c34a812b0d321a44594412b8d2a2cac34f8b78824b0cd43f6411996c6274a082c003025a05aa07fc00300b605c404e40fd8a0e08b2055c0830155039621689b081c7230c45a828d115d03061e480028113000c22e816102ee12f40448383241102ae98680028107000c041827108ba05dc0b0808901c2046494d83088133432478c4083800605dc0504067a2ea000a02bd1fb000501460048ac88097035c2e982208013002400e804b07564d0a025c42900050076001801d1d0a347c2a182431cce3c9c8fb8012803b16e488d8e8519d500260048dc9027e345a004c1bf09620eac6748dcf001200743808dca803b150c2da8fc51b5a46748cb8db702360752004c003037e3d2400482651e4e372a004c0030b7206fc1fa82791e15000e0e68002800b04cc7294003803a000c06b8005027e020c025805100121f1402b80130796075c2749341262e40441cf91b9088a189445140578006020c2cc800500a200241a5821f0bf6093409f83e701fa1bcc90b844480a3001409f800301060f9c00e8409072e004c0758ff51f65009e05780b30919002600181bf07ce166406b8005233a05e42778589073e041c1c682ff0012197c586401d8006007404181a307cd007600280270b660074009818b000613a48bd8e85065e13bc27a838d073e111432f800909a62cac072813116490076001801d004f00140018098803b3d8435687211cd20014742832e8007001409f801d0006004c0138051093616cc2678f610d5a3c6c3b58fe307da467406086e080a3009c00e80030026001409f80671cd21ca40408f60804f00740018013000a04fc2c187450b09000e00e8005027e13a4831919f0236009c2c1858508ce113485f90cd0e9a000c71885ca804f00148bd823d20c6046c8cf84e9003a04fc0288653004d014624d83ed03a6155a013c4f515060ddc2af80270eda1134391852f0aad009e2af876d0ede1c8c732852f08e6133c24d401d800a007425d9350803b0074002813f00ae004c02883eb004e16cc7f6919f0236070425840518b664674071805080af007405591a100090076002813f0b06007400982231ebe1ac478e91952342111a00ec005027e160c01e84e922f60f2c0eb8de12596111c731841500ae0e3403f911d003a2c4c58a8437138503962d8860f146a197c0ab406780ce160a025c04b07f2161c2cc4065983a1354228806481c713dc2ac824681ab2df4426831c81333a142cc408584463ecc7ab80d481073a1400240719eda173c73a402d81324bcc0b1812b020a37e200bd31b0201004e0418017188e00b40098c4b0a8602140718071187a405408040718106004c6258543002e311c071863700e231241f1844f07aa214c3af85a30406446c0a640e380e2020c62483e3010a004c9148c3d089e0f543af8203029a136c93f40178106004c6258543048601c46248b7f170602140008705002e1da40728f52805b020c0098c4b005a010c0228c411f36005a04dc36716b902160418c4f0106004c6258085188e01c4624840b0f3616d4071408581360212000c00700023fa2071c63b02cd026e04180131896102c27a83ad0e4e1dc40c740718106035c0028b851702026c623845101c600544bc80710106026c0928c4680e301c40df80ff0106026c62390870c6e3e8c08d8243000a18cc29e855b0ede1dcc38986f702b2310c1c687df1ef60cdc9058c3c82b3020c04d8201188d04be2e092ba823b05dc3f3409b8106026c62740e3810631342c38070813701c42d981bf01fe18ec30792590fd21e7a042c419002d01c600980831895000600082ce80bf001c297405989c20c3a009c12f00260164071805f0b5a020c5c282690a8a14641f2857d14561ddc62180010e423fa40e5801680bf01640418c4c8027004c04d8059025e017c1c98799067a2e645cd8cbb03020214136405f8026026c0978083189e05640ba860f03260e7c62181970aca01c4049811d00bd065e34d8aba8327020c5c08b8501ae18e20bac08317022e1406b812f047a05d20acc08300260164626826917022e1406b81d1025e05640b98175848209b4621417395722a740b2c3791de648d2097c1e10341004e0b98059032e0594009801708ca016409781bf010631346248c3d07d21f2c206819882cb04bc0b1812b01a24712097c1bf010631240df81750cae05941ed845308aa016433881931c9209543fd9207025e45c20c9c17502ca016422481e11922064c64741a1810631020bac0590342038c041817483c3020c02c81c71899065e07180130d6902660b180a124ba48bc0cb407180b205642b280990342026c0f3859b1966021426583e103c20fbc038845709b9079e02c80990342020c624866501ae1bac4b291b311b906860418c4e813305642b28059010606fc07f85a101320cf465d863303420604005409982b206fc2b2857100b2079c228863301322ac41f0859b236609a431041e782b206fc07f85650b4201c41f7805901c613440df81e192b246cc46b415982b20fd20e8c5b70b5a32ea0afc6330ad62ac20acc159037e03fc02c808309aa038c62785b70c1e0e4c0af81d103c1057e0418005037e057c07f41e1965246cc50241d19d063d8a0acc083189e01640e8809b0726)))) (q (q (q (ReplayFast.packedGroup 6 0x21c011805d1d560eec2fb83f107e600ec00981370a0e063c0598e7f154246740f7816105a2301c60281ff17fa0c24111819e82c3035c1f98023077617dc039816107c237741f98023026e141c2dd416180060fcc043802300ba3aac09b83f1077617dc283818f01662a8403983ff15ce116c26e41378006021c011805d1d560eec2fb83f107e600ec009822308d2058423c80b719d2298428c8cef0b72063c6768cf10c76299a05bc13726a1021e0018023077617dc1f883f3013a0554043846902c211242548479016e04dc7f68ffd021e2b5a05bc03b00260fc425f90b719d5021e00183f30776021c0118e751ce617dc1f88507016e063c059cbad0165063e06b848312d502de06b8e7f1fda078c52040b38006008c28380730076004c1118ced14ce298428c8cef0782049c67440878006035c7b680230bee01cc01d8801008208b40f481eb060208bc0f685011cfe0bbc20080b70bba021c1b284e1032a339201dc00300aa0f2c01d80b300f9060600181bf134a008c0c0818f120601047508e93001f003c45b418f800606fc4d28023076a063c0208ea11d2608bc1778669050e0a541f7828b1311060600181bf134a008c0c083b50306063e4838905086210bc4578e7b1221060e0208faf1d423a4c15a418192063ebc48e417781ae46c2061c43114e1011e8ea91d91a41008e06181771f4a0fbc01180c5008e0cb40c18de1067e01047498180831b33bc5bb8cf083030cfc196818109da2884292920c83073ab430b816c82ef05dc6f0822d004603149a2833e82ef05dc06140c5800649f48f585208187000c6f080c31002181401183f51232004c11184988187000c01183f5018a37840c1818d023224ec02389190026088c24c87970082030c568819d224215c412a8309107d06360018919002608b41118909122a12647568e830c32184441e88fd12020b6c2ef891303f60cac1b7418381ae000c375823501cd05060a080028303000c77290c92395039607289b282ff10ec21a8a6881cb03944d740718006035c038416d800607e483e81c9102d05060fb8f71102d04660bf8002818b008c2dd83f48187000c0208023102d0106001805d041239d2011c0d70006378408c80c3008203140b6809f25460c740a0822d1cfa0c044008e93045e011c19681c305de058c0e280b700b2008c06b82ef0d960984193819500c505060a080c3101a378400982230335050606180411bc24a8c545801281d30b0416683a0818b035c0018041018604646f0809f254626944e48f53083a4d144b58179018a03a497e92d3064e050408640c581ae05e49518f53083a25ac9a28013018a088c00189a5000603ac678832702e2280c1d082ef087e10d453b417981ae000c1c48191014105c60018327031a280c8c840c58006269446288bd086622ea020c0030186046402083f522ba3fb4039813f018a120485686091e6a0b5c1688182818b000c7f680c31cfe04fc8d9811b22ba04648e583f520d616442d1823d013e04dc6f0801300520c9c08680c5028203ac8d092cf0962375c0e080628283004c06284c10446066c74988bc818b373c264918a8187030c09f80c31fda4574242811909b9030e08c89c909ba000c06b8045077a0fbc0618f53018a10744e48119028206e40b68309063a4d140b8896b04c22af2061c0c302ef0fbc81e40c381863d4a0a6c0030a9a0532061c0030232030c2e8854f02c2229431689870a3d030e00180d702e204646f089c9008a105420e84dd0c2205b404f831d02f2118c02c83e103023d1415382a1054a031c06181bb02ed0606400826a82f3000c0169149206105c606b8003023218bc2a383ff08f245242ba84dd005a04f208cc003010604647a98015037e37848358171026e3a040208e7f1fda3a3c04f90c913d24d441f78415236603140ba854d02f20af4117924e82f336cc3d18801030105d606b8fed2342041c0df8e7f236618945be821900c505c600180d70232020c7a9906b09aa00540df8de10026011420a841d077a0fbc04f8171017a031415589e902f2200411782bd05de3d143128b7d02e905e60df84d501060aac0a9817905460af4163924f07420efa0bcc0032192027c0bc818180060bec2358f4506a60b620bcc0d7000606fc26a80830556054c501834d074207d41628f450c4a254424b817482e306fc4d5817107de41ac16e417793d2097c1af8abc82e3000c864809f0f2e20047498ad11e8a09cc0b084a9013904667a980d7023207743f241198006035c81e83b7010606fc835841d023204dc0458e7f07ea46844b580c523661644083883e823305c46f08083207a0edc83581bf002605dc08c8ce90c1e13341118a7c8233378400984d301d641ac6f0860f14fa2d7c4eb88650a5245a40619269023105de6788d1d19c203ac111811f099e277c05e89b282e3000c06b8de1010640f41db841d082a41ac00a81bf002608b41808801113605c405b82ab040e25ac11782bd05de21b42ee8f7d02ee3b74193817482ef04ac0bacd2719e234742d980eb16b105c600181bf1bc20c0444d88010f2e08b400a89ab10da17747be820d15a209cc1fa816780063aa473a40b38006035c966803b00aa44fc6f081d705aa01ec72281df0165056623e81a90cd103d607a802282af035c26a8451046d05160a28687162d) (ReplayFast.packedGroup 6 0x4a07bc0f70025069e113801280ef01dc009407580ea004a079c0f3002500d601a8012806f00dc00940398072004a02ac055002503c607892a28247048c0eb41a3831609ea0cdc35d157903be2b980ee8047307c0114159890205620c7c5f3031d04160608104814b029c0524145828a067a068c0d1020d03f607e82b28077159c01d4181837e09e20b6c47f037901ee02a807a80fb015403e407980aa01e208ac05b0229058e0c587ce82a3139c2854145839a039a061c4a7095e030c04c411d9d5a41ac73d8e711cfa23cc06640fb80b626b206bc17b03a902d602c835e808f046404381d502d23d3416a82c102da02d40c040459b8e44d46eb403b89ce2ab2016c975250a0512011c1510059005601d8013008e08b41118023002a2412011c03b0026011c111822d00460ed44814015881600ec0098047044608b400a818b0046068c8b4817101f63aac02282f9121a0eec488852b02c61eaa023c03b0026088c00a818b004613cc0758fb30d661a9402384cf01ae14ec56e860d22d23a4c08e8e63121e058e1f7819a823b008c279803b0026088c00a80eb1f661acc35280d70a76183c356876b0a0e1b8469340d7802a00ec00980eb1f661ac478e8047232a008c28385b30b6e111c8ce8d26808f005401d801301d63ecc355872b00461404284818b01ae4b3c0d192df15c640d4050881b014e004c08e931103ba153c0b18046823b45548ab9131061204720d1c03b00260054075802303463a8445b88c50d8e0ed446088b90a5610e456e41a38076004c00a80eb044622ba06bc0150076004c0758fb30d661bd411180230a0e035c0d18cdd0486485c67041a3802a00ec00980eb0446062c0118e7f1fda46747d788af22aa06d47428af11201035e00a803b002603ac7d986b30dea088c06b81a31cfe467411e921700c5068e00a803b002603ac7d986b30dea088c01185070346346412192171a39068e06b80150076004c0758fb30d5a1dac01184f3192e008c283844717862f1c0d140d7802a00ec00980eb1f661ac478e86b30dea088c1c68241034e0ddc14c40a5803202940ca406588a2100a013c0d7004d00b606b8064800700b400141e181ae0e220efc71b0005042e00180d70215028e051800283bb035c270405981ae0162068c0d10005039e073800282bf057c00141d786da000a0eac8170005040e081800283a747e400140db81b6000a08ec11d0005074606b87d482fb05f400140f18006035c07841cd81ae08ca0e5c0d704cd070e4d280028193035c064410781ae041a09ec0d70279070606b8aa28377035c2f241a381ae17f20d0c0d70cc1067e06b86ea833b035c36841998b22000a0cbcdf90005065638580028327035c36e419181ae0c2a0c6ca030005061606b829c8307035c33a418181ae196a0bfd139000505ee317800282ef035c3254175a4ba000a0b8d2fd000505a67b6800282c745940014161a192000a094c129000505761378002826f2284001412781ae079207ec60300050396908800281c31d0c00140c381ae17fa05cce07000502de06b85ee8167035c2f640af81ae173a04fc09f0005017602e80028143035c1f0409d81ae02ba02ac055000500ae06b802a813302840014089813a000a043ce750005016e0b18002809f05a4001404b82f6000a00ac03b0026088c00a803b0301005601d8013004613cc00a83f50b46012c111804f19de442c0ae404f81ae016c0278023002a0fd4039803b0026012c5d682351fbe116428382230a1205dc2c9880d19e225ac67484cd02e1016e001805b0076004c11180150046013c28383b5134a021c05981828097000c00a802300b60ed473f804b134a008c01d8faf010e088c009404b81ae008c01d8e7f1f5e013c8ce8fed002a0fd42d1850700b60ed40098235018212c404c84590096164c032880d030a46cc1938dd70112373a04cc0690446021a00ac0d70006016c1f78023009e141c28483b5077200ec04c84d5219225ac40680150c16038425584ad1e323a6c050804b00064324041826f09620abc06692d316fa33c46eb8dcf233a16cc044c13300c5005602d83ef0046013c2838509076a00ec00980b3030600541118ced0b6602da00ac0d70006016c0118089009e02640418015101a142428384d512d60fbc1da8e7f1fda07bc8d9817507b640ec0618b7d01723d72061c003181e303414f408981ae016c0278099101a008c284850709aa25ac1f785010076004c8bf8089031a39fc7f681ef236605d42a8862b16fa41fa05bca6d14ea10c421789b5149e2a42059c23d1cfe090c67640998006016c4d283ef0046013c28383b50076004c141822319da10142d98a750486060a027c0b7009d021e73b85eb149e03940bf80c314d501a600180991349013e01d822d0026088c011805b076a338c034804f07de16e46788e7119de183c5378709201d013e034803b00260134116822300460fd425f804f22fe33bc2d6898c809f035c00184fd17522eb42a388cf0c5e494c6758449009d01a602d803b0026338c116822319da16cc546803b0026013401183b507de33c4738860f00d21c24537405b808a000c1f9807307e200ec01183bb0bee021c02e805b1d563b94059880101fa08b40f48e9305ee063c73f8ced026e0f040938ce8826f271c67741278486049c49640b38006)) (q (ReplayFast.packedGroup 6 0x6bc099c03700f10116099814b037e01540bf8179028e040c022806f1a3501160df8133029601540bf8179028e040c079803700f201040df8055011205540a6840d00aa02240aa8169037e012c0a88bbf1a4204dc236804519f1054643781cf123d05360868d2904a621ba0a5c18b027e03b2099c02d0266062c0df804b1a3203b45e28d1f17822f1c02a8169006e03cc03c8041026e001c0228f2519f5040e02a808902d2073401a81030115051e2a385b9029a494a09dc553005904ce2a9818b026600b40764133a49a0732096c03701e601e4065804105d208aa076c0b7019a271407641059a32480c68f40ed820a03b400a8083025a422c71b412da26a3462082c0ed0106346a076c465002a480c86f840d020a422c39387251c6e1dc473280ed0219044e01884cd0ea503b668f824301d9033602680b719d600c4823873501023dd205bc031016e06fc8eb8cee816f125404a800921be1c9473287270d4a10340df84b1089a00c41118cf10c1e13342db81130a761d4c67684f30c6e02b2048c09102f502560338026809701cc1fa80730096446c2ea85c705920b1c15e82cb05460a8426a82b90c260e840668055012a02dc0ca803908ae4b5c97080d7090e098c0cd40cd80e6012c88d82c709aa0af416583a10b8e184c15082a7019a303406a8487090604b2066c0730096446c16382bd05961b6c1d080eb023a038a04ac055006a02da03dc08d0059012e066807b009600544f880730baa171c15e813307ea04ec04a8147037e06dc99586130525051e15e82cb0db622e40758ba882770a8c4a482a112860c4c4aa81b9066104ce0168bc3002a27c4039807b12fa16d45e9407b80f6033602a8037016d01ee00a89f1057a0b2c15082a702661b6c066803d00f62ee2099c13f1772005403dc40d1769012e00a89f105920af41508133027e4bc4065800d008600dc044807b035e2ed4025840d1771012e039897d00962412099c01513e20af416582a1054e04b2097c56b014104b606580cf0db600da08ec04100c1041668d92031a4103f601c80f981e601e204dcf4d03e9007604e911b1e6e062c0df80010312007404f908b01ca073413280af0892026a04ed11b00e606fc000808300aa073413285bb013e02bc2248045013a065a022c03900890276611809b87c6150c7fb8fef0e5a48ea03ec5950259011607c809a807f3d3403e402d9d0a4d4409f8015007e465c8ce809d01fa422c1f983f1033212fc08e80152116197c1cf8163002a422c016804481fb027400a908b21d102768cb803f00aa07340b4809d027e027c748803f00aa022406c81cd002a03f48ce9197073e197c082819501ee057430c8607025e12a405783f316fa008a097c607002a0c9c6078c2717f2047c615410580aa02240e68105021e02ba081cf4d035201e204ec1d51e9a083c04e807881ef03dc04dc1a700f1020e00a908b1e6d000611e917d002a21f4474809b04862f0c5e38d1901060f640df81031a3e2f145e08d250a8a0002041c01510fa090c04d8d19178a2f04474811f0106337469280670a8a000468f40838136090c68c84cf03162f1c00a887d11d2254411e811f19ba020c68f80ff0896010c158921f026a029c038803103ca06c43a9407180aa03dc038411f889a42e408f8155219e0154044409b802a23a411e809b07b2136c1f88243178e422c88d80730292038426d805502d216ec02c87af032d026e4a8823d048604bc68f84c91a4e1a6c30781c30b6e108c04d412f978e2f0c4748951037604bc2a68340825f08f44a8812f044606fc1ec8d250b5a09a47b086b30dea0a5c1c98d26825f06ec00a8055039a00e40b48c1d0b1e04bc0a881bc820f448406fc1dd03a5037617c86da80470fbc04581ad1cda005402a81cd04ca037406c81950302008c0a58063017a3c9c99c8d990266383a05ec1ad032a060400a80bd1c29036616180df01b2060c03c81db0341037609d8104817b06b40aa81950302008c6eb8e212172369a057c0a101ae163c2dd409780820752028c0ff013e0b62025c28d12a9009e05581bf004e054c66a80af0096079c0e6826500a227d43cc8cf119d2339411c84b080a3015436680888097009c0d18015037e33a467284b119ce025c31f8cf0804f02bc0df8451004e13540dd8f0501ba0144075804b017a497c083880911d209844dc41079766051c1c689c08097014426a80af210e057c057802700a203ac26a81bf11d2098408389b915562aa402586db08720be4557415f837606fc2b58107073e1e645538b0909a62262028c45109aa3c140dd801508ca06fc24a8ce51752339c0288009101233bc843817d19e216bc13482410ad60e3c0b940dd8376497c0f48fa308a2135478281bb0382057c40482a1062e2eca057c1e3015e009a025c04b01ba440a057d163002a422a013c45100aa073426a816102d23c1401b81eb01ee009c01280ae83d730740e681bb0b1e01540b480371e9a01e20f4c1bf073d031e063804303d1031e06580c7147e17dc15b81e984c21dd446641e7837e015401b81691e560e6c177807883cb0bc436d41e3837e068c1928ce483af0b0415f8274839b015404341bd9e9a05020afc15f038106d603e894b00250186030822e80f70184114401380f6004a03ec07d002501e603c801280ff01fc00940f981f2) (ReplayFast.packedGroup 6 0x97c06582f50bb10296034801700aa02240e681610096029405680b50173060495140b5806e02d412f80f702b902b61938b7d0952163c05040a5802e00dc0528327007e2df200bc037002d00fe02a8169039a0fbc01f40a580aa022401b801506b20d5405280ad095204bc00781cb014102d600785bf0b921962056c6890ae216ea052c00f0bd2185451f40a382f2003c26e80151152020c2f486151d5a3b5c1ac83450586032c13981951de2107a04ec055006e00ac10781d480ef01540e6816900ed024e413888b0131021626e8083810625944b1867f12b1020e04189a90d32264a041c6810d1a264203fc259005901f6009801d073e0d3c02782f305e201f4068813280fb01a4007804f05e20bcc531801509ba1a7474a4077801e13740cf8827057216542e08611025501d60078d0d19ae0484680401380e6004c497407382f201a60a280c30cde0fd40c8859509660262012c14501864a8a009c663004a004c49483ef1239004e33e86830d16004a032c05b107605fa012c923125e1a14346867f002724ac48d8eb91259003e0098077001e01a4029400f80ca004c0348e8500ee009408d800f00ea111c1c6802700e63ecc36b8f2e80ef00940a78065002600540078e851a221e640758015010a340203ac14f004901ce009800f00a6347a02cc0df06c500960128013001e01640b886db05ea01cc000822311f101ce02c8013004a05c436d82eb057e0b140f28e85001e01cc12f8719008601d403b8fa3014a033a03bc04b08363d14050809308fe02d203ac013004a05c436d82f5057e0b04162800f04ea0754094809915924afc04984e7100d01ce742800f04c1016602c8069802603ac032ce85004a03340094059802a004c84588b6804b020c009c037002606fc02a911b09b607340449095002e009403c804100b207140ac80ae80b3003c00a8013004a01e402080090722027482e402581e6004a00bce7b1cfa01e2009c055039a01a40b8801700260fc402c807500ca075403580a2802f01a40b8805502d202240e68015001e0fcc60e807500ee4afc73d809300d607542a68857004a005c0388e9708d501ae107885680d301a400984d5038601540448015001e00b4039825f00d600e406c819480e7003c00089291162248499c80e10c8101ae007802d04c2487c12f401389aa01540b48089039a003c1f780130b76163c0494069839a01540b48089001e00b41fa83f100ca070c034825f0072036403c80591e9901a60008923116210d4490406587ea003c0dd858f1591003e032801500d6422c03485b900e6458c0e1811900fa003c162815b0261003e30c86db001d01f600a806b00ca422c8b181c312d216e40a28975018a05d404c808911ce09d491a81d70036127416889530c3205341b5810c80d3020c032c06500aa05a40e6806b0b723d3403e406580aa01ac2dc807300d2195c0ea806505aa1c34049406982020154032c06b0b720224051806502ad004e95f8131002601fc01c926480cb01ac30584ad00ca01a41fe817c80d70fd403584d5021a032405c83110212195c06e8055039a05a4056927d038634a47a6833281bb135400a8d15223633c40188ac0819301ac05c83110212446c678878701aa3a0c06440d582160732064c0eb01b901ae88d80b90622042432b80c9019a134c06a8ead021e01ac092821725b901ae08780d50192446c05c83110212033407584d500d6037673e80e302320372087c0d5223603c6179804e81ab446c05c83110212032406684d301d6195c06a8a6303ca03c44ec89d50d1e275a078c4d502f22324462867b118d035605c865702562df426a81df00d702e432b878700d5034611183388193446c05c8657039a307408780f102c902b606480ac81730344025811701aa02e43cc818b073e005430c83f301ca021c0b480f124fa04b47a68900825b04e44af40d58172062c16182c107e60054072819508ae035a05cc0d101aa02e488d8c1d02f20e7c449810c822f13540dd8451210e3c1440440b981a202b406a911b0172307467540b9a23600541f980b9183a040e07280a281ab040c88d839f092a0344087406b81aa2df40ef866d0a8e05ec03580ac821f00541f9817901ca2df404387870217075c30c4103a2363a1467840cd802a033467340d187ea135423d80a1032615ac06840fd80ba01548908f7105d20182068d11b07ea394c2bb8651090e00541f980d1023203940ca81d505aa045a07cc087011200d40458e6d021603640bd810f03290386000802d03c23ab4308861905e641ac2f5883d057e04c46de826106120814223806309ea2b8455b868115bd016600a908b01ca07342c781bb01260652027c18d074100760c691908013005402284db2236168c0a580550112013c02c80f3006e050c95c81c51d0601e4020905d009605a4177813704360e2c0e6826501c211940c581bf13ca102c00081d5003a002461a891f05221bdc3a54059829601540228169039a136c9518f4d00b101f601b80f880b3052c07e80452236052c02a816709b64a8c0ea82d5039a083c0a681d70c3205a40708059037e01f40818147064e0d840318205209e050c0964103808a446c0a5805502ce136c95181d505aa07341078103009615bc12d92f70292067493c414d809619442b1856d09e205da0a3c0550112))) (q (q (ReplayFast.packedGroup 6 0x62c26e801a803f0954158893d06b6064c083401d801e00040028799002a062c1c58067026a47d426e893d02da028400dc56307e9000600780050f32010c8d080150036487c8fa85cd0006000405380151a2a349c07f85431cce01c200dc0050f32468400cc00f0006005468a8d1d023e338200bc00f0006345468e90b919c100460078d0d00a63462006c05500d60752002c005027e000c0078005008a005468a4005801a0c44008800501990046001800d19e200d4837400d800600546e38011002e00340078003006212fc6e784dd016e030420687d30bc612c200bc011002a468a008c011001e005c0168ce8802f005c0168cec802f00b400a8ba71756339c013805f19d50046006801100aa005404481550026339c013840d19d61914854886e8027000c00a808d0a450046001800f1b9d0036001806280170b3415f8060800b04240164003800608f4002800123c6004c06a8003001a002c00980110399004e0018073000a0034005801700060014006800b047a004c8be8021072601cc04180c31ec5004e0018073000a00340058013002f007407880d08027003c0018073000a0034042800b801e0054022800100160904084400d800a000c11e800d0002478c07e808702d2006a008c005000608f400091e300e6075c02788a2801b000c11e80050002478c2828073002e004400681f1010e02240ea81d7002603a442081ab02fe0162009c6130025005e001800100e6001411e91e3008227340ea8055023a0bbc4514011800a000c11e800123c6046400881d500323dbc7568017031a0b9c05f839d104a013a00bc073002700144514011801e000c11e800109fe141402e82d505820724043802b0c2607cc00f8013008a000c0008073000a08f48f18e91002a0ac4008807503b2289435040138a0a0b04309817505aa01cc002804b01d224fc5be88ab0ac20282002c003047a004c000801700ba0b5404f8041000a07240128140800b005c1608ed7000a03a40018073047a004c74880390b3e22a41f78fb101990096059804b008645c41ef8192802f003c0018001016608f40098e91002a009476a803b09fe005c8a3851d0c0a2ddc5e74017801e000c00080b3047a004c0128ed507e6005401d8005009645c40778017030a040a012ce5301fa075200bc00f00964a8c04884dc8027003c001801313060014010801700aa02240aa80150016009420690b902a2334c04a8cf8804b08fc0014021847e338a00bc00f0026000c4c180150016000431b80170ac602842248112802f005415d4013801e000c00080b3000a08f4736808f0212003442185ab0622021c817831a800b003c0018015008a04fc002800b847e33d2002c003027e002c0df823d002605fc02d81150032017404c800101b6363c13a85b90009004e0078003027e002c0df823d000219340098087011205a40e98017004215b40c983f508c606cc203812706b50086001823d0002004c04381691ca6006e02181bc802f0d5c0d683f5254615b404d4013800604fc005823d00aa006c00680191c0603d408e400b801e011411e80150cbe09140598eb11d7a00840fa9121012d000e0078017002606344ee800b008a005409f80250aa600a40018bb7001e0e6409f818d0096005409b804102ea06bc12f80cb159a010c2fb8a3e8007003c09f89dd073a034c4ff82f1000601d40634029827e0d341304025801e06344ee8025008a0054014834d0356210404c83f5017648d2014c18d13ba00940258029035e0bc40b8808902ea3de400c82d9069e0cec088820a8053003c02281bf002a032c07d89d11f7a0fd41c88565014100960c681b903660d0c1398088802f005c00581bf02f2228c00581bf02f2005c30880251cfa00a43c58913051a258a014c025037e05e43c586970cfa2592012c5c10b8a06fc0bc802512e625d43408952804b003c0df801501ca1864043817f0582118c0574017907a003c00581bf0026005c0148ebf068a019401281cd001e15c40c3813d0b1e072a012c00f0016004c00b80291d7e0d14032801500fe15c40228391030e168c0df8637027a14f42ad87690e5647546874017837e024c2cf400b801e004c03e800b00fe00dc03480171d7e02cc32e85e90b3d005e01b8069004a00f400b88a3007e1e2c73e80c3051a1a5c489403f80ee228a00bc055039a005c0448b7d015a00fa03bc3ef1cfa25cc4ba86810446292a012c07f004900de007807f09ba05e4012c09d0105002e007807d0026009400584dd00f2027403b803712b101de00784dd00ee005c193409d801e3afc1fa4079899a003c26984c71b9100de00a88630f3203b2005c0ab001601540e680370112027405480a300aa05a40e6804b04c2096c13a8f4d03a20b5403c91710161027602a8089013a028e05c82608017003c00a800b034602dc431402580fa004c05180a5016a009406280cd07262d32062c0150b6a030c1c980b71b85030e4b1867d00d22592012c01300fa02d405180250106228c30c825505820be483580c3011212a406b40c38032003417640b5801e00541ac8355016a185476b80cb04e60b044e8816d01ae05ba05ac00f014602d41aa8359014a0584454859f0ae2063c05980cb1daa1b6c17a85d904bd02d6007835506b205840258607004a188c0738659013e19bc2f985f105b2) (ReplayFast.packedGroup 4 0x1200ac015002d004600a80108047012c0da40038006008a01dc0030179003e007806e806f000c6934033800633c2018c00f00063472017c003001e388a015c003002a309a000c001034900a600a80031c2d009e0018d86804b000c67f4021802a000c6f2401f802a000c68a401d800600248fe401b802a000c09f8dc6801b003400780150006383c001800f0012373a00cc015001e03b4686400d8006003c68e8003001e00547078003001e02340848de9000201348b786b11e3a1acc37a80eb043a092c147802f04ca168c04c83f502aa12fc0d24007805a001c00a800f020a3442003c00f002a00b468880ed1a32025408f8cdc800b01540b48051001900060078003000a00543cc91a10016000468a8bd517a2347467f840d006600641d78067000e0432005c00317ad000600e80050f320004158838b00364b9c0ee800a8037003c00d801d000200143cc804b0316007c010856d115605aa010c2550562010c02591210f92394c023401f84aa0ac4021804b071605ec00f401b801e00740028799000209541588043009600541c589d100360244005816d003f064c00f9121008d002e97382550015006e007801513a20074002879900020954158838b00364b9c005c0df061e01540058f6e8037003c0028001003a00544e88fbd0142)) (q (ReplayFast.packedGroup 3 0x3e402b80351cda03640458553001e00ec951400d8002001c0018009000a002c07c8057006a39b411e8109240a048c013400b800648140124005801a000400c803901ee005c046800b000a005200bc017000600b47938036801f0004007802e800700340008011003e00d403d80210056008c01681c70052000c951401982aa004200bc265001900460038088801b00040e6400780aa00060008553005a006c00f8745000e00042a9801901d60042003c13b0003001c006801700020da40844001802e003407584cf003e437c39287291e3a0204000916f02aa01240444017802e006e076801e802f007400d40058096) (ReplayFast.packedGroup 1 0xc00480010066004c0164001800a000c000802d006e0094036803080030014005800d0002004400380030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26185 : (runProg 6 (evenMask 217) (s26185,get4 s26185 0) p26185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h24 h35 h36 h38 h44 h52 h72 h74 h85 h88 h99 h102 h103 h104 h108 h116 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s26185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4258,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),Z5172,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2100 121),Z6312,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7724,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z193 u72 72),Z4656,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u24 Z1206 24),Z5402,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2362,Z6791,Z2362,Z2362⟩,Z3268⟩,⟨⟨(R Z639 u5 5),(R (R Z4788 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1470,Z5596,Z1470,Z1470⟩,⟨Z2577,(R Z6982 u6 6),Z2577,Z2577⟩,Z3574⟩,⟨⟨Z772,(R (R Z4874 u8 8) u72 72),Z772,Z772⟩,⟨(R u91 Z1591 91),(R Z5954 u6 6),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2811,Z7315,Z2811,Z2811⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4408,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 Z1005 52),Z5221,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2170,Z6546,Z2170,Z2170⟩,⟨(R u57 Z3118 57),(R Z7841 u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4722,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5431,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2404,Z6843,Z2404,Z2404⟩,Z3284⟩,⟨⟨Z681,(R (R Z4805 u8 8) u72 72),Z681,Z681⟩,⟨Z1508,Z5737,Z1508,Z1508⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z7029 u6 6),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3633⟩,⟨⟨(R Z799 u8 8),(R (R Z4899 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6031 u6 6),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R Z2858 u103 103),Z7389,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3891⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4524,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z5348,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6717 u6 6),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3175⟩,⟨⟨(R u74 Z500 74),(R (R Z4746 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1380 91),(R Z5469 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2436 44),(R Z6887 u6 6),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3390⟩,⟨⟨(R u74 Z709 74),(R (R Z4827 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1533,(R Z5786 u36 36),Z1533,Z1533⟩,⟨(R u37 Z2706 37),Z7079,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3699⟩,⟨⟨(R Z827 u72 72),Z4991,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1763 u102 102),(R Z6089 u6 6),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2931 121),Z7448,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z4578 u36 36),Z141,Z141⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5377 u36 36),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z2322 101),(R Z6747 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u91 Z554 91),(R (R Z4769 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1400 27),Z5498,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u57 Z2490 57),(R (R Z6931 u6 6) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3495⟩,⟨⟨Z751,(R (R Z4856 u8 8) u72 72),Z751,Z751⟩,⟨Z1550,Z5841,Z1550,Z1550⟩,⟨Z2780,Z7134,Z2780,Z2780⟩,Z3756⟩,⟨⟨Z914,Z5084,Z914,Z914⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6130,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u57 Z2947 57),(R Z7521 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4288,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),Z5193,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2112,Z6342,Z2112,Z2112⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7754,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z294 u72 72),Z4668,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1214 24),Z5407,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2374,Z6800,Z2374,Z2374⟩,Z3272⟩,⟨⟨(R Z644 u5 5),(R (R Z4792 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1495 u85 85),Z5656,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2587,(R Z6990 u6 6),Z2587,Z2587⟩,Z3589⟩,⟨⟨Z776,(R (R Z4879 u8 8) u72 72),Z776,Z776⟩,⟨(R u91 Z1598 91),Z5960,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2830,Z7347,Z2830,Z2830⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4416,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1036 u88 88),(R Z5317 u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6654,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4730,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1329,Z5445,Z1329,Z1329⟩,⟨Z2412,Z6869,Z2412,Z2412⟩,Z3341⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R (R Z4809 u8 8) u72 72),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨Z1512,Z5747,Z1512,Z1512⟩,⟨(R u52 Z2651 52),(R (R Z7036 u6 6) u128 128),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3641⟩,⟨⟨Z804,(R (R Z4903 u8 8) u72 72),Z804,Z804⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6042 u6 6),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u24 Z2863 24),Z7400,(R u24 Z2863 24),(R u24 Z2863 24)⟩,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z4538,Z88,Z88⟩,⟨(R u21 Z1104 21),Z5362,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2276,(R Z6726 u6 6),Z2276,Z2276⟩,Z3183⟩,⟨⟨(R u74 Z507 74),(R (R Z4750 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1384 91),Z5474,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2442 44),(R Z6896 u6 6),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3447⟩,⟨⟨Z713,(R (R Z4840 u8 8) u72 72),Z713,Z713⟩,⟨Z1538,Z5799,Z1538,Z1538⟩,⟨(R u101 Z2732 101),Z7085,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3729⟩,⟨⟨(R u65 Z859 65),Z5021,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R u35 (R Z1789 u33 33) 35) u36 36),(R Z6093 u6 6),(R (R u35 (R Z1789 u33 33) 35) u36 36),(R (R u35 (R Z1789 u33 33) 35) u36 36)⟩,⟨(R u121 Z2935 121),Z7474,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4592,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5382,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2342,Z6769,Z2342,Z2342⟩,Z3234⟩,⟨⟨Z565,(R (R Z4775 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1422 91),Z5506,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2523 121),(R Z6940 u6 6),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3522⟩,⟨⟨Z755,(R (R (R Z4860 u8 8) u36 36) u72 72),Z755,Z755⟩,⟨(R u27 Z1554 27),Z5849,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2786,Z7160,Z2786,Z2786⟩,Z3810⟩,⟨⟨Z922,Z5091,Z922,Z922⟩,⟨(R u37 Z1972 37),Z6162,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2973 121),(R Z7556 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4326,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),Z5211,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2148,Z6358,Z2148,Z2148⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),Z7760,(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z300,Z4696,Z300,Z300⟩,⟨(R u24 Z1223 24),Z5412,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z2380 u102 102),(R Z6805 u128 128),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3276⟩,⟨⟨Z665,(R (R Z4796 u8 8) u72 72),Z665,Z665⟩,⟨Z1500,Z5696,Z1500,Z1500⟩,⟨(R Z2591 u116 116),(R Z6998 u6 6),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3598⟩,⟨⟨Z781,(R (R Z4887 u8 8) u72 72),Z781,Z781⟩,⟨Z1622,Z5986,Z1622,Z1622⟩,⟨Z2837,Z7356,Z2837,Z2837⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4460,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5324,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u44 Z2227 44),Z6704,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u74 Z488 74),(R (R Z4736 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u74 Z1350 74),Z5452,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2420,Z6875,Z2420,Z2420⟩,Z3355⟩,⟨⟨Z701,(R (R Z4815 u8 8) u72 72),Z701,Z701⟩,⟨Z1516,Z5751,Z1516,Z1516⟩,⟨(R u52 Z2658 52),Z7062,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3647⟩,⟨⟨Z810,Z4944,Z810,Z810⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6048 u6 6),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u52 Z2870 52),Z7409,(R u52 Z2870 52),(R u52 Z2870 52)⟩,(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z4546,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1113,Z5366,Z1113,Z1113⟩,⟨(R u101 Z2304 101),Z6732,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3201⟩,⟨⟨(R u74 Z511 74),(R (R Z4757 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1389 91),Z5481,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2451,(R Z6917 u6 6),Z2451,Z2451⟩,Z3460⟩,⟨⟨Z717,(R (R Z4847 u8 8) u72 72),Z717,Z717⟩,⟨Z1542,Z5812,Z1542,Z1542⟩,⟨(R Z2748 u85 85),Z7093,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3745⟩,⟨⟨Z883,Z5033,Z883,Z883⟩,⟨(R u37 Z1880 37),(R (R Z6097 u6 6) u128 128),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2939 121),Z7481,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z4608,Z176,Z176⟩,⟨Z1194,Z5390,Z1194,Z1194⟩,⟨(R Z2351 u38 38),Z6777,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3258 u128 128)⟩,⟨⟨Z596,(R (R Z4780 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1426 91),(R Z5545 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2537,(R (R Z6945 u6 6) u128 128),Z2537,Z2537⟩,Z3546⟩,⟨⟨Z761,(R (R (R Z4865 u8 8) u36 36) u72 72),Z761,Z761⟩,⟨(R u27 Z1565 27),Z5853,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2794,(R Z7166 u128 128),Z2794,Z2794⟩,Z3816⟩,⟨⟨Z929,Z5115,Z929,Z929⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z6236,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2977 121),Z7692,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4354,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z5215,Z985,Z985⟩,⟨(R u74 Z2161 74),Z6394,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),Z7834,(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4712,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5417,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2389,Z6836,Z2389,Z2389⟩,Z3280⟩,⟨⟨Z670,(R (R Z4801 u8 8) u72 72),Z670,Z670⟩,⟨Z1504,Z5725,Z1504,Z1504⟩,⟨(R u52 (R u35 Z2600 35) 52),(R Z7024 u6 6),(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,Z3613⟩,⟨⟨Z789,(R (R Z4891 u8 8) u72 72),Z789,Z789⟩,⟨Z1644,(R Z6026 u128 128),Z1644,Z1644⟩,⟨Z2850,(R Z7361 u128 128),Z2850,Z2850⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4502,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5334,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 Z2235 44),(R Z6712 u128 128),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3166⟩,⟨⟨(R u74 Z496 74),(R (R Z4742 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1355,Z5460,Z1355,Z1355⟩,⟨(R Z2432 u103 103),(R Z6882 u128 128),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3384⟩,⟨⟨Z705,(R (R Z4823 u8 8) u72 72),Z705,Z705⟩,⟨Z1527,(R Z5771 u36 36),Z1527,Z1527⟩,⟨(R u52 (R Z2670 u36 36) 52),Z7071,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3663⟩,⟨⟨Z819,Z4954,Z819,Z819⟩,⟨Z1754,(R Z6078 u6 6),Z1754,Z1754⟩,⟨(R u104 Z2888 104),Z7441,(R u104 Z2888 104),(R u104 Z2888 104)⟩,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4560 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,Z5372,Z1141,Z1141⟩,⟨(R u101 Z2313 101),Z6742,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u91 Z544 91),(R (R Z4765 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),Z5491,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u104 Z2470 104),(R Z6926 u6 6),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3475⟩,⟨⟨Z728,(R (R Z4852 u8 8) u72 72),Z728,Z728⟩,⟨Z1546,Z5828,Z1546,Z1546⟩,⟨(R Z2776 u38 38),Z7126,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3750⟩,⟨⟨Z906,Z5040,Z906,Z906⟩,⟨(R u101 Z1899 101),Z6106,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2943 121),(R Z7488 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4050⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4636,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5397,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2356,Z6783,Z2356,Z2356⟩,Z3263⟩,⟨⟨Z608,(R (R Z4784 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1430 91),Z5559,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u52 Z2557 52),(R Z6954 u6 6),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3563⟩,⟨⟨Z766,(R (R Z4869 u8 8) u72 72),Z766,Z766⟩,⟨(R u91 Z1584 91),Z5869,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2803 u102 102),Z7301,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3821⟩,⟨⟨Z933,Z5145,Z933,Z933⟩,⟨(R u57 Z2067 57),(R Z6292 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2981 121),Z7718,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4266,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),Z5181,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2102 121),Z6326,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7726 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4660,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 Z1208 24),Z5403,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2367,(R Z6792 u128 128),Z2367,Z2367⟩,Z3269⟩,⟨⟨(R Z640 u5 5),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1476,Z5606,Z1476,Z1476⟩,⟨Z2584,(R Z6986 u6 6),Z2584,Z2584⟩,Z3575⟩,⟨⟨Z773,(R (R Z4875 u8 8) u72 72),Z773,Z773⟩,⟨(R u91 Z1592 91),(R Z5955 u6 6),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2815,Z7317,Z2815,Z2815⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4410,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 (R u24 Z1008 24) 52),Z5223,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u44 (R u35 Z2175 35) 44),Z6552,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R u121 Z3132 121),(R Z7842 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4724,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5432,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2407,Z6845,Z2407,Z2407⟩,Z3290⟩,⟨⟨Z687,(R (R Z4806 u8 8) u72 72),Z687,Z687⟩,⟨Z1509,Z5739,Z1509,Z1509⟩,⟨(R Z2646 u99 99),(R (R Z7030 u6 6) u128 128),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3635⟩,⟨⟨(R Z801 u8 8),(R (R Z4900 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z6032 u6 6),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2859,Z7390,Z2859,Z2859⟩,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4526,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z5350,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6720 u6 6),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3178⟩,⟨⟨(R u74 Z501 74),(R (R Z4747 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1381 91),(R Z5470 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2438,(R Z6890 u6 6),Z2438,Z2438⟩,Z3441⟩,⟨⟨(R u74 Z710 74),(R (R Z4829 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1534,Z5789,Z1534,Z1534⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7080,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3710⟩,⟨⟨(R Z828 u72 72),(R Z5002 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),(R Z6090 u6 6),(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨(R u121 Z2932 121),Z7450,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4580 u36 36),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1147 u88 88),(R Z5378 u36 36),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2325,Z6764,Z2325,Z2325⟩,Z3211⟩,⟨⟨(R u91 Z555 91),(R (R Z4770 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1403 27),Z5500,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2499 57),(R Z6932 u6 6),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3496⟩,⟨⟨Z752,(R (R Z4857 u8 8) u72 72),Z752,Z752⟩,⟨Z1551,Z5844,Z1551,Z1551⟩,⟨Z2781,Z7135,Z2781,Z2781⟩,Z3757⟩,⟨⟨Z916,Z5088,Z916,Z916⟩,⟨(R u37 (R u35 Z1969 35) 37),Z6146,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u57 Z2949 57),Z7526,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4298,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z970 91),Z5202,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2117,Z6344,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7756,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4672,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1216 24),Z5408,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2376 u102 102),Z6801,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3273⟩,⟨⟨Z645,(R (R Z4793 u8 8) u72 72),Z645,Z645⟩,⟨Z1496,Z5659,Z1496,Z1496⟩,⟨(R Z2588 u116 116),(R (R Z6991 u6 6) u128 128),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3591⟩,⟨⟨Z777,(R (R Z4880 u8 8) u72 72),Z777,Z777⟩,⟨Z1606,Z5970,Z1606,Z1606⟩,⟨Z2832,Z7350,Z2832,Z2832⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4422,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5318,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z6672 u128 128),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z443 65),Z4732,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1330 u10 10),Z5447,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2414,Z6871,Z2414,Z2414⟩,Z3351⟩,⟨⟨(R u74 Z698 74),(R (R Z4810 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1513,Z5748,Z1513,Z1513⟩,⟨(R u52 Z2652 52),Z7053,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3642⟩,⟨⟨Z806,Z4910,Z806,Z806⟩,⟨Z1712,(R Z6043 u6 6),Z1712,Z1712⟩,⟨(R u52 Z2864 52),Z7401,(R u52 Z2864 52),(R u52 Z2864 52)⟩,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4540,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1106 24),(R Z5363 u36 36),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z2278 37),(R Z6728 u6 6),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3192⟩,⟨⟨(R u74 Z508 74),(R (R Z4752 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1385 91),Z5478,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2445,(R Z6898 u6 6),Z2445,Z2445⟩,Z3449⟩,⟨⟨(R u74 Z714 74),(R (R Z4842 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1539,Z5800,Z1539,Z1539⟩,⟨(R u101 Z2734 101),Z7089,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3732⟩,⟨⟨(R u65 Z866 65),Z5022,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u104 Z1857 104),(R Z6094 u6 6),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2936 121),Z7476,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4596,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u24 Z1154 24),Z5383,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2345,Z6773,Z2345,Z2345⟩,Z3251⟩,⟨⟨(R u44 Z583 44),(R (R Z4776 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1423 91),Z5507,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2525 121),(R Z6941 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3524⟩,⟨⟨Z757,(R (R (R Z4861 u8 8) u36 36) u72 72),Z757,Z757⟩,⟨(R u27 Z1558 27),Z5850,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2788,Z7161,Z2788,Z2788⟩,Z3811⟩,⟨⟨Z924,Z5093,Z924,Z924⟩,⟨(R u37 Z1973 37),Z6164,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2974 121),Z7559,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4342,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),(R Z5212 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u74 Z2150 74),Z6362,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7762 u128 128),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4700,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5414,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z2381 u102 102),Z6829,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3277⟩,⟨⟨Z666,(R (R Z4797 u8 8) u72 72),Z666,Z666⟩,⟨Z1501,(R Z5709 u36 36),Z1501,Z1501⟩,⟨Z2592,(R Z6999 u6 6),Z2592,Z2592⟩,Z3602⟩,⟨⟨Z783,(R (R Z4888 u8 8) u72 72),Z783,Z783⟩,⟨(R u24 Z1626 24),Z6018,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2839,Z7357,Z2839,Z2839⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4470,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1044 21),Z5325,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 Z2229 44),(R Z6706 u128 128),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z489 74),(R (R Z4737 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1351,Z5453,Z1351,Z1351⟩,⟨Z2424,Z6876,Z2424,Z2424⟩,Z3357⟩,⟨⟨(R u74 Z702 74),(R (R Z4819 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1517,(R Z5761 u36 36),Z1517,Z1517⟩,⟨(R u52 Z2660 52),Z7065,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3649⟩,⟨⟨Z813,Z4945,Z813,Z813⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6058 u6 6),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u52 (R u24 Z2872 24) 52),(R Z7410 u128 128),(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z4548,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1138,Z5369,Z1138,Z1138⟩,⟨(R u101 Z2307 101),Z6733,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3202⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),Z5484,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2454 44),(R Z6918 u6 6),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3469⟩,⟨⟨Z721,(R (R (R Z4849 u8 8) u36 36) u72 72),Z721,Z721⟩,⟨Z1543,Z5817,Z1543,Z1543⟩,⟨Z2753,Z7118,Z2753,Z2753⟩,Z3746⟩,⟨⟨Z896,Z5037,Z896,Z896⟩,⟨(R u37 Z1885 37),(R (R Z6098 u6 6) u128 128),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2940 121),(R Z7482 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,Z4612,Z177,Z177⟩,⟨(R (R Z1195 u85 85) u88 88),Z5392,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2353 u38 38),(R Z6778 u128 128),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u74 Z602 74),(R (R Z4781 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1427 91),(R Z5546 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2541,(R Z6948 u6 6),Z2541,Z2541⟩,Z3547⟩,⟨⟨Z763,(R (R (R Z4866 u8 8) u36 36) u72 72),Z763,Z763⟩,⟨(R u27 Z1566 27),Z5854,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2797,Z7293,Z2797,Z2797⟩,Z3817⟩,⟨⟨Z930,Z5116,Z930,Z930⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z6238,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2978 121),Z7694,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4360,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,Z5216,Z989,Z989⟩,⟨(R u74 Z2162 74),(R Z6398 u128 128),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z3105,Z7835,Z3105,Z3105⟩⟩,⟨⟨Z343,Z4714,Z343,Z343⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5421 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2392,Z6837,Z2392,Z2392⟩,Z3281⟩,⟨⟨Z671,(R (R Z4802 u8 8) u72 72),Z671,Z671⟩,⟨Z1505,Z5734,Z1505,Z1505⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z7025 u6 6),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3615⟩,⟨⟨Z793,(R (R Z4894 u8 8) u72 72),Z793,Z793⟩,⟨(R Z1653 u88 88),(R Z6028 u128 128),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2853 u103 103),Z7383,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4504,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5337,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z2236 44),(R Z6713 u6 6),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3172⟩,⟨⟨(R u74 Z497 74),(R (R Z4743 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1377 27),Z5461,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2433 u103 103),(R Z6883 u128 128),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3385⟩,⟨⟨Z706,(R (R Z4824 u8 8) u72 72),Z706,Z706⟩,⟨Z1528,(R Z5774 u36 36),Z1528,Z1528⟩,⟨(R u52 (R Z2673 u36 36) 52),Z7072,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3666⟩,⟨⟨Z822,Z4957,Z822,Z822⟩,⟨(R Z1760 u102 102),(R Z6080 u6 6),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z7442,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4568 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5374 u36 36),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z2316 101),Z6743,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u91 Z546 91),(R (R Z4766 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1394,Z5492,Z1394,Z1394⟩,⟨(R u104 Z2476 104),(R Z6927 u6 6),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3488⟩,⟨⟨Z733,(R (R Z4853 u8 8) u72 72),Z733,Z733⟩,⟨Z1547,Z5829,Z1547,Z1547⟩,⟨(R Z2777 u38 38),(R Z7127 u128 128),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3752⟩,⟨⟨Z910,Z5061,Z910,Z910⟩,⟨(R u101 Z1901 101),Z6110,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2944 121),Z7516,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4054⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4640,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1199 u88 88),Z5399,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2358,Z6787,Z2358,Z2358⟩,Z3265⟩,⟨⟨(R Z616 u108 108),(R (R Z4785 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1446,Z5569,Z1446,Z1446⟩,⟨Z2560,(R Z6956 u6 6),Z2560,Z2560⟩,Z3564⟩,⟨⟨Z768,(R (R Z4870 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1585 91),Z5870,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2804 u102 102),Z7304,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3823⟩,⟨⟨Z934,Z5146,Z934,Z934⟩,⟨(R Z2086 u33 33),Z6294,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u121 Z2982 121),Z7720,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4270,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z5187,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2106 121),Z6328,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7731 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4662,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1210 24),Z5404,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2368,Z6795,Z2368,Z2368⟩,Z3270⟩,⟨⟨(R Z642 u5 5),(R (R Z4790 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1483,Z5641,Z1483,Z1483⟩,⟨Z2585,(R Z6987 u6 6),Z2585,Z2585⟩,Z3578⟩,⟨⟨Z774,(R (R Z4876 u8 8) u72 72),Z774,Z774⟩,⟨(R u91 Z1596 91),(R Z5956 u6 6),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2827,Z7318,Z2827,Z2827⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4412,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z5279,Z1018,Z1018⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z6566 u128 128),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z3136 121),Z7846,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4726,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5441,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2409,Z6846,Z2409,Z2409⟩,Z3326⟩,⟨⟨(R (R Z692 u6 6) u10 10),(R (R Z4807 u8 8) u72 72),(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨Z1510,Z5741,Z1510,Z1510⟩,⟨(R u52 Z2648 52),(R Z7034 u6 6),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3637⟩,⟨⟨(R Z802 u8 8),(R (R Z4901 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6038 u6 6),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2860 52),Z7395,(R u52 Z2860 52),(R u52 Z2860 52)⟩,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4528,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1100 21),Z5359,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6721 u6 6),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3180⟩,⟨⟨(R u74 Z504 74),(R (R Z4748 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1382 91),(R Z5472 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2439,(R Z6891 u6 6),Z2439,Z2439⟩,Z3443⟩,⟨⟨Z711,(R (R Z4836 u8 8) u72 72),Z711,Z711⟩,⟨Z1535,Z5793,Z1535,Z1535⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7081 u128 128),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3726⟩,⟨⟨(R Z829 u72 72),Z5005,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),(R Z6091 u6 6),(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨(R u121 Z2933 121),Z7451,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4584 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1148,(R Z5379 u36 36),Z1148,Z1148⟩,⟨Z2329,Z6765,Z2329,Z2329⟩,Z3219⟩,⟨⟨(R u91 Z557 91),(R (R Z4773 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1404 27),Z5504,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2516 121),(R Z6935 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3517⟩,⟨⟨Z753,(R (R Z4858 u8 8) u72 72),Z753,Z753⟩,⟨Z1552,Z5847,Z1552,Z1552⟩,⟨Z2783,(R Z7136 u128 128),Z2783,Z2783⟩,Z3763⟩,⟨⟨Z918,Z5089,Z918,Z918⟩,⟨(R u37 (R u35 Z1970 35) 37),Z6150,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u57 Z2952 57),(R Z7530 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4300,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),Z5204,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z2128 44),(R Z6346 u128 128),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z3052,Z7757,Z3052,Z3052⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4680,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1219 24),Z5409,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2377 u102 102),Z6803,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3274⟩,⟨⟨Z647,(R (R Z4794 u8 8) u72 72),Z647,Z647⟩,⟨(R Z1498 u85 85),Z5661,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2589 u116 116),(R Z6995 u6 6),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3593⟩,⟨⟨Z778,(R (R Z4882 u8 8) u72 72),Z778,Z778⟩,⟨(R u24 Z1620 24),Z5972,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2834,Z7351,Z2834,Z2834⟩,Z3866⟩⟩,⟨⟨⟨Z35,Z4440,Z35,Z35⟩,⟨(R (R Z1038 u88 88) u116 116),Z5320,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u44 Z2224 44),(R Z6688 u128 128),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4734 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u74 Z1345 74),Z5450,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2415,Z6872,Z2415,Z2415⟩,Z3352⟩,⟨⟨Z699,(R (R Z4811 u8 8) u72 72),Z699,Z699⟩,⟨Z1514,Z5749,Z1514,Z1514⟩,⟨(R u52 Z2654 52),Z7054,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3644⟩,⟨⟨Z807,Z4914,Z807,Z807⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z6044 u6 6),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u52 (R u24 Z2866 24) 52),Z7405,(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩,(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z4542,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u24 Z1108 24),Z5364,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u37 Z2285 37),(R Z6729 u6 6),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3193⟩,⟨⟨(R u74 Z509 74),(R (R Z4753 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1387 91),Z5479,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2447 44),(R Z6899 u6 6),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3451⟩,⟨⟨(R u74 Z715 74),(R (R Z4845 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1540,Z5805,Z1540,Z1540⟩,⟨(R u101 Z2738 101),Z7090,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3742⟩,⟨⟨(R u65 Z872 65),Z5026,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z6095 u6 6),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u121 Z2937 121),Z7477,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4600,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u24 Z1158 24),Z5386,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2348,Z6774,Z2348,Z2348⟩,Z3252⟩,⟨⟨(R u74 Z592 74),(R (R Z4777 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1424 91),Z5521,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2529 121),(R Z6943 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3525⟩,⟨⟨Z758,(R (R (R Z4862 u8 8) u36 36) u72 72),Z758,Z758⟩,⟨(R u27 Z1559 27),Z5851,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2790,(R Z7162 u128 128),Z2790,Z2790⟩,Z3813⟩,⟨⟨Z925,Z5095,Z925,Z925⟩,⟨(R u37 Z1974 37),(R Z6166 u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2975 121),(R Z7560 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4348,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),Z5213,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u74 Z2152 74),Z6378,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7767 u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4704,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5415,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2382,Z6833,Z2382,Z2382⟩,Z3278⟩,⟨⟨Z668,(R (R Z4798 u8 8) u72 72),Z668,Z668⟩,⟨Z1502,(R Z5714 u36 36),Z1502,Z1502⟩,⟨(R Z2593 u116 116),(R (R Z7000 u6 6) u128 128),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3603⟩,⟨⟨Z784,(R (R Z4889 u8 8) u72 72),Z784,Z784⟩,⟨Z1629,Z6022,Z1629,Z1629⟩,⟨Z2841,Z7359,Z2841,Z2841⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4476 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5326,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2230 44),(R Z6708 u128 128),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3155⟩,⟨⟨(R u74 Z491 74),(R (R Z4740 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u74 Z1352 74),Z5456,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2429 u103 103),(R Z6877 u128 128),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3359⟩,⟨⟨(R u74 Z703 74),(R (R Z4820 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1518,(R Z5763 u36 36),Z1518,Z1518⟩,⟨(R u52 Z2662 52),Z7066,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3651⟩,⟨⟨Z815,Z4948,Z815,Z815⟩,⟨Z1752,(R Z6062 u6 6),Z1752,Z1752⟩,⟨(R u24 Z2874 24),Z7434,(R u24 Z2874 24),(R u24 Z2874 24)⟩,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4550,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,Z5370,Z1139,Z1139⟩,⟨(R u101 Z2310 101),Z6734,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3203⟩,⟨⟨(R u27 Z531 27),(R (R Z4759 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1391 91),Z5485,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u104 Z2463 104),(R Z6921 u6 6),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3470⟩,⟨⟨Z724,(R (R Z4850 u8 8) u72 72),Z724,Z724⟩,⟨Z1544,Z5819,Z1544,Z1544⟩,⟨Z2771,Z7122,Z2771,Z2771⟩,Z3747⟩,⟨⟨Z898,Z5038,Z898,Z898⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z6099 u6 6) u128 128),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u121 Z2941 121),Z7486,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,Z4628,Z182,Z182⟩,⟨(R (R Z1196 u85 85) u88 88),Z5393,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2354 u38 38),Z6779,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u74 Z603 74),(R (R Z4782 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1428 91),(R Z5548 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 Z2553 52),(R Z6949 u6 6),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3550⟩,⟨⟨Z764,(R (R (R Z4867 u8 8) u36 36) u72 72),Z764,Z764⟩,⟨(R u27 Z1572 27),Z5857,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2800 u102 102),Z7296,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3818⟩,⟨⟨Z931,Z5127,Z931,Z931⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z6274,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2979 121),Z7695,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1001 24),Z5218,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u74 Z2163 74),(R Z6530 u128 128),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z3106 57),(R Z7836 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4716,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5427,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2401,(R Z6838 u128 128),Z2401,Z2401⟩,Z3282⟩,⟨⟨Z674,(R (R (R Z4803 u8 8) u36 36) u72 72),Z674,Z674⟩,⟨Z1506,Z5735,Z1506,Z1506⟩,⟨(R Z2642 u116 116),(R (R Z7026 u6 6) u128 128),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3620⟩,⟨⟨Z796,(R (R Z4895 u8 8) u72 72),Z796,Z796⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6029 u6 6),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2855 u103 103),Z7386,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3882⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4506,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1095,Z5338,Z1095,Z1095⟩,⟨(R u44 Z2239 44),(R Z6715 u6 6),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3173⟩,⟨⟨(R u74 Z498 74),(R (R Z4744 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1378 91),Z5462,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2434 u103 103),(R Z6885 u6 6),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3386⟩,⟨⟨Z707,(R (R Z4825 u8 8) u72 72),Z707,Z707⟩,⟨Z1530,(R Z5776 u36 36),Z1530,Z1530⟩,⟨Z2700,Z7076,Z2700,Z2700⟩,Z3670⟩,⟨⟨(R Z824 u72 72),Z4958,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1761 u102 102),(R Z6082 u6 6),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2929 57),(R Z7443 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4572 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5375 u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z2317 101),Z6745,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u91 Z548 91),(R (R Z4767 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),Z5493,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2484 u108 108) u128 128),(R Z6929 u6 6),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3489⟩,⟨⟨Z739,(R (R Z4854 u8 8) u72 72),Z739,Z739⟩,⟨Z1548,Z5832,Z1548,Z1548⟩,⟨(R Z2778 u38 38),Z7131,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3753⟩,⟨⟨Z911,Z5067,Z911,Z911⟩,⟨(R u101 Z1902 101),Z6114,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2945 121),Z7517,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4078⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4644,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1202 24),Z5400,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2359,Z6788,Z2359,Z2359⟩,Z3266⟩,⟨⟨Z618,(R (R Z4786 u8 8) u72 72),Z618,Z618⟩,⟨Z1447,Z5577,Z1447,Z1447⟩,⟨Z2573,(R Z6957 u6 6),Z2573,Z2573⟩,Z3570⟩,⟨⟨Z770,(R (R Z4872 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1586 91),Z5871,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2805 u102 102),Z7305,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3824⟩,⟨⟨Z935,Z5147,Z935,Z935⟩,⟨(R u121 Z2093 121),Z6308,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7721,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4276 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z964 91),Z5188,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u121 Z2109 121),Z6340,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7732 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4664,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1212 24),Z5405,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2371,Z6796,Z2371,Z2371⟩,Z3271⟩,⟨⟨(R Z643 u5 5),(R (R Z4791 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1494 u85 85),(R Z5653 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2586,(R Z6989 u6 6),Z2586,Z2586⟩,Z3579⟩,⟨⟨Z775,(R (R Z4878 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1597 91),Z5958,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2829,(R Z7319 u128 128),Z2829,Z2829⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4414,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,Z5315,Z1029,Z1029⟩,⟨(R Z2219 u108 108),(R Z6568 u128 128),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z3137 121),(R Z7847 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4728,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5443,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2411,(R Z6847 u128 128),Z2411,Z2411⟩,Z3339⟩,⟨⟨(R Z694 u10 10),(R (R Z4808 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1511,Z5744,Z1511,Z1511⟩,⟨(R u52 Z2649 52),(R (R Z7035 u6 6) u128 128),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3639⟩,⟨⟨(R Z803 u8 8),(R (R Z4902 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6041 u6 6),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2861,(R Z7396 u128 128),Z2861,Z2861⟩,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1102 21),Z5361,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6725 u6 6),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3181⟩,⟨⟨(R u74 Z506 74),(R (R Z4749 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1383 91),Z5473,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2441 44),(R Z6895 u6 6),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3446⟩,⟨⟨Z712,(R (R Z4838 u8 8) u72 72),Z712,Z712⟩,⟨Z1537,Z5796,Z1537,Z1537⟩,⟨(R u101 Z2729 101),Z7084,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3727⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5016 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),(R Z6092 u6 6),(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨(R u121 Z2934 121),(R Z7452 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4588 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z5380 u36 36),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2341,Z6768,Z2341,Z2341⟩,Z3233⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),Z5505,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2519 121),(R Z6936 u6 6),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3519⟩,⟨⟨Z754,(R (R (R Z4859 u8 8) u36 36) u72 72),Z754,Z754⟩,⟨Z1553,Z5848,Z1553,Z1553⟩,⟨Z2784,Z7158,Z2784,Z2784⟩,Z3799⟩,⟨⟨Z920,Z5090,Z920,Z920⟩,⟨(R u37 (R u35 Z1971 35) 37),Z6158,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u57 Z2953 57),Z7554,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4314,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z973 91),Z5208,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z2142 u10 10),(R Z6348 u128 128),(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u52 (R u44 Z3069 44) 52),(R Z7758 u128 128),(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4684,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5411,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2379 u102 102),Z6804,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3275⟩,⟨⟨Z648,(R (R Z4795 u8 8) u72 72),Z648,Z648⟩,⟨(R Z1499 u85 85),Z5674,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2590 u116 116),(R Z6996 u6 6),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3596⟩,⟨⟨Z780,(R (R Z4886 u8 8) u72 72),Z780,Z780⟩,⟨(R u24 Z1621 24),Z5974,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2836,(R Z7352 u128 128),Z2836,Z2836⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4456,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1040 u88 88) u116 116),Z5323,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u44 Z2226 44),Z6702,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z486 74),(R (R Z4735 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u74 Z1347 74),Z5451,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2418,(R Z6873 u128 128),Z2418,Z2418⟩,Z3353⟩,⟨⟨Z700,(R (R Z4812 u8 8) u72 72),Z700,Z700⟩,⟨Z1515,Z5750,Z1515,Z1515⟩,⟨(R u52 Z2656 52),Z7058,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3645⟩,⟨⟨Z809,Z4943,Z809,Z809⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6046 u6 6),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u24 Z2868 24),Z7408,(R u24 Z2868 24),(R u24 Z2868 24)⟩,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4544,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u24 Z1110 24),Z5365,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u37 Z2291 37),(R (R Z6730 u6 6) u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3194⟩,⟨⟨(R u74 Z510 74),(R (R Z4754 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1388 91),Z5480,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2448 44),(R (R Z6900 u6 6) u128 128),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3456⟩,⟨⟨(R u74 Z716 74),(R (R Z4846 u8 8) u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1541,Z5811,Z1541,Z1541⟩,⟨(R u101 Z2740 101),Z7092,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3743⟩,⟨⟨(R Z878 u85 85),Z5029,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1879 37),(R Z6096 u6 6),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2938 121),(R Z7478 u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z4604,Z175,Z175⟩,⟨Z1193,Z5387,Z1193,Z1193⟩,⟨(R Z2350 u38 38),Z6776,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3257⟩,⟨⟨(R u74 Z593 74),(R (R Z4778 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1425 91),(R Z5543 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2532 121),(R Z6944 u6 6),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3545⟩,⟨⟨Z759,(R (R (R Z4863 u8 8) u36 36) u72 72),Z759,Z759⟩,⟨(R u27 Z1560 27),Z5852,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2792,Z7165,Z2792,Z2792⟩,Z3814⟩,⟨⟨Z927,Z5100,Z927,Z927⟩,⟨(R u104 Z2054 104),Z6234,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2976 121),Z7691,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4352,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z982 91),Z5214,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2160,Z6390,Z2160,Z2160⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7768 u128 128),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4710,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5416,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2388,Z6834,Z2388,Z2388⟩,Z3279⟩,⟨⟨Z669,(R (R Z4799 u8 8) u72 72),Z669,Z669⟩,⟨Z1503,(R Z5715 u36 36),Z1503,Z1503⟩,⟨Z2594,(R Z7022 u6 6),Z2594,Z2594⟩,Z3604⟩,⟨⟨Z787,(R (R Z4890 u8 8) u72 72),Z787,Z787⟩,⟨Z1635,Z6024,Z1635,Z1635⟩,⟨Z2847,Z7360,Z2847,Z2847⟩,Z3879⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4498,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5333,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 Z2233 44),(R Z6710 u128 128),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3158⟩,⟨⟨(R u74 Z492 74),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u74 Z1353 74),Z5458,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2430 u103 103),Z6881,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3382⟩,⟨⟨(R u74 Z704 74),(R (R Z4821 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1524,(R Z5765 u36 36),Z1524,Z1524⟩,⟨(R u52 Z2665 52),Z7068,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3661⟩,⟨⟨Z816,Z4952,Z816,Z816⟩,⟨Z1753,(R Z6064 u6 6),Z1753,Z1753⟩,⟨(R u52 (R u24 Z2877 24) 52),Z7438,(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4556 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z5371,Z1140,Z1140⟩,⟨(R u101 Z2311 101),Z6738,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3204⟩,⟨⟨(R u91 Z541 91),(R (R Z4761 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1392 91),Z5487,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2465,(R Z6922 u6 6),Z2465,Z2465⟩,Z3472⟩,⟨⟨Z726,(R (R Z4851 u8 8) u72 72),Z726,Z726⟩,⟨Z1545,Z5820,Z1545,Z1545⟩,⟨(R Z2774 u38 38),Z7125,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3749⟩,⟨⟨Z904,Z5039,Z904,Z904⟩,⟨(R u101 Z1898 101),(R (R Z6100 u6 6) u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2942 121),(R Z7487 u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4632,Z187,Z187⟩,⟨(R (R Z1197 u85 85) u88 88),Z5394,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2355 u38 38),Z6782,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u74 Z605 74),(R (R Z4783 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1429 91),Z5555,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 Z2554 52),(R Z6953 u6 6),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3551⟩,⟨⟨Z765,(R (R Z4868 u8 8) u72 72),Z765,Z765⟩,⟨(R u91 Z1580 91),Z5863,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2802 u102 102),Z7297,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3820⟩,⟨⟨Z932,Z5141,Z932,Z932⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z6276,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2980 121),(R Z7696 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4380,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 (R u24 Z1002 24) 52),Z5219,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R Z2164 u108 108),(R Z6532 u128 128),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z3112 57),Z7840,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4720,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5428,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2403,Z6842,Z2403,Z2403⟩,Z3283⟩,⟨⟨Z675,(R (R Z4804 u8 8) u72 72),Z675,Z675⟩,⟨Z1507,Z5736,Z1507,Z1507⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z7028 u6 6),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3632⟩,⟨⟨(R Z798 u8 8),(R (R Z4898 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6030 u6 6),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R Z2856 u103 103),(R Z7387 u128 128),(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3888⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4516 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z5339,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u44 Z2242 44),(R Z6716 u6 6),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3174⟩,⟨⟨(R u74 Z499 74),(R (R Z4745 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1379 91),(R Z5465 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2435,(R Z6886 u6 6),Z2435,Z2435⟩,Z3388⟩,⟨⟨(R u74 Z708 74),(R (R Z4826 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1531,(R Z5780 u36 36),Z1531,Z1531⟩,⟨(R u37 Z2703 37),Z7077,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3697⟩,⟨⟨(R Z825 u72 72),Z4963,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1762,(R Z6084 u6 6),Z1762,Z1762⟩,⟨(R u121 Z2930 121),Z7447,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4576 u36 36),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5376 u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z2320 101),Z6746,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u91 Z550 91),(R (R Z4768 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),Z5497,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2488,(R Z6930 u6 6),Z2488,Z2488⟩,Z3491⟩,⟨⟨Z749,(R (R Z4855 u8 8) u72 72),Z749,Z749⟩,⟨Z1549,Z5840,Z1549,Z1549⟩,⟨(R Z2779 u38 38),Z7132,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3754⟩,⟨⟨Z913,Z5081,Z913,Z913⟩,⟨(R u101 Z1903 101),Z6126,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2946,Z7520,Z2946,Z2946⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4652,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u24 Z1203 24),Z5401,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2361,Z6790,Z2361,Z2361⟩,Z3267⟩,⟨⟨Z621,(R (R Z4787 u8 8) u72 72),Z621,Z621⟩,⟨(R u21 Z1455 21),Z5587,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2574,(R (R Z6958 u6 6) u128 128),Z2574,Z2574⟩,Z3572⟩,⟨⟨Z771,(R (R Z4873 u8 8) u72 72),Z771,Z771⟩,⟨(R u91 Z1590 91),(R Z5953 u6 6),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2806,(R Z7306 u128 128),Z2806,Z2806⟩,Z3825⟩,⟨⟨Z936,Z5159,Z936,Z936⟩,⟨(R u121 Z2096 121),Z6310,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7722 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4254⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26185 ok26185)
