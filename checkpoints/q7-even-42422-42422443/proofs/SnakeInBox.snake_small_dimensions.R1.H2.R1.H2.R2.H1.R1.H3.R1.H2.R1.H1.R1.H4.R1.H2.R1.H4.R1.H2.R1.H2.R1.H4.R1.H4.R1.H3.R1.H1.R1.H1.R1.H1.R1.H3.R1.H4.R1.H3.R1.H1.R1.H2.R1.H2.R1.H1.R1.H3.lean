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
private def s26106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350985707640) (lf 57349) (lf 57349)) (node (lf 11745419427) (lf 9150368779262130241576) (lf 11745419427) (lf 11745419427)) (node (lf 8120967253) (lf 8707556831907562078216) (lf 8120967253) (lf 8120967253)) (lf 70926889607277)) (node (node (lf 900812293645844612) (lf 1117015865977405536) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11363716797751741530148) (lf 1035937877135769646) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1144037465621479638) (lf 8707709957593427836942) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3244301)) (node (node (lf 10805780617) (lf 117659019165736) (lf 10805780617) (lf 10805780617)) (node (lf 106115557187757) (lf 9150666050922397696102) (lf 106115557187757) (lf 106115557187757)) (node (lf 8120999977) (lf 882793496485330976) (lf 8120999977) (lf 8120999977)) (lf 3195211)) (node (node (lf 8191210140627843104918) (lf 138553498501216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 1112496870838009888) (lf 117111478853765) (lf 117111478853765)) (lf 925805) (lf 15033983072))) (node (node (node (lf 1335435) (lf 1135014320561684532) (lf 1335435) (lf 1335435)) (node (lf 92919873962120) (lf 9371954888128416448552) (lf 92919873962120) (lf 92919873962120)) (node (lf 14967070931) (lf 738665114269679624) (lf 14967070931) (lf 14967070931)) (lf 1139548161054703804)) (node (node (lf 86871016292486) (lf 1135039056821846128) (lf 86871016292486) (lf 86871016292486)) (node (lf 1564823) (lf 9150593972437638709312) (lf 1564823) (lf 1564823)) (node (lf 15101321437) (lf 1062927585975828494) (lf 15101321437) (lf 15101321437)) (lf 3490077)) (node (node (lf 8043618171440365453450) (lf 15302230116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905906333) (lf 1112479277041090568) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846282987) (lf 8191237164420267802660) (lf 16846282987) (lf 16846282987)) (lf 3244383)) (node (node (lf 10625756967207516225560) (lf 9150539907251877609496) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1794187) (lf 999902483382517820) (lf 1794187) (lf 1794187)) (lf 2056403) (lf 963877532842246168))) (node (node (node (lf 1351813) (lf 1080971125838446656) (lf 1351813) (lf 1351813)) (node (lf 385039) (lf 1116988376643207214) (lf 385039) (lf 385039)) (node (lf 123709890978005) (lf 8707863076682223829000) (lf 123709890978005) (lf 123709890978005)) (lf 70927023841401)) (node (node (lf 10537345157) (lf 117657945423896) (lf 10537345157) (lf 10537345157)) (node (lf 16711622837) (lf 1117019164847833190) (lf 16711622837) (lf 16711622837)) (node (lf 7315693637) (lf 8781496940485470027802) (lf 7315693637) (lf 7315693637)) (lf 3244337)) (node (node (lf 121506840682651) (lf 116560715481146) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575583) (lf 135798813884424) (lf 12953575583) (lf 12953575583)) (node (lf 139104396091565) (lf 882808889648119868) (lf 139104396091565) (lf 139104396091565)) (lf 3342703)) (node (node (lf 1335331) (lf 7084333436405832597532) (lf 1335331) (lf 1335331)) (node (lf 12470404365078758055954) (lf 1062970470351863900) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 16980549845) (lf 864777999202385950))) (node (node (node (lf 747680011046158471) (lf 1008922874092453972) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 7583834153) (lf 123158725492832) (lf 7583834153) (lf 7583834153)) (node (lf 69825498701911) (lf 6936696425724523053070) (lf 69825498701911) (lf 69825498701911)) (lf 70926621089857)) (node (node (lf 84023517438318590189256710) (lf 139648446742556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126003273486450842) (lf 9371954913417183887446) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1099008066820014244) (lf 1071941382300352538) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375425)) (node (node (lf 88521357615255) (lf 16913072252) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557171361) (lf 1062947927880466446) (lf 106115557171361) (lf 106115557171361)) (node (lf 132507192058031) (lf 8781650085962545086532) (lf 132507192058031) (lf 132507192058031)) (lf 13087473688)) (node (node (lf 125905692598437) (lf 9372026939125384740892) (lf 125905692598437) (lf 125905692598437)) (node (lf 16443482325) (lf 5682236760618164142088) (lf 16443482325) (lf 16443482325)) (lf 136905708437688) (lf 1116999921246863400)))) (node (node (node (node (lf 286727) (lf 139651064365182) (lf 286727) (lf 286727)) (node (lf 15503515783) (lf 8265006128515753967656) (lf 15503515783) (lf 15503515783)) (node (lf 1549304248956272724) (lf 6936696422425988169736) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 70926889361469)) (node (node (lf 1171595) (lf 1144037463741677664) (lf 1171595) (lf 1171595)) (node (lf 16443220149) (lf 8265006135112823734324) (lf 16443220149) (lf 16443220149)) (node (lf 1144036915530088606) (lf 8191237152325639897102) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3162383)) (node (node (lf 828750302635278472) (lf 131952670539816) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139100906021045) (lf 9372081028500401651824) (lf 139100906021045) (lf 139100906021045)) (node (lf 1621361844068073512) (lf 990879887542419488) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3342667)) (node (node (lf 1318945) (lf 136354743648356) (lf 1318945) (lf 1318945)) (node (lf 179227241136206) (lf 1112511164489383968) (lf 179227241136206) (lf 179227241136206)) (lf 16175186156) (lf 16107266160))) (node (node (node (lf 1597603) (lf 109964250529850) (lf 1597603) (lf 1597603)) (node (lf 163834346455074) (lf 8855473075661373751336) (lf 163834346455074) (lf 163834346455074)) (node (lf 16846119067) (lf 8707709954294892953608) (lf 16846119067) (lf 16846119067)) (lf 2089087)) (node (node (lf 1204243) (lf 1135043458626453624) (lf 1204243) (lf 1204243)) (node (lf 2023575) (lf 9150666030031676768320) (lf 2023575) (lf 2023575)) (node (lf 123709958095008) (lf 7231844337501482516506) (lf 123709958095008) (lf 123709958095008)) (lf 3211553)) (node (node (lf 33537319477275) (lf 16912842876) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808194401632412) (lf 1112510063367127048) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1639371844329750628) (lf 8191345250811324891172) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3228009)) (node (node (lf 123705863954589) (lf 774711505353768988) (lf 123705863954589) (lf 123705863954589)) (node (lf 909391) (lf 103366106546236) (lf 909391) (lf 909391)) (lf 1728691) (lf 1116976279800709144))) (node (node (node (lf 1006706695) (lf 1135014321366990912) (lf 1006706695) (lf 1006706695)) (node (lf 7449600047) (lf 1135006073687605300) (lf 7449600047) (lf 7449600047)) (node (lf 121510733455517) (lf 1062924287440945160) (lf 121510733455517) (lf 121510733455517)) (lf 70927023808625)) (node (node (lf 14295441541) (lf 86871887822876) (lf 14295441541) (lf 14295441541)) (node (lf 12416524441) (lf 1135043458961997944) (lf 12416524441) (lf 12416524441)) (node (lf 130307497681093) (lf 8707745992987516633114) (lf 130307497681093) (lf 130307497681093)) (lf 3391797)) (node (node (lf 12684894365) (lf 13423345728) (lf 12684894365) (lf 12684894365)) (node (lf 17114325179) (lf 1112477078420455438) (lf 17114325179) (lf 17114325179)) (node (lf 1135039063399415980) (lf 990895280705208380) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3539315)) (node (node (lf 15235063971) (lf 9150422815860589019164) (lf 15235063971) (lf 15235063971)) (node (lf 14698602707) (lf 1062971569863491678) (lf 14698602707) (lf 14698602707)) (lf 16443416757) (lf 1080971123556745246))) (node (node (node (lf 1188972292462395396) (lf 1117009265149542484) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 167133284139048) (lf 1080987067414872160) (lf 167133284139048) (lf 167133284139048)) (node (lf 105785658228184424664186958) (lf 8707583856803861233678) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 116061638510494949099438144)) (node (node (lf 14429659287) (lf 116558836432926) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 9298185957018279116896) (lf 35738222026781) (lf 35738222026781)) (node (lf 1108016365720846502) (lf 8781388857392947822624) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195205)) (node (node (lf 88521357582479) (lf 131955623329876) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115624304800) (lf 98415821193230) (lf 106115624304800) (lf 106115624304800)) (node (lf 1144046262788374758) (lf 1071964472044535876) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 11275427880)) (node (node (lf 6641602578041397330052) (lf 8855193846986918133790) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 778327) (lf 7231763262812585050120) (lf 778327) (lf 778327)) (lf 8389615675) (lf 107214464712756)))) (node (node (node (node (lf 1204357) (lf 1116988374428614702) (lf 1204357) (lf 1204357)) (node (lf 335909) (lf 1080973873006903336) (lf 335909) (lf 335909)) (node (lf 6376104027) (lf 8707583853505326350344) (lf 6376104027) (lf 6376104027)) (lf 139105067180253)) (node (node (lf 2195484) (lf 1135032463510175844) (lf 2195484) (lf 2195484)) (node (lf 1564857) (lf 9150449853951027707962) (lf 1564857) (lf 1564857)) (node (lf 53332690051105) (lf 8191345238716696985614) (lf 53332690051105) (lf 53332690051105)) (lf 3326223)) (node (node (lf 10404368998033204142098) (lf 11678351406) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557138589) (lf 806229004821676040) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315742819) (lf 8781713116566119088160) (lf 7315742819) (lf 7315742819)) (lf 3342681)) (node (node (lf 53328528793625) (lf 138554572243056) (lf 53328528793625) (lf 53328528793625)) (node (lf 13490487432) (lf 135800424497184) (lf 13490487432) (lf 13490487432)) (lf 2007267) (lf 16913031292))) (node (node (node (lf 2483101701) (lf 109964250579008) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 9372062974519473537064) (lf 130304812884133) (lf 130304812884133)) (node (lf 53332555767837) (lf 8191237149027105013768) (lf 53332555767837) (lf 53332555767837)) (lf 140204578824415)) (node (node (lf 1728659) (lf 1144052856904466556) (lf 1728659) (lf 1728659)) (node (lf 8120639541) (lf 9372062987713613070400) (lf 8120639541) (lf 8120639541)) (node (lf 15772459235) (lf 7231862351899992031258) (lf 15772459235) (lf 15772459235)) (lf 3309861)) (node (node (lf 51131384569883) (lf 126455514972206) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592315) (lf 1112518859460280328) (lf 4362592315) (lf 4362592315)) (node (lf 132507057873125) (lf 8707863092075386617892) (lf 132507057873125) (lf 132507057873125)) (lf 3244397)) (node (node (lf 106113677893785) (lf 8855193845887406506012) (lf 106113677893785) (lf 106113677893785)) (node (lf 7449731087) (lf 1112511166905303108) (lf 7449731087) (lf 7449731087)) (lf 8389566549) (lf 109961632899100))) (node (node (node (lf 122887) (lf 117661167542358) (lf 122887) (lf 122887)) (node (lf 104465350049934) (lf 1135009372222488634) (lf 104465350049934) (lf 104465350049934)) (node (lf 139103322218653) (lf 6936669404126758780942) (lf 139103322218653) (lf 139103322218653)) (lf 70927023743041)) (node (node (lf 954848893111255172) (lf 105563585773596) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1531963) (lf 9150548947436481200212) (lf 1531963) (lf 1531963)) (node (lf 134706081079461) (lf 8707854079378573721626) (lf 134706081079461) (lf 134706081079461)) (lf 3424567)) (node (node (lf 990895282853224602) (lf 136352327729216) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1581121) (lf 846775145766289422) (lf 1581121) (lf 1581121)) (node (lf 69826572574767) (lf 8781713131959281877052) (lf 69826572574767) (lf 69826572574767)) (lf 3219847)) (node (node (lf 55528894308389) (lf 9150539909450900865052) (lf 55528894308389) (lf 55528894308389)) (node (lf 6241820755) (lf 122057804218462) (lf 6241820755) (lf 6241820755)) (lf 2089207) (lf 94569275416616))) (node (node (node (lf 92919001325703) (lf 1035945575126450262) (lf 92919001325703) (lf 92919001325703)) (node (lf 1482931) (lf 1144039661221429348) (lf 1482931) (lf 1482931)) (node (lf 140202833862875) (lf 8117306060842591354894) (lf 140202833862875) (lf 140202833862875)) (lf 3383707)) (node (node (lf 14429708439) (lf 136350046027806) (lf 14429708439) (lf 14429708439)) (node (lf 35738221977629) (lf 9150666047623862812768) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584145509) (lf 8191201133424225517600) (lf 7584145509) (lf 7584145509)) (lf 3342661)) (node (node (lf 87421577519247) (lf 123159664394326) (lf 87421577519247) (lf 87421577519247)) (node (lf 1728707) (lf 1112496870435356698) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983726) (lf 8781713149551467921500) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 12080734260)) (node (node (lf 8412526040113556504708) (lf 1026915284315570216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 135254360342678) (lf 8781289765007005958152) (lf 135254360342678) (lf 135254360342678)) (lf 16980599003) (lf 107215270019136)))) (node (node (node (node (lf 1204359) (lf 878307492533633076) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 8265105207707556298792) (lf 92919941079177) (lf 92919941079177)) (node (lf 14967087323) (lf 8117306057544056471560) (lf 14967087323) (lf 14967087323)) (lf 139104664527037)) (node (node (lf 1216014782356905990) (lf 1135033563021803622) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1564851) (lf 8486457142587358347328) (lf 1564851) (lf 1564851)) (node (lf 8657838173) (lf 8707863079980758712334) (lf 8657838173) (lf 8657838173)) (lf 3277083)) (node (node (lf 120407194837147) (lf 1638572) (lf 120407194837147) (lf 120407194837147)) (node (lf 139101174472861) (lf 1112477078017802248) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040960235) (lf 8191201135623248773156) (lf 16040960235) (lf 16040960235)) (lf 3293533)) (node (node (lf 53330676293657) (lf 139654889193596) (lf 53330676293657) (lf 53330676293657)) (node (lf 181426532859982) (lf 1071955128611618852) (lf 181426532859982) (lf 181426532859982)) (lf 2023651) (lf 864774700667502616))) (node (node (node (lf 4630814725) (lf 1008913531800387648) (lf 4630814725) (lf 4630814725)) (node (lf 129754989961380) (lf 963865989312331822) (lf 129754989961380) (lf 129754989961380)) (node (lf 12839366271999406669852) (lf 8191345235418162102280) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1148555360443678910)) (node (node (lf 12147957907) (lf 95667712540696) (lf 12147957907) (lf 12147957907)) (node (lf 8120639513) (lf 1035953272043389028) (lf 8120639513) (lf 8120639513)) (node (lf 8634112179769926238370) (lf 7231970438291049119770) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309867)) (node (node (lf 6241624093) (lf 105565196386356) (lf 6241624093) (lf 6241624093)) (node (lf 8523341883) (lf 1112519958971924488) (lf 8523341883) (lf 8523341883)) (node (lf 130307900350637) (lf 8117450201319434911804) (lf 130307900350637) (lf 130307900350637)) (lf 3211631)) (node (node (lf 864779649745649816) (lf 864785696924631068) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1966280) (lf 1112519962998456388) (lf 1966280) (lf 1966280)) (lf 16712114405) (lf 1008892087766876188))) (node (node (node (lf 10134560903) (lf 136352864755832) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 1116998272247857216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1135030266232520860) (lf 8707556835206096961550) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70926889590849)) (node (node (lf 954862087519273092) (lf 123155772080156) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 138001394393243) (lf 8486511197877514797142) (lf 138001394393243) (lf 138001394393243)) (node (lf 1099008066820260004) (lf 8781650062872800903194) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277117)) (node (node (lf 52229017165851) (lf 14362935382) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543137) (lf 1112496869630050318) (lf 4362543137) (lf 4362543137)) (node (lf 110621361574202983892762670) (lf 8707854102468317904964) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3408255)) (node (node (lf 99517145063587) (lf 9371954881531346681884) (lf 99517145063587) (lf 99517145063587)) (node (lf 14832804051) (lf 129754385612908) (lf 14832804051) (lf 14832804051)) (lf 1056889) (lf 1008913530189774888))) (node (node (node (lf 110511187370117) (lf 1026943873429831776) (lf 110511187370117) (lf 110511187370117)) (node (lf 1482805) (lf 900825490267832366) (lf 1482805) (lf 1482805)) (node (lf 140202833862815) (lf 738668412804562958) (lf 140202833862815) (lf 140202833862815)) (lf 3260681)) (node (node (lf 2214797321) (lf 95668786282536) (lf 2214797321) (lf 2214797321)) (node (lf 11658630518499585720348) (lf 8855473108646722584676) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7584145449) (lf 8117450185926272122912) (lf 7584145449) (lf 7584145449)) (lf 3260743)) (node (node (lf 122606218043535) (lf 125359358771296) (lf 122606218043535) (lf 122606218043535)) (node (lf 178126521409540) (lf 135800021843994) (lf 178126521409540) (lf 178126521409540)) (node (lf 8657969263) (lf 1062971566440939614) (lf 8657969263) (lf 8657969263)) (lf 1638595)) (node (node (lf 11342766243) (lf 900815594260381736) (lf 11342766243) (lf 11342766243)) (node (lf 5839167513) (lf 6936669400828223897608) (lf 5839167513) (lf 5839167513)) (lf 17114816699) (lf 123158389948512))))) (node (node (node (node (node (lf 155653) (lf 136352529481848) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 9371729708147047514152) (lf 15503515811) (lf 15503515811)) (node (lf 6510256153) (lf 8781343808202534502408) (lf 6510256153) (lf 6510256153)) (lf 68727732019293)) (node (node (lf 7379454317793297612932) (lf 1135030260728823904) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12685090997) (lf 1080973873409556526) (lf 12685090997) (lf 12685090997)) (node (lf 1008928926708973726) (lf 8781496933888400261134) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3260685)) (node (node (lf 12416458905) (lf 123156577386536) (lf 12416458905) (lf 12416458905)) (node (lf 106115557187741) (lf 9372081023002843512934) (lf 106115557187741) (lf 106115557187741)) (node (lf 8121098281) (lf 8191345248612301635616) (lf 8121098281) (lf 8121098281)) (lf 3244363)) (node (node (lf 8191210140627843104910) (lf 139653010145376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 954873085387358340) (lf 990890335050367008) (lf 954873085387358340) (lf 954873085387358340)) (lf 8657969261) (lf 15301959780))) (node (node (node (lf 1597579) (lf 1144021519816441908) (lf 1597579) (lf 1597579)) (node (lf 101166412513416) (lf 8486529186987256873000) (lf 101166412513416) (lf 101166412513416)) (node (lf 16846151899) (lf 7231970428395444469768) (lf 16846151899) (lf 16846151899)) (lf 1139548161054572732)) (node (node (lf 95667109314694) (lf 1135039060579942512) (lf 95667109314694) (lf 95667109314694)) (node (lf 2023615) (lf 9298167925027583557696) (lf 2023615) (lf 2023615)) (node (lf 123710025212065) (lf 1071934785230585870) (lf 123710025212065) (lf 123710025212065)) (lf 3359007)) (node (node (lf 8043618172539877081226) (lf 15436447846) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7084401006900703232156) (lf 882803942382665736) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1126030764565946594) (lf 8707745998485074772004) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3277151)) (node (node (lf 10625756967207516209176) (lf 8265105198911463276568) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1925259) (lf 1112511166368432188) (lf 1925259) (lf 1925259)) (lf 2056371) (lf 1008889888743620632))) (node (node (node (lf 1613957) (lf 1116998270033264704) (lf 1613957) (lf 1613957)) (node (lf 909359) (lf 1135002775152721966) (lf 909359) (lf 909359)) (node (lf 139103322218715) (lf 8781650052977196253192) (lf 139103322218715) (lf 139103322218715)) (lf 70927023841393)) (node (node (lf 12147990681) (lf 126454038577176) (lf 12147990681) (lf 12147990681)) (node (lf 12953526441) (lf 1117024662405972080) (lf 12953526441) (lf 12953526441)) (node (lf 7315693605) (lf 846761400931418138) (lf 7315693605) (lf 7315693605)) (lf 3309873)) (node (node (lf 12684861595) (lf 123157785346106) (lf 12684861595) (lf 12684861595)) (node (lf 17114341567) (lf 693632411363393550) (lf 17114341567) (lf 17114341567)) (node (lf 139104127590573) (lf 8191345264005464424508) (lf 139104127590573) (lf 139104127590573)) (lf 3359091)) (node (node (lf 303139) (lf 8855220867485170778140) (lf 303139) (lf 303139)) (node (lf 14430150867) (lf 1112518865097424988) (lf 14430150867) (lf 14430150867)) (lf 16980549813) (lf 878307491057238046))) (node (node (node (lf 1122313) (lf 1008922877850550356) (lf 1122313) (lf 1122313)) (node (lf 1369155863667130408) (lf 126457260376166) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 53332690001951) (lf 7231844330904412749838) (lf 53332690001951) (lf 53332690001951)) (lf 70926620958785)) (node (node (lf 10268893331) (lf 95668115193886) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078618) (lf 8855473100950141190230) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 7231862355198526914592) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 88521357615247) (lf 17047289982) (lf 88521357615247) (lf 88521357615247)) (node (lf 869299194305118368) (lf 1112518859862933518) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 140203907735727) (lf 999906878006476868) (lf 140203907735727) (lf 140203907735727)) (lf 10470121500)) (node (node (lf 125906229469349) (lf 9298275991627431346204) (lf 125906229469349) (lf 125906229469349)) (node (lf 16443416773) (lf 5903597689503081414664) (lf 16443416773) (lf 16443416773)) (lf 16712122552) (lf 1135014319756378152)))) (node (node (node (node (lf 286739) (lf 864786795295408174) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 963880282695057448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1549291054145634328) (lf 7231844327605877866504) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 68727329366109)) (node (node (lf 1269899) (lf 1035953271707844708) (lf 1269899) (lf 1269899)) (node (lf 9002857885867424759972) (lf 9298167918430513791028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843297) (lf 8707745986390446866446) (lf 1843297) (lf 1843297)) (lf 3211535)) (node (node (lf 1269787) (lf 136350717116456) (lf 1269787) (lf 1269787)) (node (lf 103916399599773) (lf 806222407751811080) (lf 103916399599773) (lf 103916399599773)) (node (lf 1621361844068057128) (lf 8707863089876363362336) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3162451)) (node (node (lf 18144022470681) (lf 131956831289446) (lf 18144022470681) (lf 18144022470681)) (node (lf 179226167328774) (lf 1062947929088426016) (lf 179226167328774) (lf 179226167328774)) (lf 111830139851395718072385586) (lf 16107724912))) (node (node (node (lf 7158066364012550996100) (lf 1008913531397734458) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 163834346553390) (lf 9150620980841263448104) (lf 163834346553390) (lf 163834346553390)) (node (lf 9224371956933029675162) (lf 8781496930589865377800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70927023726687)) (node (node (lf 1812127763) (lf 1144050654123114616) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361316282518) (lf 9298239982621621616704) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6913040483) (lf 8117288053041151606810) (lf 6913040483) (lf 6913040483)) (lf 3277089)) (node (node (lf 51129505521691) (lf 17047060606) (lf 51129505521691) (lf 51129505521691)) (node (lf 9298010295745849426076) (lf 999897532694511624) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1639378441600868458) (lf 8707854084876131860516) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3309929)) (node (node (lf 106113677910169) (lf 6420223628153316507676) (lf 106113677910169) (lf 106113677910169)) (node (lf 647183) (lf 135802303545404) (lf 647183) (lf 647183)) (lf 9224480056518695862450) (lf 783712106397941788))) (node (node (node (lf 1543577607) (lf 1144019867797536832) (lf 1543577607) (lf 1543577607)) (node (lf 7449468943) (lf 864793394579767354) (lf 7449468943) (lf 7449468943)) (node (lf 139103053766813) (lf 1071931486695702536) (lf 139103053766813) (lf 139103053766813)) (lf 70927023808609)) (node (node (lf 14295670937) (lf 92369446043676) (lf 14295670937) (lf 14295670937)) (node (lf 16711622825) (lf 1144050658216755320) (lf 16711622825) (lf 16711622825)) (node (lf 130307497681061) (lf 8781532969282489057306) (lf 130307497681061) (lf 130307497681061)) (lf 3506485)) (node (node (lf 14832378013) (lf 116561118134336) (lf 14832378013) (lf 14832378013)) (node (lf 12819226783) (lf 738668407637180430) (lf 12819226783) (lf 12819226783)) (node (lf 1135037413930598572) (lf 8707863105269526151228) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3252619)) (node (node (lf 15235080355) (lf 9371783744745506291740) (lf 15235080355) (lf 15235080355)) (node (lf 14430134419) (lf 1112518865231642718) (lf 14430134419) (lf 14430134419)) (lf 1040503) (lf 1116999920575774750))) (node (node (node (lf 9740061028098481635332) (lf 1117009268907638868) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 434227) (lf 1117015864433901664) (lf 434227) (lf 434227)) (node (lf 105784551419033653416149022) (lf 8781370833098833657870) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 116061638501487749844697152)) (node (node (lf 10671546515) (lf 117658348077086) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311931) (lf 9150621011627589025888) (lf 68723839311931) (lf 68723839311931)) (node (lf 135255434215590) (lf 738678308409212960) (lf 135255434215590) (lf 135255434215590)) (lf 3227973)) (node (node (lf 105014166282383) (lf 136353669906516) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115624272032) (lf 806232304564568090) (lf 106115624272032) (lf 106115624272032)) (node (lf 1080995317913796782) (lf 8707863122861712195676) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 13087604776)) (node (node (lf 8412526040113757855906) (lf 9150666011339979096094) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 712727) (lf 8117206978352254140424) (lf 712727) (lf 712727)) (lf 8523833403) (lf 102266125246522)))) (node (node (node (node (lf 1335429) (lf 1116999921649516590) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 1117002670025932840) (lf 2751766537) (lf 2751766537)) (node (lf 6241869907) (lf 8781370829800298774536) (lf 6241869907) (lf 6241869907)) (lf 139105067180221)) (node (node (lf 17985404932) (lf 1144039662764933220) (lf 17985404932) (lf 17985404932)) (node (lf 1515687) (lf 9298167921729048674362) (lf 1515687) (lf 1515687)) (node (lf 8657838175) (lf 8707854072781503954958) (lf 8657838175) (lf 8657838175)) (lf 3277079)) (node (node (lf 10404369013426501156891) (lf 12081004596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139101174472885) (lf 693629117391912968) (lf 139101174472885) (lf 139101174472885)) (node (lf 8255283307) (lf 1062937481580478496) (lf 8255283307) (lf 8255283307)) (lf 3178845)) (node (node (lf 53330676293663) (lf 139654083887216) (lf 53330676293663) (lf 53330676293663)) (node (lf 745551) (lf 882803944261713956) (lf 745551) (lf 745551)) (lf 2007251) (lf 17047249022))) (node (node (node (lf 4630585349) (lf 954870336271843392) (lf 4630585349) (lf 4630585349)) (node (lf 12617883812) (lf 9372080988917983051816) (lf 12617883812) (lf 12617883812)) (node (lf 68725987057693) (lf 8707745983091911983112) (lf 68725987057693) (lf 68725987057693)) (lf 140204578824383)) (node (node (lf 10403111059) (lf 86871619387416) (lf 10403111059) (lf 10403111059)) (node (lf 4362543145) (lf 1035945575461994582) (lf 4362543145) (lf 4362543145)) (node (lf 15369789603) (lf 8191093043734633545754) (lf 15369789603) (lf 15369789603)) (lf 3326245)) (node (node (lf 4093911069) (lf 131953073193006) (lf 4093911069) (lf 4093911069)) (node (lf 4362592303) (lf 1071931485487259656) (lf 4362592303) (lf 4362592303)) (node (lf 139104396091627) (lf 8781650068370359042084) (lf 139104396091627) (lf 139104396091627)) (lf 3260781)) (node (node (lf 123705863938201) (lf 9150341751067296202780) (lf 123705863938201) (lf 123705863938201)) (node (lf 16175079625) (lf 1062957276212330564) (lf 16175079625) (lf 16175079625)) (lf 8389566517) (lf 109964250284060))) (node (node (node (lf 188423) (lf 125357748936804) (lf 188423) (lf 188423)) (node (lf 130854635823270) (lf 963875884916981824) (lf 130854635823270) (lf 130854635823270)) (node (lf 139103053717661) (lf 7231817309306648477710) (lf 139103053717661) (lf 139103053717661)) (lf 70927023611969)) (node (node (lf 954862087519273106) (lf 13423050780) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 4094124059) (lf 9150593983432754987092) (lf 4094124059) (lf 4094124059)) (node (lf 130307497435301) (lf 8781641055673546145818) (lf 130307497435301) (lf 130307497435301)) (lf 3522871)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (node (lf 4362575905) (lf 882783596854009870) (lf 4362575905) (lf 4362575905)) (node (lf 110621361578709332567834702) (lf 1062952874743267388) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3391869)) (node (node (lf 10773132748219717271556) (lf 8265105201110486532124) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6241820741) (lf 135804585246814) (lf 6241820741) (lf 6241820741)) (lf 2023655) (lf 107213927809064))) (node (node (node (lf 110511187370119) (lf 1080981571400237142) (lf 110511187370119) (lf 110511187370119)) (node (lf 1532083) (lf 1117024660526923888) (lf 1532083) (lf 1532083)) (node (lf 123710025195679) (lf 8191093037137563779086) (lf 123710025195679) (lf 123710025195679)) (lf 3178761)) (node (node (lf 1253401) (lf 138549069316126) (lf 1253401) (lf 1253401)) (node (lf 68723839311925) (lf 9372026976508780085344) (lf 68723839311925) (lf 68723839311925)) (node (lf 8121016421) (lf 8707709967489032486944) (lf 8121016421) (lf 8121016421)) (lf 3162439)) (node (node (lf 122606218076311) (lf 126458199326806) (lf 122606218076311) (lf 122606218076311)) (node (lf 1859779) (lf 1112511164086730778) (lf 1859779) (lf 1859779)) (node (lf 1974385) (lf 1062970466929311836) (lf 1974385) (lf 1974385)) (lf 12483387450)) (node (node (lf 8412526040113757855876) (lf 1080958479844114472) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 135254830145686) (lf 639585922467348488) (lf 135254830145686) (lf 135254830145686)) (lf 16980598971) (lf 13423370412)))) (node (node (node (node (lf 1335431) (lf 1008913530995081268) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 8486511172588747358248) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832853203) (lf 8191093033839028895752) (lf 14832853203) (lf 14832853203)) (lf 139104664395965)) (node (node (lf 1216014783430647814) (lf 1144040762276560998) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1466535) (lf 8486466149786613104704) (lf 1466535) (lf 1466535)) (node (lf 6510321697) (lf 8781650056275731136526) (lf 6510321697) (lf 6510321697)) (lf 3293467)) (node (node (lf 6862900449933387776138) (lf 14228488276) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103915996946589) (lf 738665109102297096) (lf 103915996946589) (lf 103915996946589)) (node (lf 15906726115) (lf 8707709969688055742500) (lf 15906726115) (lf 15906726115)) (lf 3342685)) (node (node (lf 10625612834976808796184) (lf 783720903363379224) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1794243) (lf 882808893070671932) (lf 1794243) (lf 1794243)) (lf 2023635) (lf 878307490654584856))) (node (node (node (lf 1122437) (lf 1026927930309902400) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 1008901985586118702) (lf 1433647) (lf 1433647)) (node (lf 12839492374438441861148) (lf 8707854069482969071624) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1148555360443547838)) (node (node (lf 14295441555) (lf 105563317338136) (lf 14295441555) (lf 14295441555)) (node (lf 12953526453) (lf 1080989268317175908) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 8117414153830718210074) (lf 1876069) (lf 1876069)) (lf 3326251)) (node (node (lf 10478164998020239958042) (lf 123157382692916) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341855) (lf 74775381041160) (lf 8523341855) (lf 8523341855)) (node (lf 139104127639725) (lf 8191237177614407335996) (lf 139104127639725) (lf 139104127639725)) (lf 3244399)) (node (node (lf 1008894837821505688) (lf 1008900885000749084) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1966304) (lf 107764153057348) (lf 1966304) (lf 1966304)) (lf 16712114389) (lf 1116978478823964700))) (node (node (node (lf 11208302727) (lf 136352865214584) (lf 11208302727) (lf 11208302727)) (node (lf 4362461225) (lf 1135012670757371968) (lf 4362461225) (lf 4362461225)) (node (lf 1135028616763703452) (lf 8781343811501069385742) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889525313)) (node (node (lf 2080579607) (lf 131951865233436) (lf 2080579607) (lf 2080579607)) (node (lf 855787295844221082) (lf 8855446079352376918102) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1062975421309026468) (lf 999883788262293530) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3309885)) (node (node (lf 52229017165839) (lf 15302459492) (lf 52229017165839) (lf 52229017165839)) (node (lf 8657575969) (lf 990890333842407438) (lf 8657575969) (lf 8657575969)) (node (lf 140203907735787) (lf 8781641078763290329156) (lf 140203907735787) (lf 140203907735787)) (lf 3441023)) (node (node (lf 125905424130211) (lf 8855464061865049227292) (lf 125905424130211) (lf 125905424130211)) (node (lf 14295916741) (lf 135805524770924) (lf 14295916741) (lf 14295916741)) (lf 16712122612) (lf 1026927928699289640))) (node (node (node (lf 110512261243017) (lf 1035951072684589152) (lf 110512261243017) (lf 110512261243017)) (node (lf 11363464596172608782372) (lf 8855301942174068244526) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 140202699612375) (lf 7231970431693979353102) (lf 140202699612375) (lf 140202699612375)) (lf 3293449)) (node (node (lf 3825410057) (lf 105564391079976) (lf 3825410057) (lf 3825410057)) (node (lf 11658900736126696767516) (lf 9150621013826612281444) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8121016361) (lf 8191237162221244547104) (lf 8121016361) (lf 8121016361)) (lf 3293511)) (node (node (lf 122608365592719) (lf 126458870415456) (lf 122608365592719) (lf 122608365592719)) (node (lf 178127595151364) (lf 882793492458659872) (lf 178127595151364) (lf 178127595151364)) (node (lf 925807) (lf 1071978765695696990) (lf 925807) (lf 925807)) (lf 14228676692)) (node (node (lf 11745435815) (lf 8264925063722461151272) (lf 11745435815) (lf 11745435815)) (node (lf 8120967255) (lf 7231817306008113594376) (lf 8120967255) (lf 8120967255)) (lf 16846250171) (lf 125357413204068))))) (node (node (node (node (node (lf 286725) (lf 138551552737404) (lf 286725) (lf 286725)) (node (lf 11745419399) (lf 8855274917277769089064) (lf 11745419399) (lf 11745419399)) (node (lf 8120868889) (lf 693629117995892744) (lf 8120868889) (lf 8120868889)) (lf 70926889492573)) (node (node (lf 900812294652502150) (lf 1135030264486920288) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12416622757) (lf 1117002670428586030) (lf 12416622757) (lf 12416622757)) (node (lf 1144037465621479582) (lf 846754803861651470) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3293453)) (node (node (lf 12416393353) (lf 125355600674856) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472891) (lf 9298276037806919712880) (lf 139101174472891) (lf 139101174472891)) (node (lf 1621361844068073572) (lf 8707854082677108604960) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3260747)) (node (node (lf 8191210140627843072142) (lf 126459138850916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1026930679425286276) (lf 1112510064977739808) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1056881) (lf 15302418532))) (node (node (node (lf 1335443) (lf 864793392365174842) (lf 1335443) (lf 1335443)) (node (lf 101166412497032) (lf 8855464068462118993960) (lf 101166412497032) (lf 101166412497032)) (node (lf 14967070875) (lf 8117414143935113560072) (lf 14967070875) (lf 14967070875)) (lf 1139548160517701820)) (node (node (lf 95668115988618) (lf 1144046259834699888) (lf 95668115988618) (lf 95668115988618)) (node (lf 1368215) (lf 9371954901322555981888) (lf 1368215) (lf 1368215)) (node (lf 15101321377) (lf 6051252716781923729434) (lf 15101321377) (lf 15101321377)) (lf 3440927)) (node (node (lf 1286173) (lf 16107536496) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401697964) (lf 1112496869227397128) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1941613) (lf 8781532974780047196196) (lf 1941613) (lf 1941613)) (lf 3318163)) (node (node (lf 88521357631641) (lf 9150548914451132366872) (lf 88521357631641) (lf 88521357631641)) (node (lf 128657491771530) (lf 1062952878165819452) (lf 128657491771530) (lf 128657491771530)) (lf 1859795) (lf 1008913529116033048))) (node (node (node (lf 13221798021) (lf 1116999922857476160) (lf 13221798021) (lf 13221798021)) (node (lf 3154436111) (lf 837768498280611892) (lf 3154436111) (lf 3154436111)) (node (lf 123709890977949) (lf 999873892657643528) (lf 123709890977949) (lf 123709890977949)) (lf 70927023841377)) (node (node (lf 14295474329) (lf 131951596797976) (lf 14295474329) (lf 14295474329)) (node (lf 12953526425) (lf 1135039060915486832) (lf 12953526425) (lf 12953526425)) (node (lf 6778560549) (lf 8117450182627737239578) (lf 6778560549) (lf 6778560549)) (lf 3326257)) (node (node (lf 14832345243) (lf 136351925076026) (lf 14832345243) (lf 14832345243)) (node (lf 12819325103) (lf 693632415926796302) (lf 12819325103) (lf 12819325103)) (node (lf 1135039063399416036) (lf 8707854098070271393852) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3391859)) (node (node (lf 811043) (lf 7084387479601361141788) (lf 811043) (lf 811043)) (node (lf 14698586323) (lf 1112519964609069148) (lf 14698586323) (lf 14698586323)) (lf 16443547861) (lf 963857191004717086))) (node (node (node (lf 9740061028098481635332) (lf 1026937276360065108) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 167133283991592) (lf 136352865026168) (lf 167133283991592) (lf 167133283991592)) (node (lf 69825498701855) (lf 8117288046444081840142) (lf 69825498701855) (lf 69825498701855)) (lf 70926084087873)) (node (node (lf 10671562903) (lf 105563719991326) (lf 10671562903) (lf 10671562903)) (node (lf 1548349) (lf 9150666042126304673878) (lf 1548349) (lf 1548349)) (node (lf 909415) (lf 8117306070738196004896) (lf 909415) (lf 909415)) (lf 3547567)) (node (node (lf 105014166282395) (lf 117661971955796) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115624304824) (lf 1071955127135223822) (lf 106115624304824) (lf 106115624304824)) (node (lf 140203773485231) (lf 8781713136357328388164) (lf 140203773485231) (lf 140203773485231)) (lf 13087506460)) (node (node (lf 125905424130181) (lf 9372062967922403770396) (lf 125905424130181) (lf 125905424130181)) (node (lf 1098999269653364932) (lf 6051171642093026263048) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056315) (lf 1144021519011135528)))) (node (node (node (node (lf 1106053) (lf 878307492130979886) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 1026930677478359080) (lf 1384489) (lf 1384489)) (node (lf 1549304248956272664) (lf 8117288043145546956808) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 68726792364093)) (node (node (lf 17985404932) (lf 1080989267981631588) (lf 17985404932) (lf 17985404932)) (node (lf 93696104730989123072213014) (lf 8265006138411358617658) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510338141) (lf 8781532962685419290638) (lf 6510338141) (lf 6510338141)) (lf 3244303)) (node (node (lf 32437673631771) (lf 138549740404776) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100906021037) (lf 1112467182413004808) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925227) (lf 8781650066171335786528) (lf 1925227) (lf 1925227)) (lf 3227993)) (node (node (lf 35736342749213) (lf 136354877866086) (lf 35736342749213) (lf 35736342749213)) (node (lf 179227241070598) (lf 1112518861070893088) (lf 179227241070598) (lf 179227241070598)) (lf 2023669) (lf 16644137080))) (node (node (node (lf 1089541) (lf 1116999922454822970) (lf 1089541) (lf 1089541)) (node (lf 163834346553378) (lf 9150666016837537234984) (lf 163834346553378) (lf 163834346553378)) (node (lf 1810525) (lf 846751505326768136) (lf 1810525) (lf 1810525)) (lf 115457138711704186634747998)) (node (node (lf 1237139) (lf 1144050657881211000) (lf 1237139) (lf 1237139)) (node (lf 4362543157) (lf 9372026958916594040896) (lf 4362543157) (lf 4362543157)) (node (lf 7181492323) (lf 8707583863400931000346) (lf 7181492323) (lf 7181492323)) (lf 3195173)) (node (node (lf 4093878299) (lf 105564793733166) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808193998979228) (lf 1112511162878771208) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1639378441399517284) (lf 8781641061171104284708) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178861)) (node (node (lf 123705863954585) (lf 7084306414808068325404) (lf 123705863954585) (lf 123705863954585)) (node (lf 7449862223) (lf 1112510067393658948) (lf 7449862223) (lf 7449862223)) (lf 8389599349) (lf 837755301926486044))) (node (node (node (lf 2617319431) (lf 1144021520621748288) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 1008908582655885370) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103322218709) (lf 5903651735997144842254) (lf 139103322218709) (lf 139103322218709)) (lf 70927023808577)) (node (node (lf 14295670941) (lf 11544002588) (lf 14295670941) (lf 14295670941)) (node (lf 16711622809) (lf 1144052857240010876) (lf 16711622809) (lf 16711622809)) (node (lf 125909316706469) (lf 882790197950447642) (lf 125909316706469) (lf 125909316706469)) (lf 3359031)) (node (node (lf 121508719763613) (lf 123158187999296) (lf 121508719763613) (lf 121508719763613)) (node (lf 17114325167) (lf 806234502782550030) (lf 17114325167) (lf 17114325167)) (node (lf 1135039063399366828) (lf 8781650081564498575420) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3449251)) (node (node (lf 1017911383462019235) (lf 8855301932278463594524) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8043744303020015894674) (lf 1071978769118249054) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 974935) (lf 1144001176099864606))) (node (node (node (lf 1188972293469052934) (lf 1008923973604081750) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 483379) (lf 1144037462198173792) (lf 483379) (lf 483379)) (node (lf 105785658228184424664121374) (lf 720654014295048206) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3252619)) (node (node (lf 14429642899) (lf 123155906297886) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 9298194964217533874272) (lf 68723570860085) (lf 68723570860085)) (node (lf 135255904018598) (lf 7231970441589584003104) (lf 135255904018598) (lf 135255904018598)) (lf 3260741)) (node (node (lf 122606352326799) (lf 138552693194836) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115490054304) (lf 1112477079225761818) (lf 106115490054304) (lf 106115490054304)) (node (lf 1144046262788374702) (lf 8781650099156684619868) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 1409163)) (node (node (lf 8412490009117514285188) (lf 109962706878504) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 135254830145746) (lf 8190993954647226564616) (lf 135254830145746) (lf 135254830145746)) (lf 17114833147) (lf 107214867365946)))) (node (node (node (node (lf 1597573) (lf 1135002772938129454) (lf 1597573) (lf 1597573)) (node (lf 466985) (lf 7896161319033439420456) (lf 466985) (lf 466985)) (node (lf 6241869851) (lf 720650715760164872) (lf 6241869851) (lf 6241869851)) (lf 139105067049149)) (node (node (lf 1171471) (lf 1080990367493259366) (lf 1171471) (lf 1171471)) (node (lf 1515671) (lf 1008916280579457088) (lf 1515671) (lf 1515671)) (node (lf 6510338081) (lf 8781641049076476379150) (lf 6510338081) (lf 6510338081)) (lf 3162395)) (node (node (lf 10404369013426366930962) (lf 12483657786) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557073053) (lf 1112473779482869768) (lf 106115557073053) (lf 106115557073053)) (node (lf 893035) (lf 1071944680835235872) (lf 893035) (lf 893035)) (lf 3244381)) (node (node (lf 35736342732825) (lf 138555109113976) (lf 35736342732825) (lf 35736342732825)) (node (lf 876623) (lf 990890335318802468) (lf 876623) (lf 876623)) (lf 2007219) (lf 702645114081869848))) (node (node (node (lf 303109) (lf 963877535526600768) (lf 303109) (lf 303109)) (node (lf 15839109284) (lf 864786797510000686) (lf 15839109284) (lf 15839109284)) (node (lf 68725718556701) (lf 8781532959386884407304) (lf 68725718556701) (lf 68725718556701)) (lf 140203773386943)) (node (node (lf 14161240211) (lf 92369177608216) (lf 14161240211) (lf 14161240211)) (node (lf 4362543129) (lf 1117010368754810966) (lf 4362543129) (lf 4362543129)) (node (lf 15504007331) (lf 8781388854094412939290) (lf 15504007331) (lf 15504007331)) (lf 3162411)) (node (node (lf 6241394717) (lf 136351119769646) (lf 6241394717) (lf 6241394717)) (node (lf 4362592287) (lf 1071955126732570632) (lf 4362592287) (lf 4362592287)) (node (lf 132507057873069) (lf 999889285820432420) (lf 132507057873069) (lf 132507057873069)) (lf 3309933)) (node (node (lf 123708011454621) (lf 783720903631814684) (lf 123708011454621) (lf 123708011454621)) (node (lf 16107962568) (lf 1112518863486812228) (lf 16107962568) (lf 16107962568)) (lf 7852564533) (lf 954848892238331932))) (node (node (node (lf 319495) (lf 126457260564582) (lf 319495) (lf 319495)) (node (lf 130853629116558) (lf 1026926279700283456) (lf 130853629116558) (lf 130853629116558)) (node (lf 1135030266232520916) (lf 8117261024846317568014) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70926889590897)) (node (node (lf 954862087250788484) (lf 116558702215196) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 94905178124558541550665754) (lf 9298167936022699835476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134705543946405) (lf 990876589007536154) (lf 134705543946405) (lf 134705543946405)) (lf 3359035)) (node (node (lf 18144022454295) (lf 139650862661696) (lf 18144022454295) (lf 18144022454295)) (node (lf 8657575997) (lf 882803942785318926) (lf 8657575997) (lf 8657575997)) (node (lf 110620845065368920025317422) (lf 1071960073998024764) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3416479)) (node (node (lf 10773348921001831055364) (lf 9150593952646429409308) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7852499029) (lf 1071986465699643500) (lf 7852499029) (lf 7852499029)) (lf 2023639) (lf 878307491728326696))) (node (node (node (lf 110512261111943) (lf 1117010368419266646) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466531) (lf 1144046258291196016) (lf 1466531) (lf 1466531)) (node (lf 140202833862871) (lf 8707601871202370748430) (lf 140202833862871) (lf 140202833862871)) (lf 3211529)) (node (node (lf 2214797335) (lf 139648580960286) (lf 2214797335) (lf 2214797335)) (node (lf 68723839311901) (lf 9298276029010826690656) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040425) (lf 8781496943784004911136) (lf 6913040425) (lf 6913040425)) (lf 3211591)) (node (node (lf 105014032031887) (lf 136353804124246) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 1062947928685772826) (lf 1613893) (lf 1613893)) (node (lf 7584211053) (lf 1071977666184069212) (lf 7584211053) (lf 7584211053)) (lf 12886040640)) (node (node (lf 3154452519) (lf 1116987276863143976) (lf 3154452519) (lf 3154452519)) (node (lf 6510272597) (lf 5903651732698609958920) (lf 6510272597) (lf 6510272597)) (lf 17114816747) (lf 116559776407636)))) (node (node (node (node (lf 1597575) (lf 1080971125033140276) (lf 1597575) (lf 1597575)) (node (lf 828755251310133384) (lf 9150593959243499175976) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16846135515) (lf 8707601867903835865096) (lf 16846135515) (lf 16846135515)) (lf 139104127525053)) (node (node (lf 1216014783430770703) (lf 1117024658312331376) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1466519) (lf 8486511185782886891584) (lf 1466519) (lf 1466519)) (node (lf 70925010313249) (lf 999877191192526862) (lf 70925010313249) (lf 70925010313249)) (lf 3326235)) (node (node (lf 8043492070650799079562) (lf 14362706006) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100905971885) (lf 806234502379896840) (lf 139100905971885) (lf 139100905971885)) (node (lf 16846266603) (lf 846766898489557028) (lf 16846266603) (lf 16846266603)) (lf 3162463)) (node (node (lf 10625756950164884652056) (lf 7896161310237346398232) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1925315) (lf 990895284127760444) (lf 1925315) (lf 1925315)) (lf 2023603) (lf 109964250251288))) (node (node (node (lf 11074084997) (lf 1035935129564659776) (lf 11074084997) (lf 11074084997)) (node (lf 385063) (lf 1035923583350390830) (lf 385063) (lf 385063)) (node (lf 12839492372788973043740) (lf 8781641045777941495816) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1148553160883421374)) (node (node (lf 12147990675) (lf 13423018008) (lf 12147990675) (lf 12147990675)) (node (lf 12416622761) (lf 1117018065336205412) (lf 12416622761) (lf 12416622761)) (node (lf 7315693667) (lf 8191201130125690634266) (lf 7315693667) (lf 7315693667)) (lf 3178801)) (node (node (lf 10805813403) (lf 131953475846196) (lf 10805813403) (lf 10805813403)) (node (lf 12953575611) (lf 98415418540040) (lf 12953575611) (lf 12953575611)) (node (lf 139104396091621) (lf 8707746011679214305340) (lf 139104396091621) (lf 139104396091621)) (lf 3285391)) (node (node (lf 1008911880453079196) (lf 1080958479038808092) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16107962568) (lf 135802840416324) (lf 16107962568) (lf 16107962568)) (lf 16712114357) (lf 1116999920441557020))) (node (node (node (lf 10134610055) (lf 138551888470140) (lf 10134610055) (lf 10134610055)) (node (lf 7583686697) (lf 1144019870012129344) (lf 7583686697) (lf 7583686697)) (node (lf 1135030266232471708) (lf 693632416530776078) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926889394241)) (node (node (lf 5838675991) (lf 136349911810076) (lf 5838675991) (lf 5838675991)) (node (lf 1126004373065261234) (lf 9150593984532266614870) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1099004218327990436) (lf 8781713113267584204826) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3326269)) (node (node (lf 52228882915343) (lf 15436677222) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788228421268288241696) (lf 1112510063769780238) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132507192090799) (lf 990899678751719492) (lf 132507192090799) (lf 132507192090799)) (lf 3178881)) (node (node (lf 99517413531813) (lf 9150611967044938924060) (lf 99517413531813) (lf 99517413531813)) (node (lf 134705007206597) (lf 130853897240686) (lf 134705007206597) (lf 134705007206597)) (lf 136905708437688) (lf 1080956278874701864))) (node (node (node (lf 756688309476966532) (lf 1080987068958376032) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 93091568025198314593337380) (lf 9150449847353957941294) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610245099679) (lf 8117414147233648443406) (lf 122610245099679) (lf 122610245099679)) (lf 3178765)) (node (node (lf 10805780631) (lf 13423149096) (lf 10805780631) (lf 10805780631)) (node (lf 11658900734477227950108) (lf 9150666049822886068324) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8121098341) (lf 8707745996286051516448) (lf 8121098341) (lf 8121098341)) (lf 3342663)) (node (node (lf 7010483411371519295630) (lf 131956428636256) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459221260487139332) (lf 882803943993278496) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 8657969263) (lf 1071986462277091436) (lf 8657969263) (lf 8657969263)) (lf 14362894422)) (node (node (lf 11342766215) (lf 8412499016312405999656) (lf 11342766215) (lf 11342766215)) (node (lf 6510272537) (lf 8117261021547782684680) (lf 6510272537) (lf 6510272537)) (lf 16846119099) (lf 126456924831846))))) (node (node (node (node (node (lf 155655) (lf 139649520590974) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 900825489865179176) (lf 15503581351) (lf 15503581351)) (node (lf 8120967193) (lf 6051252706886319079432) (lf 8120967193) (lf 8120967193)) (lf 70926889492541)) (node (node (lf 900812294652502148) (lf 1144037459983581280) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12685058213) (lf 8264979113515059462196) (lf 12685058213) (lf 12685058213)) (node (lf 1144037465621446814) (lf 8117450176030667472910) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3326221)) (node (node (lf 101715631349897) (lf 126455112319016) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916399665325) (lf 9372063014101892137072) (lf 103916399665325) (lf 103916399665325)) (node (lf 1621357445350457384) (lf 8781641058972081029152) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3293515)) (node (node (lf 8191210140077751713934) (lf 131956697071716) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276495052932) (lf 999897534305124384) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175194349) (lf 15436636262))) (node (node (node (lf 1597587) (lf 878307492936286266) (lf 1597587) (lf 1597587)) (node (lf 163831125229602) (lf 9150611973642008690728) (lf 163831125229602) (lf 163831125229602)) (node (lf 14698569883) (lf 8191201120230085984264) (lf 14698569883) (lf 14698569883)) (lf 1139544861982818492)) (node (node (lf 783713206178758790) (lf 1135043454868357240) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2023591) (lf 9150620994035402981440) (lf 2023591) (lf 2023591)) (node (lf 15101304993) (lf 6936696432321592819738) (lf 15101304993) (lf 15101304993)) (lf 3178785)) (node (node (lf 2214830107) (lf 16644407416) (lf 2214830107) (lf 2214830107)) (node (lf 9298023808194401697948) (lf 990890333439754248) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429788193594314408036) (lf 882795695508586532) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3514795)) (node (node (lf 106113677910173) (lf 9150593950447406153752) (lf 106113677910173) (lf 106113677910173)) (node (lf 778319) (lf 1112518862949941308) (lf 778319) (lf 778319)) (lf 1859763) (lf 1080971123154092056))) (node (node (node (lf 1105927) (lf 1135012668542779456) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 864790096044884020) (lf 7449468967) (lf 7449468967)) (node (lf 139103053766869) (lf 8781713103371979554824) (lf 139103053766869) (lf 139103053766869)) (lf 70927023841345)) (node (node (lf 12147957893) (lf 136349643374616) (lf 12147957893) (lf 12147957893)) (node (lf 16711688377) (lf 1144046260170244208) (lf 16711688377) (lf 16711688377)) (node (lf 59930162274341) (lf 8191237158922709663770) (lf 59930162274341) (lf 59930162274341)) (lf 3375413)) (node (node (lf 121508719730843) (lf 138550948364346) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325087) (lf 806232303759261710) (lf 12819325087) (lf 12819325087)) (node (lf 1080994218402152620) (lf 8781641074365243818044) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3424627)) (node (node (lf 11208532131) (lf 8264979100320919928860) (lf 11208532131) (lf 11208532131)) (node (lf 14295916691) (lf 135804451029084) (lf 14295916691) (lf 14295916691)) (lf 16443547829) (lf 1008893187278503966))) (node (node (node (lf 1188963496369373188) (lf 1080980471888609364) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 167133284139054) (lf 1135024765385277526) (lf 167133284139054) (lf 167133284139054)) (node (lf 69825364418591) (lf 8191075022739054264334) (lf 69825364418591) (lf 69825364418591)) (lf 116061638510497148659695712)) (node (node (lf 10268893319) (lf 13423067166) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026805) (lf 9150612004428334268512) (lf 35738222026805) (lf 35738222026805)) (node (lf 135255904018658) (lf 8191093047033168429088) (lf 135255904018658) (lf 135255904018658)) (lf 3178821)) (node (node (lf 122606352326811) (lf 123159530176596) (lf 122606352326811) (lf 122606352326811)) (node (lf 869299194305118368) (lf 1112519959374577678) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 140203773452463) (lf 1062957272789778500) (lf 140203773452463) (lf 140203773452463)) (lf 10604339230)) (node (node (lf 125906229502117) (lf 9372080982320913285148) (lf 125906229502117) (lf 125906229502117)) (node (lf 1761367) (lf 6936615357632695353352) (lf 1761367) (lf 1761367)) (lf 8523849851) (lf 95669055479854)))) (node (node (node (node (lf 1138821) (lf 1080971124630487086) (lf 1138821) (lf 1138821)) (node (lf 2751766537) (lf 1035937876733116456) (lf 2751766537) (lf 2751766537)) (node (lf 1794139) (lf 8191075019440519381000) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700)) (node (node (lf 2195460) (lf 1117018065000661092) (lf 2195460) (lf 2195460)) (node (lf 1515699) (lf 8855301948771138011194) (lf 1515699) (lf 1515699)) (node (lf 70925010329693) (lf 882783600880680974) (lf 70925010329693) (lf 70925010329693)) (lf 3260687)) (node (node (lf 10404224882845128286226) (lf 139649252048936) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557138605) (lf 693629112828510216) (lf 106115557138605) (lf 106115557138605)) (node (lf 7449976939) (lf 999887086797176864) (lf 7449976939) (lf 7449976939)) (lf 3277145)) (node (node (lf 35736342749209) (lf 136355548954736) (lf 35736342749209) (lf 35736342749209)) (node (lf 13490495625) (lf 98417029152800) (lf 13490495625) (lf 13490495625)) (lf 2056437) (lf 16644595832))) (node (node (node (lf 73733) (lf 1144021520219095098) (lf 73733) (lf 73733)) (node (lf 1342130966965370914) (lf 9298275998224501112872) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 68725987057749) (lf 8117450172732132589576) (lf 68725987057749) (lf 68725987057749)) (lf 115457138711704186634747966)) (node (node (lf 1269907) (lf 1144052853146370172) (lf 1269907) (lf 1269907)) (node (lf 3825639449) (lf 9298276011418640646208) (lf 3825639449) (lf 3825639449)) (node (lf 15504023779) (lf 8781370839695903424538) (lf 15504023779) (lf 15504023779)) (lf 3227941)) (node (node (lf 6241361947) (lf 123156980039726) (lf 6241361947) (lf 6241361947)) (node (lf 1564735) (lf 1062947927477813256) (lf 1564735) (lf 1564735)) (node (lf 1639378441600868452) (lf 990882086565675044) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3195245)) (node (node (lf 123708011454623) (lf 8412471988117571960860) (lf 123708011454623) (lf 123708011454623)) (node (lf 6375989263) (lf 999906881429028932) (lf 6375989263) (lf 6375989263)) (lf 8121131061) (lf 878307490923020316))) (node (node (node (lf 73735) (lf 116561655914580) (lf 73735) (lf 73735)) (node (lf 131404458745999) (lf 1080966176693944378) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709890928797) (lf 6051225688587089690638) (lf 123709890928797) (lf 123709890928797)) (lf 70927023743073)) (node (node (lf 810733705035399300) (lf 95667980976156) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 9150449853405299277976) (lf 8265105231896812109908) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 134706081079493) (lf 8191345245313766752282) (lf 134706081079493) (lf 134706081079493)) (lf 3408183)) (node (node (lf 14832607389) (lf 131954281152576) (lf 14832607389) (lf 14832607389)) (node (lf 17114325151) (lf 738668412200583182) (lf 17114325151) (lf 17114325151)) (node (lf 1957999) (lf 999902479959965756) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 1351717) (lf 7896161312436369653788) (lf 1351717) (lf 1351717)) (node (lf 1744981) (lf 1112519964743286878) (lf 1744981) (lf 1744981)) (lf 2040055) (lf 1144021518340046878))) (node (node (node (lf 1188972293469052932) (lf 1008923977362178134) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 417811) (lf 1135032461966671972) (lf 417811) (lf 417811)) (node (lf 105785658228184424395685918) (lf 7231862345302922264590) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3318163)) (node (node (lf 10671546503) (lf 131951999451166) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860061) (lf 9371981940512506298464) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108016365720846502) (lf 8117414157129253093408) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293509)) (node (node (lf 122608365609119) (lf 139652204838996) (lf 122608365609119) (lf 122608365609119)) (node (lf 1614019) (lf 1112492472388780058) (lf 1614019) (lf 1614019)) (node (lf 1144046262788341934) (lf 999920072146010204) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 1597612)) (node (node (lf 8412526037914533249156) (lf 1008900885806055464) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1108007568553951382) (lf 8707502788712033533960) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980599019) (lf 105564660129856)))) (node (node (node (node (lf 1138823) (lf 1135014320159031342) (lf 1138823) (lf 1138823)) (node (lf 335881) (lf 8265096200508301541416) (lf 335881) (lf 335881)) (node (lf 6376087579) (lf 7231862342004387381256) (lf 6376087579) (lf 6376087579)) (lf 139104664527069)) (node (node (lf 1215997190170861574) (lf 1117019164512288870) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 2023609) (lf 1080973874617516096) (lf 2023609) (lf 2023609)) (node (lf 70925010329633) (lf 990869991937769486) (lf 70925010329633) (lf 70925010329633)) (lf 3195163)) (node (node (lf 102815008792731) (lf 12886310976) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472877) (lf 806232303356608520) (lf 139101174472877) (lf 139101174472877)) (node (lf 909419) (lf 7231970443788607258660) (lf 909419) (lf 909419)) (lf 3277149)) (node (node (lf 53330676293661) (lf 139654620758136) (lf 53330676293661) (lf 53330676293661)) (node (lf 876635) (lf 1062947929356861476) (lf 876635) (lf 876635)) (lf 2056439) (lf 711652313336627224))) (node (node (node (lf 565253) (lf 1008911878976176192) (lf 565253) (lf 565253)) (node (lf 15839232173) (lf 109962841129006) (lf 15839232173) (lf 15839232173)) (node (lf 12839492374438441861204) (lf 882780302345797640) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1148555360443678942)) (node (node (lf 10537345171) (lf 11543969816) (lf 10537345171) (lf 10537345171)) (node (lf 8120705081) (lf 1117015866312949856) (lf 8120705081) (lf 8120705081)) (node (lf 15772442787) (lf 738675009874329626) (lf 15772442787) (lf 15772442787)) (lf 3195179)) (node (node (lf 51131384602653) (lf 139649654702126) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228341791) (lf 1071931486091722760) (lf 4228341791) (lf 4228341791)) (node (lf 139104127639781) (lf 1071946879858491428) (lf 139104127639781) (lf 139104127639781)) (lf 3342701)) (node (node (lf 123708011454617) (lf 837764099160358940) (lf 123708011454617) (lf 123708011454617)) (node (lf 1835208) (lf 1071964475467087940) (lf 1835208) (lf 1835208)) (lf 16980582645) (lf 963856091493089308))) (node (node (node (lf 9597689991) (lf 131954818703472) (lf 9597689991) (lf 9597689991)) (node (lf 130854635823246) (lf 1080969475228827712) (lf 130854635823246) (lf 130854635823246)) (node (lf 1008927827197329564) (lf 8191048001141289992206) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70926889590881)) (node (node (lf 954862087519223940) (lf 117658213859356) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 105016045559963) (lf 8412724221582542372950) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099008066820260036) (lf 8707863086577828479002) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3506491)) (node (node (lf 18144022454287) (lf 14228717652) (lf 18144022454287) (lf 18144022454287)) (node (lf 70922862567457) (lf 882783600276701198) (lf 70922862567457) (lf 70922862567457)) (node (lf 110621361578709332567638062) (lf 8191345268403510935620) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3383707)) (node (node (lf 95119098552483) (lf 9298167905236374257692) (lf 95119098552483) (lf 95119098552483)) (node (lf 121510330785989) (lf 1112519965682810988) (lf 121510330785989) (lf 121510330785989)) (lf 2039929) (lf 109964250382376))) (node (node (node (lf 92919001325701) (lf 1144031962425442390) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466515) (lf 1144050656337707128) (lf 1466515) (lf 1466515)) (node (lf 123710025162911) (lf 8781388847497343172622) (lf 123710025162911) (lf 123710025162911)) (lf 3227913)) (node (node (lf 1677910025) (lf 11544100904) (lf 1677910025) (lf 1677910025)) (node (lf 68723570810909) (lf 9372063005305799114848) (lf 68723570810909) (lf 68723570810909)) (node (lf 8121098343) (lf 846764699466301472) (lf 8121098343) (lf 8121098343)) (lf 3227975)) (node (node (lf 122606218076303) (lf 139652339056726) (lf 122606218076303) (lf 122606218076303)) (node (lf 178127595274309) (lf 98416626499610) (lf 178127595274309) (lf 178127595274309)) (node (lf 7584211053) (lf 8781713150650979549278) (lf 7584211053) (lf 7584211053)) (lf 13087801408)) (node (node (lf 6912548903) (lf 1135001675372658728) (lf 6912548903) (lf 6912548903)) (node (lf 8120885333) (lf 6051225685288554807304) (lf 8120885333) (lf 8120885333)) (lf 17114816731) (lf 123156846174304)))) (node (node (node (node (lf 1204363) (lf 1116999922052169780) (lf 1204363) (lf 1204363)) (node (lf 101166412513444) (lf 9298167911833444024360) (lf 101166412513444) (lf 101166412513444)) (node (lf 14832853147) (lf 8781388844198808289288) (lf 14832853147) (lf 14832853147)) (lf 1139548161054703836)) (node (node (lf 96217938911367) (lf 1117024662070427760) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564839) (lf 8855446067257749012544) (lf 1564839) (lf 1564839)) (node (lf 8657838113) (lf 8781713106670514438158) (lf 8657838113) (lf 8657838113)) (lf 3375389)) (node (node (lf 8043618172539944263818) (lf 15033794656) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100905971869) (lf 738665113665699848) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040943843) (lf 8117450188125295378468) (lf 16040943843) (lf 16040943843)) (lf 3211615)) (node (node (lf 10625756967207516225564) (lf 8265096191712208519192) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1925339) (lf 1112510066856788028) (lf 1925339) (lf 1925339)) (lf 2056419) (lf 954846693215076376))) (node (node (node (lf 13221568645) (lf 1080969473014235200) (lf 13221568645) (lf 13221568645)) (node (lf 516143) (lf 1080959579624177710) (lf 516143) (lf 516143)) (node (lf 12839492374438441811996) (lf 990866693402886152) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9408965512754617893054)) (node (node (lf 14295670931) (lf 116558433779736) (lf 14295670931) (lf 14295670931)) (node (lf 12416622745) (lf 1080990367828803686) (lf 12416622745) (lf 12416622745)) (node (lf 7852630117) (lf 8707709964190497603610) (lf 7852630117) (lf 7852630117)) (lf 3211569)) (node (node (lf 103914654638235) (lf 105565599039546) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575599) (lf 74775381598216) (lf 12953575599) (lf 12953575599)) (node (lf 132507057823917) (lf 8781532987974186729532) (lf 132507057823917) (lf 132507057823917)) (lf 3309935)) (node (node (lf 1008911880453062808) (lf 6862972507520915324956) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 5839167571) (lf 1112511168515915868) (lf 5839167571) (lf 5839167571)) (lf 16980549861) (lf 1135014318951071772))) (node (node (node (lf 11208351879) (lf 139651400097918) (lf 11208351879) (lf 11208351879)) (node (lf 7583834159) (lf 117661167353942) (lf 7583834159) (lf 7583834159)) (node (lf 1826911) (lf 6051252710184853962766) (lf 1826911) (lf 1826911)) (lf 70926621089889)) (node (node (lf 5838725143) (lf 138548935098396) (lf 5838725143) (lf 5838725143)) (node (lf 9224227824150620029082) (lf 9298167937122211463254) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074083391570215076) (lf 1062934183045595162) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3350935)) (node (node (lf 86441664369572614550765582) (lf 16644636792) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115691421857) (lf 1112511163281424398) (lf 106115691421857) (lf 106115691421857)) (node (lf 140203907735783) (lf 8707863109667572662340) (lf 140203907735783) (lf 140203907735783)) (lf 3309953)) (node (node (lf 95119098552453) (lf 9150666010240467468316) (lf 95119098552453) (lf 95119098552453)) (node (lf 14832804037) (lf 135805658988654) (lf 14832804037) (lf 14832804037)) (lf 136905708437688) (lf 1080971124227833896))) (node (node (node (lf 900803497552822404) (lf 1117015862219309152) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11363716799950966136882) (lf 1026930677881012270) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 140202699612319) (lf 8191201123528620867598) (lf 140202699612319) (lf 140202699612319)) (lf 3195149)) (node (node (lf 10268893321) (lf 116559507521576) (lf 10268893321) (lf 10268893321)) (node (lf 11658900736126696718364) (lf 9298240002412830916708) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7584129065) (lf 8781532972581023940640) (lf 7584129065) (lf 7584129065)) (lf 3162443)) (node (node (lf 8191075032088930599054) (lf 136354475212896) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377215173) (lf 882793495881351200) (lf 125908377215173) (lf 125908377215173)) (lf 8657969261) (lf 15033524320)) (node (node (lf 15503532199) (lf 8486285992607378423848) (lf 15503532199) (lf 15503532199)) (node (lf 8120885273) (lf 8191047997842755108872) (lf 8120885273) (lf 8120885273)) (lf 2072701) (lf 131954482970736))))))
set_option maxRecDepth 524288 in
private def p26106 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c35581a29d5b361c0494eab80860e1a754c4810baa03c41f84ea783f6094a73cc0891cce120c05083c31cf10b7613982dc9d4b015c6ec4e4b8832392a718c5d51c613a8e290851f0b553a861a9819e9d3f1064251814b08b13a760f7828505553a6e12080969d33126421b4e978296115a74ac4a7076d3a4e01383a49d2300f4083821b010d3a3e2ae83a49d1b128c6f44e8b8be60b72744c3730b553a1e16283629d0b123c21d4e839b961cb2740c10100fd39fe1b7838f1ca139f639982fb0db31cf436c46878dbe1a1a355c73d0d5539ee35f82668d6b1ad43a786bc9cf301741f84e778baa0fc273ac419090939ce2e086209ce3022c737c0af0c4d39b60448057014139ae09980909cd300bc0474e678baa17442444e658baa17442404e638536169c27445078a0e0dea34ac08d0cfa19fc3a787510d2a19d4088800700d1398601780688d331cf434c4e5f8422375272ece53011d396e30681390a5639666c380909caf1cd438c4e5584ee09d40154e539b0e14aa6e9c02f042e374a48ac2d312291b0e39286c29ca3010c1ef83829c9f05a40b582aa8e6b1c9439a4e3b859204226fbc39f090522be2fb85d108e218da455c55b0749212e07683ee908f17441a48df68c77174431d48439156210c42386411095210e3268659115d20fe41f8843114e196c44e4def838636aa344c09900ce1a243a78672830738ec0c18def10fd393614a8291030d392e25184589c93023c33f87510cea019a384c70907311b5625384588d3f1b543ab869f02751eb6169812d0f59391e0348e458e9619da50cc5cf143138ae2ec878c8bc7173c2f14e0784a2081c2b44837801e005c16282c300f9064e1d0848503261202397c7510e5d1e6604580891c55177e16685de833312bc6f34193811602241a080f102f9063e0c98837031e1e8a0c9c19903261e620ccc1991c0d390e1a1836a9c830a4c1b542d584da043416a4e3f84da0b5271ec295052205f271dc183108526862e789a09c73105c0ae81109c6f0a841b546e98ea21ba271ac61d08b138ce01b8e2d9c5a0232718c3c307e138be0478e2d86f21a1c36f86f09c570d2c12882a502f938a637b874b0d19383e70787669c470eac02880911c0b363c04c48a1811238123cbc7570da9064e0c98796831f063c0cc87c6900f388c40347638ec622843b34e27825e2fd2712c5c301ad388e3f7864d100138860ff84ea8bbb173c2ee4e1f8b9e177a70ec5bf0a7a187a70dc34106d538662e782cb0bbd385e2d086229c2b0d342b548838b7e220a709c2c30da30d0c1b246a5851a1b4435248158cb22052706c3491c1909fe135827e9c2317442f68636914306343ba483f9142196432a883e9143228433088469c1f022c044847902fd383604582730bf20b8a010c2370042003c29f81ef0465382e2a086249c1316fc3114e0783221f02702c56304a9380e2f68620910714f431041838306220c32c88368307195c331884682ff05fc15081829c0306746ffc67f0ea21aa26fec5c30c4537ee2e785b91bf20a4c2ee47438b9e16f416085dc8ce319c43a1858a9bf312bc27546e38dc61b263aa86c89bef17e431d46cd8ce21b341464df5840e15842764d8384e6360a6f9c2730ba217e42d5428b84e20a2a6f8c021001e07bc0f6831d046d22ae45388ab0c8e210a6c1c5f91b0537be32e88a69bdb145429542578bda18e212ac255053e095a105c1c70415189e20f811c8c4b189c2c78624942b173c2dc89a085b709cc16d45e18b9e1782270c5cf1429136e2e98203096a13a21b6c4db0b2213821b4c36d05220da22f0c2cb0b761782579caa515e6198457b4deb95522c143238b069bd3052c1ef84569bcf171426b4de5868618ea6f1c2c904453786084816f05551cae16281ab0211141e37785070cdf19bc3954dc99b8a37246efc7310dd71d2c3754ddd8586088c6edc29f06c9286616385e28da31d3436849a78b9e0b2c2f1447b8baa156c1d283c908f617dc1f782a10c7526962c785a107c908960ff84ec84430884149822493430b2c2f0499f933e26844d283f5134d285e16685e2942b0b342f049a3934628641fb8a1693470fec2008a14933f26744d183f7133d26761fd84011339376604480a29baf16e42ed4dd5806a374e0478dd184ca373e33f87510d7d37362c08dc49b971d3c35a4dc9898200cc1bd4dc7811e19b6340866d0dd60dea6e2c4c10a51370e3418dc18e7a1c5a6dfc4c700720dea6dec031042601a235cc66f0d7136ee28c83a49b7304040674db78dde1ac639286b09b6b04e421d4db38b0e14642a346b78ea21ada6d8c0511b5f092c04d4d899b121ada6d6c425074936ae01a8d85011d36a602780689b4f145c12182288bbf16dc2ef4da58072084426281d49b47020403f82c9043d3686162836a8e8b1d543a246f38e9e1bca356c6ad0ea219d26cfc5770a51367628a85289b370a3436387570d99366635a874f0cf9365e028809a9b2b161c1dc4a6389ca298a6c9c09b1b230e541144d8f8cfa36363a786889b171d3c34a4d898ea21a2a6c3c7350e4a1a126c2c1d50d021abe3a586ae8183174423c863a816f02dc060802a9b070d241714d81869217e416f41e583b6079401545678ba2159c277c20709dd28ae6c08b0109fe28aa6c0c4f109ea28b26bfc0e907dd077e0eb81df0055) (q (ReplayFast.packedGroup 6 0x3f1e04580af019e076401545c9819e17240684def842237ba7e2c16d1cd93f0e1f48f4b1f623ef27e0c0a31c9e39b27dfc2bd05153ef61d484e507113eee01b84c51b8d3ee628e851b0b553ede01b8fb29f6b1724145438d871a08ec271856a9f671d240474fb18dee1c52285c66f0a153ebe1f4838a9f5b007c0684fab8bb2124c56e4fa98d0e1c227d3cf0d0b5614741d24fa58542095a7ccc02f1f313e8e1b783a49f43145c37f4f9f8af217643334f7f875e3dfa7cec4d31df53e6e1c68e291b2d3e661e983790de203663438e6880db00bc1078e690d0a1a043588e450dd639840368379001203cc1e781d304f2034e06c801101a53e5e1078f959cd22e7c7304f938d1619fc0474f918992133c1bf8f0d08b63e3e29b83a49f1b109c2d54f8b973e023a7c4c5451dff185c3088f0d1dfe16aa7c3c1631e753e161a287029f073b2c7c0cb9f1cd13dfe0ae80988e931d2433e4f7d89a63a2a7bdc3e912b13de62aa87390e761adc37b8da71eef00241c64f75806a070c0498d991b4d3dce3a38f718d1619fc0484f6f808a134c75f4f6d9b3208a27b5c0a100ba0aaa791c21700d23c8c1bc4f69882a04527b3c41108713d2e2088f4a9ecb1bc47b1c68701193d8633e808c9ebf0de437986e69ebb13141bd4f5b88d63d6639186f89eaf17043114f558de619ca7a9c0eb01de00aa347c6990d1e02627a8c6050b0614ba7a7c01900fd3d360e182289e97123421c4f498706171426c4f478c0a160c2954f458a2a1bfa7a1c6730de60e2a7a0c6930e593cf679e82289e7f016403e4f3d8d761c2279dc13d1e553ce633e80909e6f00dc79ac3d306f13cce1ed85aa9e630e5c21d499d827a2672797c4cd09aa16aa792c0411e493cb6272838c9e5702bc08e4ee5805e0232771c1011dc93a2e02183df1d7d39be01b83789c730fa43a54de181fa040c155499d815e03423afc41b083a13342d54757848202723aac515048208aa3a9c4850ea317e41a482dc8e9f092c6cb474d82ba38e400380988e9701441c547499b1a1d1e1208d968e7b090404d472984e63b8a393c0e51bc118b6203899c8b97172c316462f8b9618ba13dc26b04f509f6135827c850309ac1404725827a39ba381c2731d151b7e3a687028dbb1b7c36e46bb8dbe1aea359c6df0d651a7636f869c8d231b7c34846ff8ea21bfa350c7270d411c763aa87528d471d5c351470f8e4a1d7a36dc7250db5038639e80e08e1b1cf4387470b8e961ca2383c74b0e191bde3a586f687831d3c1e046938e9e1a4a382c74f0e39162e3a4858a8e071d1c2c543c18e160f021ccc70507311c0638183988dff1c041cc46cf8e0e0e62349c6ff07310a36367828c81c31a4c0704d978756365a731c03f0709177e2e785de9c43174c710484b8796212a12bc5d104ad37d62e98df49bf3174c6fc4de58ba23792313c08b0c4d285e2e78a169baf173c6eb42258ba6089208fc08b023d046e045811a8243022c09041238116048a053c089014d18de2e8863685c709cc17142e184e60b8231fc5d10c7d18e62e88638823b022c08e43cd86e20f322edc5cf0bb518f62e8863c89d7174c27544ef8ba613ba273c5d309cd13a62e984e889db174c27644b986e612e21c2c36f0709073613a81cc814b022405240a1811202826bfc5d51afd0fb62ea83ec87df17541f743f38baa0fca1c3c36f070d16762ce8e629e530f3c22b47238e7a1c8a793c5d90a153c961558103050a033a791c6e90ce90e1e02283dd09aa0e1a786c41d1e1939be0448e6e9e430fa41cc838b0e021d4437a473f8e4a1cfa78fc62b0aad3c760a58101037d3c6e01b84c71b8d3c6633a868b00ce026407981530375016602c805b05553c5e1bd8ddf0a5139461fc8066810f0dbc7284085810a00340434f158c1a10ea789c04f1cc11d160278edc83e70a342c587450d9d07ae0f9801303d5028e044805f049a028a788c3c508553c3e0b882aa9e1b106c2d54f0b80160452372c0371b8d1b4e14686e50da51a5e3a886969e1308dc0f9438386de0e0a779c089084a05dc7794f079e0e049c09a8cba9e0f33bc0978ca69e0b085c0364b9f8cea19fe3a8867e973b2e745cf82aa9e0707841104f0186b618144a94eff86e20e9277ecebb12993bee1b7804507093b2e0178eca9df334e43028d409b0309cc6c04ef79072213432588448e2f1c5c39e86ec9deb106422b4ef3823a00640504ccf825a04e46674e6f82c639ba778c5f70c753bbe306852a9ddb00bc10b8a33811e373c1344695805e1a52517ca2f143e192c5194eeb86aa00bc0478ee99b9e099a759c2c51d660422773c0571dcb00ec03e4ee39d161162747c0891d1d3b861b488d085bf09cc1a382de9dbf19fc3a886751dbb03e40334edb826604e40968caa9db318344a94ed785a624fa76ac955129a192c4a84ed3814a158c2424ed1893a10ea747c0a1014a00747474ecf8b563a8c1b983a487e317541b883f08d8b1b7c36241bd837a06ec16283649d9300347644ecd8436041403e4ecb842e36a2763cec702293b2600d81e89d8f002c1164ec5897614a2761c0371d8313046e34ebf86de0e1a75ec49b08713aee4a783b312913ae610b8eb781f201b233bc0f9033901be3a5867700db01bc000806c9d6b0f4c7194eb385420d8a758c3dd07ae3a8a755c36f1d551cae072872a9d5f) (ReplayFast.packedGroup 6 0x3f623a0c6bb0e8144461d9897ea21f12bc273510d8bb2257a7aac3b312b936a60278da91eaa3cb26e8cdd10121442e30482faa2131ae4116510785a604c408a40b38166058408e5105850e07a2881c1431de5175e05680ff01a914266e180908a0b134426585aa8563175c3a185090a0a083425d81ea85030ac4140510180820a1c0f7802504ea071c79250ff862e1892749c08b08520b6474950b1875642c287ec61d094e05342a5845909a2132c7864dc98a2a372287dc51920e63bc41d2438d80a23634379838d01351b3e28a82d307321b3c34c86b9022a002c84950339c72014481986fca1f310540958110a1ef362c6e58113044e43d60a99058a1631bcc6c680510e9602641f390b0a1e70e7c299845aa1e312841db4f29824a3ca2877c125011943b60178135200543ae07883eea1d310ec7b1cf630e3508be11d822ea1cf04d4856d0ad012112ae1aa84aaa1cb013436650e386863a1a870c2dd024112ae1ad8cf283e712ac0f950df824e423a86ec0e91ced436e150829102113a4e7498120a1b3237446a83f711ad3fb60068fec80cf013c0334e49809200bc72450d791ba100446c50d580820354869c02503dd43467f6807ca07300ec81c807ca19f0eac3a5406f80de1a02866c14f01a5432e22685c10c3d432623c834f0c7903260648c6f098231d2064c4c50986322a05dc0c9017600aa863c3ef133d296e7978a49808a3afa523c14d065129165228a5b14920b9c5284a45948a292c1768a46948b0bac1798a44a18b039c071802aa187052c1ef804301ad430601b808e8e9b362c6c683af0e993f4e260837a8e3b00dc7e9460f8bce18bc307871d0eb142fe10b8211183942f601b8e2ea177174c2e88568a08301040674f23815a033a569c0331e452b4626084c31725267e4cf862d159f2b3c1fe83f915a52b3e568840315b918b6202862d07fe2b3a55ecd9716c12aee02080d301a209c48204a1394262af455d850115852af627f85031579284e5088a1309fa283285ccecb186542de33e808ea16b05dc73650b38aee14aa858c153090542be0978415022142b66e18438a157105421d50a98696094a04bc2670d7e1af433f8d8d011e000404b5095824e02420cec135033a1aa4353867f1b1a425404650a781de039403f50a5806e4192851c7050dcd394e72980928dbb1b7438d50a1874e0fa4808509f87a61c5e1bc8717087142760b180a0a137058c7365099820a425e14180cea12b000404c50938a2a08b2848c04f0715423e01b808ca11b1d0c0f4508b8c7a18dc148858f0bb942262f684751bc9421e212811e8be300ac72a8201055517be2f785f107494216006801b03e1420e127816b01494206121822aa0a300d42619050a0ff129c1dd45eb8bd638fa1b3c1b506220d9a317c5e70c5d41f667c860519f941ee1a6856304ad41e619a835c957322ac31c4117822e0b7a507cab91426283c2798a0c957341e428084fb157141e656084f5157941de28c8548a0eb17b431d4e8588223a12839c419074941c601a808ea0df115c22e840f0bfe1a4c396852a9bef37dc240834f0c7141b628c85449f1314647c483a4a05340a47954fdd883e3f7408e506b873e151a834c39f08ad3cce1f18f32a0cf00bc832c1350119418e1e79061825e105421c505f9b8210da82ec13d02ce3caa82dc16d014140867a584112041416611d80a4a0af147428d83dd07ae16aa359c6b30e6d1c06796850f0e0141561098daaa0a7070c0ea50518a52413e6c3808ea09b363435e504b8982160478b5049884a061279ac0331e69411e34586e906f1411628c856ca0871a443845041815a0aaa7fdc23b1ff537262c08dc8a07f03cc06a503d87d211aa7e7c0391f9d36de6db81d49f430ea47d0503b82f2028281cc01901a940be34b86b7205e044281bc4230842408a7a0cf410a5140d601c84c706f93af620a8ebc9d37014474d47018dee1c02819c6911fcd40c628a8228a05f002c1144daf876236ba816c2a504a540ae22c84570b8217bc2d543498bf20d2431c5029868e0482813c70d0df1409621484272047132426785aaa04337041cc501f8e5e367a75ec3d31d79407610184b50399406e01d83df1d16034406b85c7020a0a2a80cc2ab020a3b9a80bc0f107e5367e2878d9e9b9b14546e65015882e404e1d68692a023049c20b815908d61c7c39086970dee0444003838aa01f04d475a424d849a093c155500d87b23ee2805c67d0de61a1435c8f2d0012369a804c3f90339401e0bc817b05550f2e1e58e769ecf12447b35005828a02bc09050039ffa1d127a1c745009e0e9c1f48f42a0030e9409085fb05b93ffe20c84549ffb19d433f8ee49ff7054c0534ff9852206027fbc159082e04427fac05d00be0aaa7f9c0450852109c7978ebe9e5b0ea47964f0f82ea3c3a7efc0af1fbe3caa7f8cfb907493f7e09081751fbd3b7e0248ede8d1f10540ab868f02213fbe08280589fdb006c0f74feb9d4636b25cfcb9f0e893fa607f82aa9fcf0ebc0ad80989f130dcc7c44fe580a20eac0ab81271b1f02646c7808c9fc7185c1f0845a9fc314646d6c08b1b593f7e381845a9fbb116c0908fdb868e1c0a7ecc2131b513f5e01b8fd589823f4e336808c9fa3123c21b4fcf9b4a1ac43778f5c9f9b11640b287029f970fa47de4ab389ca2aca7e4c2c3043d))) (q (q (ReplayFast.packedGroup 6 0x354e30e822e9a9f10442354d498bf6148a236c70508d9267601d8101133909be137826d1ed1350670a85689a3b0fa467bc5d91569330e20c8c858946115a616c04122092eae7378f29211d2ea60a28e7092bb0e3c731474b8b0214a2117c41f028e116a0f1c13f05ae059408d419d8e963e0c616822f1a820e3c731803f070617141b78bab1752446c1db84a11a92078c0ce805b1bf2234c4ae815109ca0f6c7f58d54833b34743a5822f1a823e0c616838f076e12846a4848b223633dc1dc8ba9175600fc8538c851cc60e0c2e2836f00fe0204079819d02ae330c0458425074a14c425884d903b602ea68ec74b045e35047c18c2d071e0edc2508d4903c6122c01f8383079e0e4c856474b9f0630b41178d41071e34743a584a9076d1d2e6a78f83185a08bc6a09163190a0ebc68e8d4903c600fc1c78383079e3d2c1f487130de61d2a0f1cf83185a08bc6a0838f1cc600fc1c185c5024a04d40978cf7198604040578085019e078c7df4d1d9f0630b41178e7f1a811d5e01b8f5c845f3e0c61690ef1eca0e4c1cb840f0eae353c1f48411082e35246618145015e3f7409086ef0dce0b4435c86f30e963ebc6428009045e3a923abd0ef1eca0e5c1c98f83185a347467b80370eae330c0938fe5082a32146a48ea5094208ec1dd8573011a3f5c3428d530e7e161c6aa84e50aa91d5e8778f6507263e0c6168fdd216a1b9c6428d8d0ead43be7c18c2d1a3a33dc01b81531cda32147f2815b1986353c7ee84250de23cac34390ee9ecb3e0c6168d1d19ee3d946618fdd0dce3634382919f1a9e42d474d8c84a33f12541f483a708d53f760578e6f079e0f4c6a481451fb93d9668e8cf7006e049c7b2837b1cde13041e98d531a92023433e8d8b0de604440038f2d1f5e35546a785871f9f12841dd4f659a3a33dc01b81271ec9347601b8f83185a2eac5d48fb7190a015c7368ea520b6353c1f483a702023b9c0fd8e4f043634747ae86e71f9e1bcc004838a9d0300ec740519d894a0eea8cdce6d21523a92283c4e50a0d4666728838a9b53085c6d4519780c646561c883b6a32702e4015519188860e928c7c3cf217946360318390a0ab070c2629054a3170e94744c3711d112e7e5cf808e9d6f085c75b8680a31316ec2ed5187871a19ca8c2c6f3009e3cb28c1c065001207528c0c00d1bb145fe272895ca2fb10441d38692a0bb109482e517b8c5215a28bccd8d0e7945de7ab8544a2eb013c7d75173811a45c63408e451d951bf60278faf01b21bf28b7c04f0cfa45b63798fae9b6f36dc1bd516b815e048a8b4c3cf1cdd364e1208d92a2cf12841da516587860fb28b1c0571cda00fc1c783b7035a01fa8b0c4112025457e1c783b8a2bb12ec74550a780ae39b48538ea49f0b0c347c2515b815e046a7d7c3a71f5d45662b283a49e0f16d413f4edb9db63c1a0c9c3a1032606ac2425157874602247038254a2ab0a1c0f851538b6609fa145c5c3051545461638e1ea29f31841698c4ca29b16dc2ed4e3f8bd238fa8a5c34d0c79452619386e3868a0b8a1aec6e306b93c2e1a2856c91431d0c421c9a703dd08ae6e58d8b0456089c1cb8f0a902b0d3483a480b907e210c450880b102a20428a3c3a10116054406684549ffb3ff403451458b0e08da8a1c4bb0e3944fe27f871c8b7b44fc08842c1858216f4145438d87560e3217ec12d05a6024c17e86d98db21a0a89fc393013142e61d084a708ad3cee30e85489c6b053471a47c588c211943e24d6586e243725dac7810efe00aa368c2c70da11a465d98bb5217230cc3488cfd1ace0d6c6b28c8b00ae39b47528f3b214e0ecc24f85d92277253450c897ea14f0d2c03f8081214e04140fd82aa9e7742e401d8c329acb09043488cfd1ace0d6c2b9809704ce054c0ab815b0d7e33246af867f084a02440928f2a8d23359434885630476359c85c8c331e76357c7e28c8b094a0eac6cb85d90d1a1bdc3a583e7090210646ac913b093225fc2ed8743142e44fa348cd671e76357c25286910832356489d85d9093224bc4bf890304b628644a646919aca359c85c8c331e76357c7e28c8b094a0eac02885d90d22120c240815301321a3437b874b2286285c3c7878d1155450e6b390b91866176489e91418bb6269c3a1913f8b7640e289ec97f07fa231a348c3ab07ce1d2c37e86910e8d373e1348dcf012144ee6b389a70bb212644bf4d65a17230cc79d8d5f1f8a322c1d88d649b6316ec27043b1876236c40288e291e5944e64af9137942e269c0424f3b9e76117c1f48d670bb225644af913587e60a542f14f3b88be0ecc1d383e91e7638e41c58c8b008e02840b483f31ace124c4b84f3b9e76124c6b34f3b8df21c8c1f483a70766117c4b8913507e60fb466480f107923cea89ad0b91866105c235815302ba39b46455133934e285c03e5131862a0da281ec411207944be09a8090a25b04e4048512b8386369a894c61b0b55449e20c9126a1cb049c046404b8096439285cc02f00c6023c3408e452171449e2508484a20f070c116504d8e7a413413250f7882a0b4c883800b21ed44961ce8570a24705d40579000a2431ca4090511f85860daa885c3552215420628b90809d6f391475b511d82a6029288dc4a5076d44661a382aaa22f04040425115889a035a313c0af1e76109c31391138b920f940684fd98062) (ReplayFast.packedGroup 6 0x4282948c13525214ad60938cd297af184430b853b23152f565ea8bd7055549b60b1926c9c2f164c70b52b387d20e22958c62b130540667e39018a55f03940c052ad8246047409f82dca253185489452ab8b22148a94cd29918ca04cc63e52a987b202c40684e279c4e04d40938bfca54f17141f285a509b94a96087811300160e5c11652a3a54604b409c8cd0a54732fc0978d44a48f491c65f813319594a8618d80d497570e54250867d0dce2eaa94fc3cf208d4a7694e81330272341294eccf3026a3512102c5f1040a0aaa930c12f0e990e4e1698392872b1284930439387260e54763529b889a1512642c4190296321294cc1350272318294bc6091d092b861f484930c562b8294ac39f08b54a4e76f808c9deb128477a5291824e3342947c0af027a033a946cd05025e32b2945c30901ad4a2630e854a8b37166c1f24e279c4e3032879c61d21e54a1e0ad8e9a9fdf00ec0408fef01094a161a1856c9fbf0f3c7ef528382863caa940c27104ea07a293fc0ff1e7d49f60998135184949ee1099052a4f30e441dc52779c3e17742dd845a9d3b01048fe801b00ba3a727edcba9200a3f6c8ea52758bfe0bfa91ac271246949ce07c8688a4e303cc8e7526f8c523b54326865312fd49b609f81b89e4b04f4792521ba4363cd2935c3af0d25413e827852ea4d3168430f4dc58afe37128ffd1ff06f51a2602486888adf17442b75267804a004c06b526584e209cc19152638822309a792c0af1e49498620c90b0a4bf06fc8a8845ca4bb12ec6e3525b806e49668278dc4a4633e34091409b811e1a1433e86b91b1a026a346c68d0dee352204dd231013538b601b83d3027238b290dd21b0dcd495e169812d04563d8292ac67f0dd22eaa768c1351da1494e093815923ad3b463028ed0a4a300dc22a8459079e0494716524f883e051c22c524d8076429a8e7c287239d3f7e0a2841f1fbd46660279198a3ab05148ea4fff89423ffa880c5851ba542460a4910080df083c03790709ca342440278e50a49712548e9500987ea40226cccd99212549262518e749f83015c9118fc0a48f04b40938cf2a48b143c2ba8dc49fa700dc7e951cd82824732908c0ad2421490e0a5845ca3570e9c8d552418e6e48fe3439070a47b0dcc0e4802a8343125c1ad81a093b714044ed523b840e13b291cc5bf09bd48de0a6845ca46b0aec155523389761b92918c009206148be05883e4a45b0b4c8404e579cae14ba915c0a10032033c15d81b8850b0a1406952298baa174424352278c1a14ba912c2430a2e070c79e46ff8dfe1ce2098c60d026210ea911c03d020e448a910c1fb043d487e19f8364a43b0cfc1294ddf86f6377c296521b8de645d290cc1531751485e1e18d7f019d3fde34b8ff6a42b143c1d486fea427253c4c9863d868618f287bc13121ed46a62fd82e0825304a416991a8a42302bc0c0520f8486474273ec3551cf9483616882faa41707bc01280d6a4130d4c1218266a1ab0a1486a5207a3061bba78bc5811e2d47a608291e89d7b370475e5205800245b2901c31b03dd4806377902d8e6a3732150c2a1205947fe37787350a5d47f6138827503dd47ee13b827101a943e600190f8a3f313043c251f78a1a14aa8fac27104ea16542d384d703dd472601d80ff015a0342146c4e5239108fe10d8219055508f611e823f051947ce1f085aaa3e3050c09051ef897636728e9c3e923a547b60048faea3d7039415551e9850a41028f3c347064d47963798f2ca3c705648ec51dd829e115a78bc4c10a2a47740028f16a3c33c3c5d446cf882a04c436751df8e6a36728eecdcd1d0640c2766c34504a505e601e805702f23b328e4c5172391476e14390cc9d9b3b3415551d982523a828c1c7350a2a367435c86b120a609747a6412b882a04aa73ec5830c0e39f4295472f8d6239148c144398e5e14ba095c12b0871475e1ad8497033d475620f845aa3a7056420b846a8e5f09a439786bea3a30d4c09482d304ce08ac35e51cf815e050c82051cd883e047a8b5c42522d5472e81583a4a393090c2aa51c786b609a28e2c133033d43be20f90eea00b107c80251c3893a0d5c0cf51c18112015c01e8e54a37f015c1c840b5a34a048405a8fb8a37b45ac0a851bb806e04bc7b1cf63237140ee02e903aa3731054097843aa36f0e7c2a451b5a36a04b409c8cd2a36b33040978d46a1e71534879854aa36733d409c8d069ce300dc09682d31ce2024a8d8c41508222ffa8d7c1011dcd3d9e09a8f66a35b15141cf8454a1230ea484851ab882e1a4a809c4110a2e404a8d4c41702b2044a8d3c27104e60caa8d2c27704e604828d1c4bb0b0e15128d0c3d321791b660bb80a085f3024c36c82f8a247086c03e510985c60d146ec5105815e050c020828701ad3e362148f8ca1df02245d48145224542d60b680a4a133163c2cf84dc9ed7393c7b5503380be3762808c1491bc206e27eec61d029a392a78fc3ad1e3d3f1e07f8ee69b6f00e46db4627827a189a347c12b0d1d3efe0208fc69ed30e9c8084ed381123b4a71cc3ab206535261d58e388c5b03cc31645d7807642621b3c2bb06cd12de25b8d488b5f00ec2eb42818b5e0a022f5c5bb0bb90ce619c85ea9ecb03a4718484b8baa212a7aec58720ed3ca64cb89550cb22662738c6850a2e442270ac0e50309355620f814108b1)) (q (ReplayFast.packedGroup 6 0x1ab40a08d43033a16140ec85871dba26443c587891a7617bc7ab83d312d107665e48cf1033a1ab40a08d4b0c4a24a411c8f191d22178c0ec4f19871e3b0c69d4bc98282350c09a8f191a962f241c78fd71a753c660a08d43026a1ab46d4849b1a760e3c01f8aa5070634641e792d920e12f2635681411a8604d489786850d061cd46e08bc91b5234ea773c50f21652f26731803f09760e0c29683cf17911ab63568d3b0282350c76e8d4b0c0a067276ecba317424afc63f838f154a365468c8d4d0af6092c72f4eb78b0a471a6d4c3d3026a4b6c85246ad828246846a1406b8062013c07c806b0d5a49ea441cdd723123aaa0ecc5d9132905060a08cf1094e2e8c5d081d918fe05ac6138883197a34ec6a6928b1d86352a0b5c4a702d532f60178da882d704047368ea51dce3c740b4816b058608fc9104883828233c483f84a71bd20f7c745841d1106490a0ecc3ab028233c40a584a703b20f3c1ef8d3b006e32f461381010376054c0289046997b050467881d907be34ec01b83cf0296129c02483790dd23c620ecc14119e2052c2538ba31742115c20e841b197a309c0ec802f1a76296c68c8f8b1fb1076602481d8997b129c0a58457083604048e4925f218d076686091790cf905060ec8c7f028232f475b8d3b006e3f9275bc1d918fe050465e8157010e0e3c1d58c27005e49ca0ecc141197a049c5d18ba103b234ec95f8c270d1300bc80141d9828232f4093908f0d061aac04481890d12309c01d8ea51cda015c1a58153202e1c747199211030240243be84c5079e00ac7e385af03b23462344c141197a049c75b908e8283051420f868918fe401405790290e523f3469d8037028233c48778c27009e3b7433a86e91fbe39ba877c19d19e22e8c5d0924d07660da41ad8585129d1a267e68d3b0282107c04a8689184e00dc5d480af028a40a40a981851d364a7c8e4468987563f3469d814119e200cc07c92190d113f360a08cf11cfe309c07c8fcd1c9231fa7e6c36f21dd19ce027802f1dba461433941418282107c2538ba91f9a40127a7c0111e9d4cb613882bd1c9d4cae080814903714ca62c085851acd4c9e3a180cea64b04e496245558aea139428783a90aa94c8e20a848d264305747ad5203a40607b298fc5631bd70d3431c4b09a60a094a557cf2915572abc6f58b0915552abe32486510c862aba584c6610c9a2c22555c6490c822aaa584c65916110fbe14e85a907dd4c76161921ea57300dc95c8092a63700ec3135319883e051422b50a387d2123479b90a31a9d47c621491f09eb33ebc7ac919ea03700fc057814507be406c867d0cf045d46f601f8e630706171425884d88137090404d5087a37a421a746c4191d193ba6121912f06b63ba28eec4a123b90f362d583db0799446e1c7911aa62f1aec38453158db205dc966805f1d9a0292777c50f0aee3bba823d04701314c4e0bb8484a60f12ec7554eb19d624c1a768d12f0d0a1a0c39a8dc11e8e0e5c76843f18942106481d80891d4a158c2ae848107e241ca988c4a1083218740a78458a517161c1dd44b5840612d4275522382ae3a6a870c0910d0a1a0c39a8dc11e6214b2867c14f015e4a2c8024f5b875e0fa47ad90ce973b0b1c2dc85dc89d3176c2f18591052613a202cc0af23d2022c2cd8b6f134a00f402c8b9d019603fc155823f038e07bc01585c51d112e7605789a50b92473c1f283c521c1166e2c6859a96df16a42ca83e4956305a402b91af02d6058c9118219173a08fc0978b6e954b134c4ae4aa1954a2ac4550865115ed2ac6327866515612a96330865f0c922a928aac04122a94c3e07280e701414c363208952a61749bc4c153098a3612e2983c36f20e54c166ec834b01414c0e23883a4a603134c02281ec9d8f242447d825f11f11aee34e86bb1d8d4bfe1298dd8a5fb09cc13b8163027a046a97dc5950b5209c413b83e501ad4be60028da69b7300ec6dc52f78c3a48da6d2c0091b494bc611892f0a5eb146483952f387d21df2978c27304e218740a6832aa5df369c12186b58d6a0992963c089258d4bb612192ec8dbf08c41924077824e3dca038c07700e200aa225c3d10dbd0466225811902a14bb61208b64a5d7011411892eaa5cf0d4c3bb493f841e23da49cc27304e224e449f82ed12a52f261cb843c96eb09cc13b8b7525ce2f228d3c14f234d412614c829d04e609dc08d904923494bae13a827109a607c2974c0430055469e30e91a69d7b3af434152c780ae4b1a973c42502454b960a392e0a5c70a3c14e8108a5c3107c8d252df81a20afc06b5263a4c63092335c5d90cd547c605782d923e13dde09b8f769f53049c20b83ad1f5202328b0d1610cf94b761e79104a5b71a0c6e0849b087d4b666e1843ea5af053c22d52d58002024a26dc225221e136c0f652d3824e33127c8c36f029e021c7c88e8a973f00bc5cf52b9a5721a02968c42502ee120a967c2d102454b360bb916aa59302bc8f8470187521c027bbc60d087d1cee964808e8def143c1d485550e721cec35b86f71eee40c2965cfb925114b260008faea58f0dbc01f8e54a58b00d404952c38a821162960c5d915e1230e1ff88c29e5b145c342867d0d721bcc79652bf807e0e3c8534f2d8452002479652bd8fd207443fd52bb8b421882074c0e907e5141e2628506a5731bac1be52b7892a) (ReplayFast.packedGroup 6 0x8348fa490f965e14542b9925b164523d62c38b2e91e7085c1088b1c90032da45a8835512711fde4bf89810c82260a3fac7f50fee100440044618ba21182478c42525912376320890e8c1f4a5479d41938196064a10cc03d04310cbe948928c8327064c18789190e860cba2a8c5d314450cbe0c9830f065e06dc30744318cae191453b432f83260c3c188831305ca0afc084836b00f60cbc1a1833f0aa210c41d98925124e140c47b45518c1e0ecc2a8460f923e249c200891a8aa324444928929124e24ac2a885ad0c86183a3d9c3a108b5086610c902888c348a42e785d508c22dcc5e988dd0f65237e9698cf8886310c47cd48dd91ba23c408688d90cae237a478c9470cae250a46ec8ed0cae23ca3d9c8dd128a043447847b1873a152a0c9c2bf1bb6064a19bc4010f1d0b5619b82d488c71ec43d9802a8327118c06180cb032623543a190d691d3195c32289e488cb13ac50741938326118e0db83688327064c1b4445d839216aa218c125204e10c2219cbfd025a30920d8c5d919a9064e0d88a2513ce411c151834108ba1d0c092915b019611940c984871aca23a4231843311ea17bc6fe48f592da10044ca443388660bbc4a08401128910ce219819d1976195c086894491d31d0c4a1897f130612142118dfd13020bbc4e44465824a456c4bb84611afe164c2d0862308ca250c4b388ed1302043421a82ef197511962318465132e10044b7446391d21004478446195f6118c47a846111d525de667814088bb049406582bf04e211742e1828b12ee07244e54977819602940808ef91d2d118e231846512ed3be609280cb1df20e8403080c6a08f0afc1b249e7857e487a4ecc64b13cd275e4ea89d70c822762815c133025a32a2814c1c703d93be61cd845695f7260c4b8846711d928ae5158ef902d528ae30486071ab128962e883432469272e7868456939319040ce49c7938e272432589ca9447288c5158afd144a2bea813c4350866259a0d8c33d03623a1a748c60d21c106c60d581b1067a3a4479582da9d230e6c74850038bb22bd2800c05f01413e6e21888d9085e2352218c8df12da10c44c040c7818e464a0fec1fd1f353fde080931a9a9700bc6a54ff182b612442088f5a9fcf17643028af49bd70e7c24485651bd53f7e29083a49fb316241dc4fcd8c0a3a127e3c3e314b53e4e01b8f931fcd39e6250841902da3f3c85a91271cf241ec7ff4bab88322eaa336c0330cda39a268cc051075634627e2c5db1bae16dc2a247cda0ce04d475741dd83ba1f327cdc1f900553e2e2fa86369eb3053c8794f4387d2124c2044f19898e4ae2756c0371d5a49126ddc0891b753a0e050805d07e52be6163927680cb00c4032412982b204a420b86970e3e467a551c495082e05641d391d31eb21c7c0038ff689670dbc1c841cd89660732545ca8b05ce2a8a23bc477202d084e2d2859f085501ae109806a845b14540e1852d1d0608b254ec2d319512a6e0b582d319590d9e1b380d4953316942c883e49453039423c8180944f2a7454c83f51535289627c8a269447288c57c8a2509e628a257cc50109f62be2511c50309ee13f45114edf86de01f41c84edd80c60422748c2db05ba02bc2148c2690ef18346f646bb8d761cda359d0530d663672308c6110a66185c8c5486d894a05b481d80a5077621b443b8e769aa314647d14d4580860dbc1c7895d0706171481b83db1fe134f62b68569040e13aa29bc4191d160f7c1b791dd1ffe3e8c2df85ef0a6e188269dc04320460e123a6c1270e9a19f486f4d1b871e3652679c02f1e8532fe1a08364910f157c25c43c7878e0f1409048778b42108498f848490db120c2438423263d1f3615e828a8f8f09c415e82aa8f8b1f14443886d08ce1f1a3e2c7c510ee118c3e64c8185260a940844acf86de13247d34aab8c522aaa316c62d159d30a6057902887974b1c95f40ed81da0f2a613c08b20012e9e11890fc974b0e7c81547298bea0e92255d0c9229602920b5c16b1f0630a20bcc49b215905ae0b58d3d071e3a420b5c16b19e612ac923908f0d061aac3408e450cfa1bcc65f871d1c6600dc5d38ba51fca1d146408c291d4a39b41a58153201213147de8d1b1aa2028c0bc8237202e2472255c16b1a8a049494e8d3b083e4014814872902d606741b484ab184d35160b58cf3211e38cc34183cf07a61aac6a29319175212840a9814123ae06725d1c0af205201620b5c16b19022e8c6a28037216e1bcc1ca8d4902812e8e0ce8f370de21a1c1e9842d02d632042ec84991dba2e8c0a04edd87d2352481384089d23067472ec5d9227105ae0b583751cba050482d84a5237e0eda72ecd451cba486c6144e5d9cda3f140a981411b270e9c851416b974e2e946c9816b1851364e0318e9506ea0e426a6c39121e1352e76f90669a8702e40f44d3b815e491a68cc56d0ad208ec2718f9a97472e8c8474cf18146420c7b54c7f86b6309e2c28eba97474a7482e92a2974300040028d92956315ec97749579a820942356c5691a823bc20a0c1411f06309a0ecc35b033905065d18ba10d5a07646a6857b0282352c773850f0e5a39746c68001006e36bc69d92bf18fd050655886ad0282350c76e8d3b07a625844ab8bc9934a3d5a558c1d91a9a1ab40a08d4317420e3c69d8fbb1b520ec475a8d1919e231fc5588e6c83b3)))) (q (q (ReplayFast.packedGroup 6 0x116c1f087431be624ba512cc6118da0d541b487f0925f24bc4224a2398da31841b483551091280e30986191d11280620886051fa127fe2f78e7293fb0a7c148822293f700dc30e925d0a8911f623e90ea93ef14642c38fc493e3109408e493f8a1e24fa4f7c145083e2ea461481848bd317a416a49ed816201040a7828707b2035a4f3c4210749272e0a3822f126f0e7c7f1900c8433272c49b8ca9043231344f38caf071b161c28c80370719279e10c83b11899272698281809347161c93c4219939224dc6548fbb194a268c6d98caf0af6090c6e98bf51d4a39b410c90a89347268c49b8ca91f7632941188ca7011227245b68b6b1d4a39b47168cab13ce161c28c928b0a8a110c7c449e7869608ec49b8ca9006e32bc1508f2d0302024c7e784a10832049496149cb995a24dc6548dc91e2e2fd411d82411d4a31324e4c937246632a24b7c58123dd24de5b58b6d12de32b47c18bf5257e31342c0893712b925be5b6896f0796268e7c18bf492df31344b783b1195d25be2c3851912de2fd44ae8aa5097637bc652497387ae2b3a4b7cc4d009f085c017804e92db45d47d88f4a928b176451649438b0e15b237bc4e504861bda1c6c38d216d1ad635a912a928310447a88605091e417c399450b8a161bba49fc57520a1013e027918700d124e697c808e8e2f00dc09784150e2d24d630690e88b6709ac19a8d9b0b6524c61438041241523e61a591ea8b6716cc179827c91e7001404948c383660eea384c51707521c2245cc38d0cf920060ad88c88b4f049c0ab88c88b3b2634461897288cb3e8437a443184e209dc97180d48497128c0b68e7480eb200414c8075053623e4400824b12622f7414785950bba0a642d186390b3a0a6c59a8223042e10c41d985d913ea28c450e85410c8a28ba218c5a7141d092e14c880100ea0a6c45c8299100201d414d88f9051e24c42ca85dd1002167414d8223049623cc232843112811196498828f0536088c12588f30b2a177423285a78a7e27b2232c5a705361192218c28f053624c411183b30b2a177414c85a3100218e429f853d13de27dc21889348497092c8fe4935997a2cf2248c4911a9d24c64008588925f190442648f984a63a9245cc00d25fd092e29f928080eb0a6c14c880104b2168c2ca828f053a22e4976807504962f5431c85dd125e2f72125c80111724bb414d829904b224c203ac573100201d445c824b11f24bb414d829904b224d4498c4e5126124d614d829904b224d449f89378976268a49ac5250b4e165426c8b990422130c4fe48f99172092c03a829b0532200412c92ed10022d9427289ff147a08445a6893f097614fc5b08555203e1ce2125c8b900ea0a6c14c880104b2168c2ca828f1272092c5b08b0b042e18e42ee8b6925da280c4a18a010766192c4fd424b80ea0a6c14c880104b2092c10b92ed11f1092e49c88b905360a6440082590b4616541478b35165e092c31c85dd167a24be4a183b3125e24d43258936927301d44008573128a25b459a89390a1e14a439687371b1a1a1c6d78001011d25b69768dd2928b2d9458589451cd2251e6c38d9e917320042ce4275846a244203ac801051e0a6c111821f007a0a6412c859504ea09dc4a383b300ea01ec2ee92ed176a24d420388b8928f0a6c400829904b24bb4400859d0b2a16244d08943950228dc542853f09e629fa49fc03d23f923f613882771b7123d628a8e5a900323d42c388fd0ae624fc4008943041a251c12082650d7e1af433f86b71b1a25ba4a3cb69168e3b441ad8b5b146600dc73f8b54928715cc47e858711ea200449f827504e2250c01e91f503de0e3c25d838313462da45a38ed107be2d6a4a1c57311fa161c47a893f0b2a169c26c895d12862d3456889a2928715cc47e858711ea24fc2ca85a709b225741088942900324fc2d38595100208344a384d912ba08447618b929003168c2ca8299051e09c413b803b0202033c092814b0292187c1b288010482374249fcb6117b2090472f8b97127e2e2c4a3820d04ca1af46c68abc928f00f48fa838f222d24fe120835b012e054c0ab815b16e923d62c388fd0ae6251c47a893f16c1251e147829b0446251c4b68b0b134736744bbc72d0e6e36346e5868712df2e84047496d9cd2259e8ef8684928f251449f89398976130c2608b1d12722c8a4a2c4bb098613045a6893916a924fe1208dd2927301148fe48fd8b0e23f2490c6b71e99243e10b8f9491fb0a6c14788fd121e248411191f5127d24862d3829b121e13ac47e859509ae0a3c2ee808900ae39543c387858f0a13cc3c7490f8b2a169c47e84d71272243c01e823515a22482487c00d121d250e568823513e1243e147829b044616542d388fd09ae17746ec85611282085c48749419216241c279890491fb0a3c14d92c7044623f4022893e91fb4b1c49c89410a2a23f24a0c28f0536088c13a827103de24fe479823511ed23f614d828f258e088c2ca85dd258e12ec2b9827104ee23f459e85290e6e1a1c048812501ae0dfc88648fd8b520a7410b890b11fa0ecc1bf8e77134524e62b9829b051e2f6449c8223165e085c4a0893f008a47f425d8ecb0cf619bc793493f972e08d449f494192722cbc147829b04462ecc82a8dd3172e08ec8c091f492734b1c7528bb3047600dc0478e5f0d0a2e5c361803d04ca) (q (ReplayFast.packedGroup 6 0x129c22b83cf1c5d2dde09c812d07360dbc011801d213a33345bc8cd516ee1b5483f86111d86337a3d7c39b004e325c62e84a718524482177c7af104e0bbc42445bd801600246c58d8d0b792f7604484231fbd2f6614a8e3697af053c3094bd58b264aea53bc4a31e39250e28c8942819b1154066845894eb034c91780ce8b7b055c2de4a7389ce29b64fa8df90ad129ae211850494d329a45398a6d0c9229aa539c64f0cbe29da534ca7314ea192c5344ab78bb2127c55b4ba78c6a15b25b9c0d514460b023afc2c90ebd2c762f685b70c412ba61a8857304c23b1a40bc5b909ad204e40b865910252b7e212931288830dfc2e28441078b0f141f24ad586820cfc05240db81b60cd436641dd863a0772567c2c306c92af615d830f06c52ae62608d00950b106422c469f8d3e38fa52ec729157128b67fa80a6943b0aec1878364832703f40c949f58ad2081c2b648f989a6151a39ec4b509d60dcc01544d587b20f8476742299ab2130c68f409b86a604cc6e740058482026c28a8005000208a46c4873c86fb3a940fd919a83db00fc1c141b18362257a071c37d17f6049407181ed23422ff21bec12501c607b41be84d5180a30045fe86050932220c2ec857f15e214546f684a50e5a45f45ff475f83f623e226ac37d024a038c0f68bfd02722fe458a8b1109aa134c22e850b8462153226acbf706fa301444185d90b0a08441108a2c870f16141088abc86fb010c09280e303da2ff409c8bf906fa301444184990bb20e1c5fb8221042227d450e853f07660e121c3cc050bb2220c7ce8231076629aa1bec04306de049407181ed17fa04e45fc8b15162230042858bf7050e1d7c1c18eab01ae034c1d984d5099a0df400f80b101da13842d585ef070e2bd456f83f715a91d7e600836f03da2ff41e783e30ebe301444186050932176443f8a5d15e91d7e600804303da2ff425283b3180a2ffc1c284bb1281142e09280e303da2ff460085730086142c1e7875f094a0ecc6028bff070a181450084bb1cad1d7e600812501c607b45fe837d0a160f8c01a812501c607b45fe8c0106de1d7c2618783070e2ba452ec5ef0c3d1d7e60085730976413a285c035024a038c0f68bfd180215cc75584bb06fa413a1c3c49918090df63028c0483db2c5458884a720fe15cc0f68bfb07be3a341c38bff18020e9c28a906e83db41fc2b981ed17ee129c1be9243190a17fc2858c01098e4904297450b97fe161c2a0853d180a300c70884c50c5629c21bed07f0ae607b45fb8035079e301426282110bb2142c1be4387894e3a2c1ef8de9099e42e420d8ace83db41fc0f68c0116222c54253838717f600dc2b9875f14ba490a3afc57303da30045428bf916222c54253838717f600dc3af86d514bb17fc26091fe8ebf10642238bff180a46243038493200507b65428b11162a129c1c38bfb20fe161c8c78bf9180a0d546018041162a2c449218c8508ae185c2a0853d17fe3844786862b039229746ee81ec870f3a2c6f483870ebd2a1658a8b11150a30042c08b1516222a1460084a70a2a2dcc36a92431c96103c1ef8bff17f600dc85b869324d60eb45f08b1d18052dce58a8b11150a30042ff86151bda2db439b8bfb0d0e4302071c1250432389c0998bf901c62e9a307c61d0c1d038e0718b730dca2fea071cb7317f6463c0714bb384624b2a071c4bb050e01048ed80d71262038c71d4ba797f22dcc5fd8bf7098a2dcc5fd803706f62e5e91f86f096e7086458a8b1106de3a2c1ef84bb1dea2ffc71c8be1011224dc5b68b7317ed2dd61d98ae496e741c433e86f31f5e00241088daa96db3a2c4f68f2e926f10742f7845a8c1f3cec49b860e96d7107422d4613850e499c421445d8c2618647b784d307b611744214b69850e08c41964b4d930225fc32c894c966b375c8c48ebe963b129c1db8e7917fe41fc58a8b112106028c6028f6b09260d842ec81bf142e4442283c2110a0d2bee2ec8f4295a313b46fa82091bb12af61208dd4950b18745d3839f0da92a0678691ca94ff1764249840c947b18742c44a3788361074811854494673c341eb8ea31f4528c614a8291030928be1088ec6944b18743074a23a5420342497c04307be433a419d0371aa12066272910f16011ec6213850485ef0dbc6319233125e0dbc63180371b8e0dbc63184bb10321ec417b82311449206640c8b49168e280c1b44819945e0dbc631883318be206451181c304c236da511ca31145e28cc28b8c6b0b0e288c4464a33945e0dbc631883318be00e41bd86ef0d72070c6db881904b63d32518c36f18c620cc62f8c691b7e1bbc5178039230528be1b78c63106628962628c5e906720cc511c4bb06de1b94631483390662062497c36f18c647e4634483390662d1c5a4892f18c20d54636492f940608c43d848438462455240cc81910670dbc6318ec318d120663f8881907360dbc1b8802316922d1c5eb8c65108620cc2e083e490870dbc1e98c6290330bdc1b78c6304623eec62f42f79446289440c8c6118da0d541b482ed104e0bdc13c860718d20dbc6318029002a00dc04986810dd624bc62f8751109a190c3208841108a14fc421492f86de1d5c631481998da3184511860918ca0d541b48819104e40148a7481998c231b41aa83691032288c3048c6506de318c1cd837306e20b4401b82f9024a) (ReplayFast.packedGroup 6 0x1fa4328831f064200a400a85b70ff207c4172836f055a16d43ff87ed1c321f4c95e8d1f04fa1454363852b0f2e1ccc19c8dc121551ffe1b786910ffd280e3b2842f0c4a0c842db861f0bda20223fcc37306de135a3edc5b7085e187c31283210bda019c32988088f7f01d48948b1c8f7b019c1cd8015004e1efc22d86590f7a36c4993478787f221ca3b5d0cb01ad13ee19f92848633170406b430f80ce005401384fb14321dac18c876f061e0c5c3ed839b0daa0edc5bb84b286330c5418c81b51006201432b87f88ed713ec3b583150edd1dae50c84fb00ce1dbc1878317002a009c3c787910c821e4c06782c51c851b4623c88468ac30dcc50144fb885e1584368921f058e13ec1b9889b09d608dc65246d186e6226c2758561085e162427d839d0ae21b443b5878689f70dcc71084fb0b111586217836f26521e2a277c3730ac213ba657c10d197132b665688b10ca62212656c65d0c8e2222454c65d0cc622a23fec7fd1152198c4424cab915a191c4544ca9869e095a44cc35506b633b2445ca151951219632c878e907b195c41c47fd8cb21974440442f86e610bc3f9886511321504401888b0ffa140442a8e210fad1ff63f988990a8210bc1b9888b0a0220f43fe8a038abe139a41ec07500ce20f4326864b0faa32ac1b985d309d6280c44dc2931bb520f61b9889b1c421f923eac373107a38843ea488b8a7a01d403383731116174c27384eb0abe280c149829f11260d94326883a91330dcc21787f310ca22642c384e69133019c44b88990cae2154655c3b310f521961b9886509d6321614985e290cb10bc3c3485b88ea0fb23f9c0670b0a1e2a3edc1b7019d10be217839d1f8a1f6a3f0c4f109ea1f7a3edc42f00ce1f6c2c2889e8fb7176403347a18ba217b47444785908a13cc41d44fba63a384c892442f8fe61e144d387f30052005442d85410f4213d427d888f0e8646240f784f510ca214c448839b06de0ecc43c8455042210bc68f47a1802a00743ed84f30fae1e843f0485b8fe61fec27a87d28fe714fc3f98ca90ed5204e27d885a8fe7285429e853f0fe6019a406c81310191fce40288030fe6195c1d987f892db32143f1476b92da1daa654c37306de00a400a908d0b721372653c85309e6216a626cc4d1131329640187fd09f61f4a642c7d50cb21f82626c8970cb220f255cc83110b6196442e4a239446228c44f86591081208e40d86531045229645286510cb622c2452c8a50c8e228a511ca23109219544224a238cc2196c45448718cc222023b0c0670f1e19543c844f7825e32e2189c3ab00090c1e16992a480cf019c3b742f786e21e3c20383fb0ec243743be406785ee019c18983cf0736005401392c902860c1c06b4313a17a13da033c06709ee0bdc7618fbb19be08c465b406789ee430434086eb22d213dc86086810dd639bc27b803721821a047228015004e0bdc51180f300ce0c4c093839b06e60dc46268871168230fc59e8ab890e3005401382f7144621c418984f721821a0c355837121ba39b40a990090ef9313627b8313024e3ad255cd12925ad21c627b90c10d021bac17b8871157208c43ab8c78957321c427b90c10d021bac7e98ca090e33edc27b4313862613dc86086810dd621c47e98d1290e30c4c17b84f721821a0437582310eae33aa27bc2f709ee02441b782f710e2323c27b8bbd17760e7434286b1157208c45018d27006a3dd41088d692346414a55cc36f0d0239147658c370d0a1b0c9948ea50f1608ec6fa833704ca1e1c4b6c4fb0f1d21c617b8f7309ef0dbc5de83131a022eec09a812710e235746668e8909ee0f84117487186de0c4c680839d024a049c7498ccc8f43285c76f474f80a23e4a17bc2f706260da40ce92e706260dbc68090c10d02391433e8d8d0ae60ee41dd877704c2097c78990bd0ed6365c60a89a718da39b403d878f08ee1e8217bc78b06260da40ce836f05ee4b9c68042f786260da40ce803721821a1433e86810d863634375837b0eee0d4c17b8373003a376411d8265228a13bc27a878685ef0c4c1b782f70e9e34542c38ab91a250c4e43884a7094a25b4189837107da31349798d6e989b0f4c3bd496d86e20fb41b792f31ac513de1b9836f06e22eec5de9128862713dc189836f0f5f0e4474a44f7879e0dbc00a8371004e0f943d785c9217a13da438c31306de465227bc39b06de009c6ae84f7025e333408e905d035a31323d7c36f024a38cc6ae84f786260dbc61b802f073625b46b184a510da323c8588f60866f005400e913286271ebc1b7833706260dcc00a8371003a06cc252807f00fa0fb46b183b3134e38841f4887310ea13dc43847af8f5e0dbc19b8d5d062604941cd801d189a416c64790b11e7131361b7837107da358c1f4848d10dd2fd61e98716866f0c4c19b81b3094a005400e807d134e0dc41f687610f1e0ffc3be43378626049400a801d020201f44d380370052005400e802701261a043758e6f066e2ed23d7c14b06270e6c00a80270f5e06745bb86d5094e040406783131e391e861fb84050f412dde1b7801506e2009c08091128f5f1d94172839b06de009c096813916ee1ebc5fa811d02a631346ae8051075600dc702808e989b009c1cd812d02722fd409091a506de1b5425385f308ae0f3c2e08e8917f342f45de4bf587360dbc6668cd5006e))) (q (q (ReplayFast.packedGroup 6 0x9ac6fd81f50ad509ae42b87d710a6157c27a8854848b019c32e824481bf1fe4033865d01be09166568229134e07c60f8887903eb091444541f18fb2158427a887a83a30dbc1b885bb03e21ef41f240df900a1fe4033865b114a203c3e487e910e6173406f81d1111a285412d87de83a3019c32d89a70fbe1d0c15981f5103a07442d942458a7e114a0f8c36f06e2113c3e94121802a009c09281f1024203420f8c12500ce0b043fe87650f7e0d4451182f50cb207c43e5818d05120cd40658f65103e09f443a826b055a454c41685cd01be1b1c2fc88470d9a1a8c98f845f02be09144064289831a0bd40928015004e035c4358289086a20b4198810d0d3d0b060928015004e0b046d8874301ad0b060928015004e4c9a090c3cf217a048213ec2f5024a0054013881f019e0ab48a986c70f2e17a43e581f1869e06b451440c1869e03020c5c337096504860c5812103e2049400a802701ae36c406742298452228c33288848453196c32e887c83171d0c090c78f05ce0484033830f144616d43fe41218452009c0f8812507360b54090830f085e019c1b9836f108a09f4511884905de1a442b086010c0a195c626883903161f0c1a784790c76163c26b878484fb0c3c173884484530c3c0338229108a2134320884904fa137c187822904fa2114033884d0c82212418c81f1024a0054013911484fb019c1878229108a213432082c1109108a603385d900ce1d94187831903e20ce4114827d063d08a60f88125002a009c114433983e204942178015004e08a431242d583e20494187842f00ce005401382d50632116c19c876488b7019c18782d5063207c4092842f002a009c422884d0c82212419cc5f306121daa18cc3391ded0b56187806706e60dc46f982d506321ff4422883d10910c660f88125085e0054013830906310b560f881250f7e360a0c5c827024a0e6c1b7810d05aa32e466286d7064e116c350813b0316032c3cd428986e60dc46c082891be51efe1cd802702421b4408e47659956196432688b085cf1d94160c42f061207c418780670582189418e87bf0c9a1fc2160c77704e2170c3d08027024a0e6c090836f002a193419c882f089a03443df82e705821f3a3dfc2710b861e8418e88088ecb07c4092830f00ce005401380d7019e17047b284df089a1d943318661067221f43d2c5d10bda01d47444765906a0fec41c44df83e20c7e0928015004e035c2e082e986de0dc41f242e785d232ba114c44d01ae019c0f8830f108a08a4226842f0612049400a802705ce0342184c5c30be60c2431042e7845204941cd836f004e048441682e904fa32e408687cb058306b444c427d863a200a114c125002a009c19c88810ba217b43d280751d12170471241f185ce0b0413e830f085e019c1b9836f03e2135c2df8a230ffa08a46558561189a0c7c4b681e110050c7e1d98812845310bc1b7806705ce07c41b984d70b7e09f432c87da83e30c7c17382c104fa08a43b2830f00ce0dcc014801503de38840f8865909be3134279889089bf198c1b98e2108a21efc279887a83e30c7c1608029002a07c43b2842f09be0c8411b44df86e60b0400a831f005207bc71082e7112e09f4187806714461ff41d98ca6863f09f4173831e88a70dcc1b7881685cf137c160c2290eca0b9c229814f0581114e173827d063f08a43b2842f00ce1e3c32c879100ce114418f85c31c060ce2173c2290eca10bc17384531006053c11c445388a6019c13e86590f21114e173827d04521d94033845108a61e94438887c8f4b1994331889e88a7019c13e82e70eca08a422883390ba2114c217837306e201d489487a50cc608e440147a590c6220420283f70f4a359443743398672222432688808673198c32988ac85cf09f41148765085e019c3ea84510b6e0b9c19c8b1d13421f6432987e48673173c114837306e244a41478e1e85cf1f542db87650452114419c84bb04fa10bc033836f05ce168c5c9862106424af2173c5b70b9e0dcc1b7837122523a2458e85f31046074468b82e71056194c41747d586721f54410885d0fda269c3f147ed845210bc1b781d11a46019c1cd857f2312228c1d984548fab0ce413e82290eca10bc033836f0cba1f543fd86910c0e20143f6881a900b0ecc3bc47ed86de1fb23fdc65b06de207417987ed83a2053c68b47d584fa019c32d87ed04fa019c32e89a70fb20ecc3eb433984fa08a43b2842f00ce1f541b9836f08a20ce491c87bf90f2198c447433986e60dc42e7833910f21994329888d0f7e224a3eac27d00ce1f54448865b0cba223443c83b310a51f561b7842f06d909f6187877684531d9413e830f04522124217862506421fc2114c30f085e019c1b787fb06da20ec11486050d22210427884ff0fa91fee3fd80670bfe0c3c3ffca23108a195c41c83b310611fee1b7842f06e6205c033842f06de28ac0148015134e480a13ec76506de019c217827d14560d6c0a4907c8ff3219403347ed934e1f7a3f4c37110b509f63b2827d085e1894190876e84fb09f43edc06711522214033830f144616d61d98ab884fb09f426f8a1706de0dc42da87d38b760f922dac015004e2dca19cc37306de0ce226fc42f06e60dbc40b8029002a228219cc5b909bd09f64028765085e019c31285b70c3e17cc19087db0ff2280c3fd831f0642) (ReplayFast.packedGroup 6 0x35a416c5fd05b9209e4138a0890570d3c83a48299bc2034a413ca1f0c8e288217dc0091b790486304812106ae054c96782fa8d2b04bc20a8694844f070c113482393920282410c41502f112463418dc10d5619f4382813502b60ebc2488f66903f00ec3f2481da262236a248d0090921206e2ec8a9081fb0104143814901fa3c8a227c14b020200f420f80af016630a48f4844e902f04e40978c50889742643eb863b14d90f561ea844a9027131438e480f83fa087a406c64d13c1202620f85e4900b011c8b64627807a04044ce813d0c4e059402c4803807649fa36ed2970dba442a3ffc3cf1aa5037e0ad80de8d1b0144346436582c60d92346c68d1efd1ff60a987fb874e0fa42468d4e8ff33ccc75f47f3874e4aca3f8c58509324b020bcc13502f1031e063868489bb4264109842b0b2613723f6c63109511fa605880af08551da63b4878904c21dd23f2c08b015e00aa2b5c4eb12ae15aa3f1c08b204a0e92063c6c31d6d02fe0e480410112057491e81ef018e02f405f82848fc326c44d784fd13651f7e484890509fa242a3edc01902351f664af9111131d1f5e14f8df91a811f5628c823111f110ce071812f08651f4e09780e28f9f081451647cb850e052482047c9a3e23ccc882445d9ede0f8c1ed8fb909a611723e1c1350266351a3dfcb091bb11ef6092908e8a17187428547a787c240323d2c9ed220a47c48f947a187be24bc7ed479d87be1a3c5b6479b8c3a053c118828706560cb419e82e28a4f141425fc231251109a630584bf0a4d085610a835904d11e5e2ec8ae48f270ffc4af4131882a04c208fc13f05b2047a008c01121a51de628e87788f231d04916473d84121cf21e4c3c907d91e3e2ec88588f1710741d24487a15e054c243478782724a5a3a4c74920e11e161f586d28583085c160478188323994758477d98623f74611426f84de2d0a142c2851575114e26084528ef7138c8bd477988460e923bbc60d03391dbe1b481d912911dae211852107491d960e091548e8f0aa4151817d1ccd1a2e3458746897312e4786476186d2076454a47298c8e264a345c24112421a2a37fc41120864a1a36bc0af1852157a366ce291d3507661a981d88d6b032c0f746a38ade10aa00ac01517b91a7e00a8f8e8d1f005449b4601802a2a022fcc01514b917ce00a89fe8be300548c845ef802a3d4a102c015040901c600a807083fb00540fe45e9802a4312063c015018d179600a8dba8ba700547f045cd802a4c0a2dec01525e916ee00a91c08b6b00547d345b3802a456205dc015017516c600a90fa8b57005472a456f802a17ba2b3c01520e5158600a85f08abf00546134507802a3faa277c0151b59138600a8fbe89bf0054455447b802a11ea0f2c01503c90e9600a83a4816f005405b41df802a077a015c0150055135e097821888bb08c422e854a89673f144a2447d8cfe1adc49c445b8486145c7bc445387a60dda227c23f1e7d10d620b9320885f1a343a343bf871213cc20442e18bfa0b821cec0390a0d0e6e2e9856e86e704e478a43718486083c35a436f802a02bc9744365827a456a19cc3a70a2e090c37f8f1e85170c7414543379e92398a19ac48b063f15cc1dd43198c8e19344ca430f889e1134196400380a20eac34780031fc90bde6a98fda85eb00541a492f5108d082600a8203041200aa177c0151de21ca431d42e9930e14044c742e788223c82160c211183d0ab67b8922281bb0ab4160406781120952014c02f1ff9008e14b82a306c900563bc87f30766005200ec12d04310056033801500461ddc00e8780804703742db8022804f0c8470540238f0200543bb80dd0cca194c3c587a50f250076331878e802b0bbc06e82e70ef6170400a839d06e600a4011801d004e0ba42268bb505ea0a8c14c8eff046e1dba17ac2ef01ba0b9c3bd85c100ce0d9414782c70f421e3c325879285df0bbc06e42e781ba0dcc014801506e20074013806705ce17442f68343061e2ed417b878b05ea197c2d585b70f1d0bde06e85ed0ba20dcc1b880750b5616dc17b430f81ba0b9c844877d068617b42e8837306e20bd42d585b707ee1e3a17ac0dd051e0d94177c3170edd0b9e03380dd0f260bbc3c5864905cd0bbe17788050f010bbe03380dd0c960b9e8a8878e85ab06dc6d042c185e6454a159c295054a088a144ce7701e2121213ec5c709b909b61cf8df684d7049c2de425786e2279a122c3a7249508a620c91dc83ef00dc1bd41ed871e07b20fac3c908f907ce1a1825683e3040c91541d19b1643da0c5c57d1dd1057602f8e9c816b0e7c05a4121826e470a06ec79100ce03740908029002a0074013878f0cae2ed2090c7790766048403386550f15048606e8761113d037650c812101ba062c418412180ce03743ff40df82ba086206ec06701ba191c3c840dd80ce0d4406e8ab901ba019c3fe83510766288a06ec0dd0316217206ec0670cba1fe406f80dd195a08a498f858f134207c206ec0df02421fe40e881f5048a0ecc277885f0fd24c7c2c785e50bf213844d087d7109e214c3ce88511052215415981f70b6203742e683bf04da0cc40f9424583ea019c32d8373114a22342b38895134e1f820fac0670cb616e427081f5114a219c3d387e90f0d037e3fc806701be09144d3826b114a0ecc42f426b80ce196c1ce90c90316)) (q (ReplayFast.packedGroup 6 0x734277876b0a3e3cca0e6ceab008602bc277851f09b2171c06a8c81039a17a2206c38b0df21c342064a5d9b8644ba13ac25504e928a633f8a288f9b03e424d87cc946704d446f4947928e0242516cfe517fd28ae94487a71eb128a601a9064944b1a3468545e9811617a43f24753884a1d4c8b54a239c9a210202cc45d00b10b761b082dc90d706244354a1f81fa4242499c03d1265276e1d3903c860f04b41834803853a200a4e1ca1713b51ab61cf86ac851b0ea414647d58b2a287a09bc5870fa9048609b81208b330f7451942e7874e0b9a05fc599017d116e1d4845a873b15ec1ce45758202052c53b89c313b90e662ba8398944315bc30f4a1f8b1a164c2c78fc6942b46246eb8a48903315e440c45e98bd20182284c411091a1422504c4991fcd047e214811e9407054c7fb8ccc91bb123420893231eb6237465849ff8af21764315898f2116264a496c605125a130c8a68afe93f3133c1f18eaa93cf176488849e3931e45344c849e189d225ea4e1c4a7083239944e149dd8b123f3a4edc7432312034a4eccaaf148a06724ebca8313f2098453c476183121d8244bc41f112d27362508a849393207c5d49005038e44622f9c4a11dea17cc54249c19382120a1a4caf710fe17da16fc34905be49224e1c4a708323f3c7ee8e4b108220dc30849c199521202455c08b115526f62ec8a7f08ce19a2205c3d308151d6e0288c8c87ab0f543ad479d829e1e7217dc3531d5e44b20eac2fb03a926e66ce83cf260d01960238064936710941d249af8422070c55841f1814200340f849ad824e038a36bc41f028a1b5a4d5c12d01c526a609c8c2a93430a84411499783863db4860424b8112106485a85b3049526560a68cc29313059c8e648a9829e2892417c34505b51c061e78f6e8aa727f47534487825e10544174399882a143c1cc8699242a1ce437a84e50e023ef42a9800707ce18a424346978cfe1a5c87c9064905f145c16993168eef3dbc60f45fb81be22a216bc5fb05ad0b7619182bf037d0b6e16e85fb05b51c9e06892df19021c9a2fec6050eed0cae54e8cec85af17f41d24059850e08c48828143105e016454c8f8d05ae1864195482f850e20ba4b6c425210d10e610884c30871255e72d83970a11251601e823f00f902e61e18454802302e400845c98b920f1406845578c56155a49cc35508f924de50b91408f2f0fa43cb4933942e1d0c4d38dd721a124b62ec84c315f924862618f50920b463c8ed489f86c20d7c15540398072227a3aac2d10ea923e60a98e2291d313941f48ae291bb054c7fb44f789ee34e40968cc489ef04e427b4897828a225a458d2d51f5d22b6093902b197122ae057923d0f4922a65f1815917c122960a789309147107c0a38ba9185238548e748a1892a478a44fc4c7240e40d2401c2a91005225e7958c292392061244ac29d053601842d5477b8ef611a2449c3d31ebe3522448c3ad2449223e9028712911b04f40dd488b89862f92444d0171d05221600c80d688cb11947e548818e321cd443b484b9096485c06b4509827214241b9487d81f2392243dc50f22c10ebe2088178800b0ebc002487982ae4762300c3e107b2180243ac20d240517863a185e103dd1ace26182110b0200d4359437789820f4c900837690e715f4438c35b08fb090c23e8e7a8d4f494c6ff90de88db105c0ac846d0d4d21be37381f68bef3e2c31b85f7074921ae1b481d9153d155e12185568e83104419cc57d0671155e28b912b0e82155a42dc60910b5219e8388dc30f0d20d6550883510ce198c3298b0690cf20d45508aad0c962aa2432c5db09fd20364ef880d13992176763886515d22172432c94f04b624ca416c39f083a106c28285448c832b0c563864115890b6e41682db01160e92431d1891edd21861278ba68c9f2184327898f0c96264a430c98312fe19244be4751a3521d42146c57b05191e9697287a48c1f469c30747c38f8646ca22ed2eb08b916ee2dd8fc085eb383417a436f81160dba40cc54f1031184603a861087e30fc47e7485f895e29ca307c14f0c1d1bde2bb86f681b70ad406d439b854e0a8c128839a90bb0974496485b827243a23f7c5910b3e188a3f3c70708111f463f787d104b61f9a42bc855191233ec0ab8cc690ab037c631815918a5214e2d089a5218d198624c8bf48cb31964429865b0cc22652429c9510caa254a210c42114d5214676a926f2616198c4cb411d82c6047232fc98f132619044c8464f8cbe193c4cb47958f761ed4202879486c700f41b18e8722451ca64a78729132121364d489bd04c226e227fc4ff109a19843288996909f101448d484d931e19344c946599322263c32c894e909321244e689b104b6270a424c84904be09744d64849935609844e047518ea23c2c16d48459e520c649868950908306ec65f81be907b243446e890a8f47218443f84050f450d3e1a782ee9073275c47489d913c51f7e4b0895f0c82258a179d26f1e510bb6057883885d70bac5458a9285d70bac17982ed15190bae54382eb151113fe4a789510c922552174c7df05d2140c27f89888adb01048fe81ef004a071c06791e91fd10d2e1a7834b0ad920ee0ce8139025a335241ccf8d023920d65508af315e2193454f47e18fc220d428189da906b277c27f89dc90631eec3db83ff0f2920be05780411746) (ReplayFast.packedGroup 6 0x133c1e780af0756014471c8bcf179a35b46998135006a02346c7868502a61ae4918817905a20e5c883417380ee04847be901a82b7107c04583a50f4e0bda090c0ff01e2022c1d88121136614347db85c71ab5048607f80f1076204843b58d5a824303c41d8900f1c7235b207fc41f00ee022c04a83a50a36051480282f71fc641241ec87a71be60aa42af89ee81e301dc28c808b074a107c2e9809d89524a2a03bc0f1013a01dc0ad80ff02420d4c1b4848281ff0274078807701fe04cc04886830d5629dc1a9815b012a01dc078809d076205fc3a391c505161254621415b80ee03c404e83b104d604841a9815b1ae21f34623415b813a03c403b826b02420d4c1d887c301221a0c355815b02e6126c43e8c3c82e71f0c04886830d561a1436d81a3238a03e40a982751879056e1d881950346471407c815b188504861d88d471a9630aa07fc3b110fa30aa03bc0f1013a0ec407f812102e601dc6b88cdd0936055c34b86a910f101de1d8809d01e203fc09081731db6024434186ab0322126c03b4191876221e4669860d1d2236a425d895d199505ce6a38cc1093610545fa817902e634fa090c0ff01e202741d88e7f024204cc0c882ad19b9064609983530336065c0c88e22832f04cc04886830d560ec443c81968337024434186ab0762066c0ab819682430ec40b58ec31a7d03fe078809d076203fc212826b015e1f0c17d8d7102d644bc34286830db61aac0908d7c85f7024434286b911f21d548b542758c1a48344b6426b81e21b5a07fc0f1013a0ec407f87c304d609d46b88ff11aed09d61d8819501221a0c3558dc11d42056c6b68f77079e0f4c0f68d6084d70ec41358d4681ff03fc0788095007602bc0a28ba913de225c0678a3101de3ed4270807c81ff03c404e83b101e603fc216849b04ea05ac94e82fa84eb126c21680f30f8644bc76886830d56068c1a9819c81ff03cc078809d0762025407f82751a8e1f0c1a980910d061aac0d1819b091606540a9875284eb107c0a2900513de30a438189cc82e70f3c0f640f187620274078817300ee000c13a8cdc80ef01dc66944b7826a4ad213aced119c1096609a86fe831b0904471417382e6473c04e880082e7050c8f880af0116027404a874f031a23c44f881730e56042471d828304b201044d98523096e12c40f74259846a09d448b825b11ed063604a809d0e9e436c6408259028603c470a82410762238c467815b031a35b43e68c428e9f1d3c04e838f1fb11d3e8f8808b01e2027442b8a990e9e148c4d9474f87621d3c807876a8e9f35b43a78d5a90af02748828801812a090413a476b87623fc46b045e98b023b122d3c5e91ad90fb61c788bc832b125424d8d6c81e3027404a80f113ba05fc1d88747029e23240ca85a719b2338424a858307d91d3620c84a11382157c7d28e30832f3b0c6654195824e3372078c14f012a40145d480f1060a386c4e68a3081e340140a780f10942273418688cd123e065c48b40f1813a025412a814f083e30a45d488a313de3854518823501e249dc3a6876b032a09044da476b94a60ffc52c474d812a0954120899a8e8f055c0ad8cd889b3107c0a280af185223347438abd208208e201cc3d3007113562c085851891027604e8369013a07645454491893e126c61f448382a23b6c468428b80c6239475988b284d744bc2488140839b02bc0a189f1119a054c11a92710dfd06c646c83b311b5027604e81351ee5063e11a88cc813b063c0d8809d10fa01dc5fe409d8362027404a818f04d607341898bc2839b13bc28f814320921f240e6426b90fa1362128c51f0f9106c604e8095031e24bc0a783df1dea05fc2d3887d01c620045ff418f813a063c0f6838f1cfe462403b81b0831f07b41ed895d0b8a0e3c73f8095015e050c82485d70bba47c40a180af076e0ee42458e1d095223c44f885071c361b445e3409d813a063c135825118760cbc535426b84a230ec6ac8fbb009234ac96e8ad284a33b0c43e8c2e831f02540a781851a9a05fc0c7809502fe215c464812717f633cc663418f806e21f4516815b0e9a038c464409d8626063c6ac80371f7634ac120808f217a1a1433e83cf0d7236348828cd102ae09ac6c8809c831f02540c2818f00ee33220c7c095030a053c12884190942063a128c0371fca38e466b418f845227343a383d90c2a157c31a825109063d94718829d17b2063c26a42518c2a053c01d8e3d1c3605f414e82a5015a03fc26a8251019e0a1c145821f0fa10fb6473830991da0ecc47740e987da03a49544185883e4b940c283090ed510e62c0843880e302bc04580430f920a1c8e784cd039201c40f74a8b846e245a544c5c301a51b4642286d116992a1e24f8efc8abf128420c8ea9224d0c262508e6485b3053c4f6912913990616045841f028a02bc5d490051852157c0c282d91c2a0aa426a80d306124752035c15702b62ffc0358cb28ed71284045876a916703e44594a858bb2278a3fcc5210a3e1fe2541c6050bb22b2442c856f1c3924b62bf892c94f32c1444e8a208ed71dac53c4a8187be08a253cc41f0116135498c4a7781220e5433e4a7399a630f40938a6b805e4a4a37fce01012117a61d88d4b1885171e1d580af076204d489786ff1c461a143418d6102a61b6c3558425250634fc0908d6889b338e461c41cd8116))))) (q (q (q (ReplayFast.packedGroup 6 0x17640354195871e3a5207fc221120501ae441898e80d301dc28f8598800b000c00284a51f6e4ca418986911ace41fc0358d58800b3edc002842f1abd00167db806902ae0012034cfb706be03fc0ca8d63045612643028068832b0654302848d048201a62ec9139076601a207fc0ff00050d7e00184a70296040401d80e9138606ec0a982651ac6176489e897484cb1b346a4422b800604041208d63093217642bf86050456358c4998dd7125a3482120c003020212340ca85d90afe1814120822b84562bc2120c0031266375c49688dc8457227458286250ade187c0a490cb15110656246841100064c8c5018f5a81ff355c6a486f90e1a35742498afb079e267421a8cc480e34c946e18372800b0014618406b893225f2034c981229a25fa02cc6051d3101460808041029203f414387cb25f6034c53a80190b3617044a2835f23ce4caa027c4c11bbd01260a490968007000c1d88049009e055c609404f80060ec40248059009e257455284bb1bde33a2027c00307620124688804f00d2304a027c0510762000c0248d110762000c024806b1a0e25741c783b91bae2a0c68a404980e2013c024407180e2000c0358c0d009201647b98fb3027200d46048137180d012607f819500060eac0248217048241342c28d12832b01a407f4191960a06368888ac880d3012410b82410b02099435f86bd0d821adc6c68e45174201a207fc00301fe01c602c8d1b00b22574038838f046a000c6eb8a650626176468941858b9a29b2038c05900d6000c0c2807506262e347b9929d00e20cba0c2c05912ba13340f684bb071e01ac001809507360ed40c68a6d0fda25dc4b78184831b143429089770e9606165c58f32812f3eec603405980063edc02c8157181501660018fb700d633e45be8b8100a23ecc7b98035027204bc6718ced00b20862028c0031f6e0142035c00300d60ec404b8c13030a00bc1ca90b6812f0ec4001806b012e2eac0c2c3b1000601ac2178d0c812f39fc67f404f8a32161c027406b80d6025c0abc049121d025e001809709424a2c07fc3131821025e00180ff182214642c38077012d03fe0018005181d03c607983cf08061e8a06fc5d90b0a263a04bc09502fe303c60a80df0b0a23ba035ce7f00d501de045841f074901ae03b858700d6000c07885bd13ee2eac04b8d0081e3000c10c838d0d1a33ea04bc5d90b0a227203bc06b000601dc02890c10d021bac8b48003218219f41148ef5024a3b0c10c8a9b048208aa03bc00300ee33f40028cfa80ef01ac37284c10006289410c406b812a022c20f83a50a32061436b4051862633f2001c05100d6025c03b80f100060652078c3b119a6352c601407781fe01dc1ef8e8b01e210647ff84a10a861a7c8a687f4812f063407f807700d601441d88aa503da0f3c0c88157104235d42c2835b0482025a0c8cce1070e32d20c6ce7f01ff014403583b101fe01dc02880f126222eac4568f7281ff03fc66580031ab503fe1d884b7006e3ad47f28cd281e30144035809502fe025412a83b10e8e0632035c077251601dc03580ff13ee128407885870a3201440c8847113ea15a442f84eb0a8a1fbc09b822105d106464fb84a10b0e14646a8840d1b66151417d838b1db60642206c4c91aa2007c02189f90a32161c85d8d9506fe29b4318847508620f321c5c31704ea1d8a17dc19b02a101ae03b806b25150bb64fc85190b0e42ec74583df09923c34090845480d712a403b80ff01e2161c28c8e8b1efa048403581a281ff03c44d1807681e301dc04a80ff01e225741c781ed07b6132428c8587217629b43188d3b053615aa135d157208903c602880f104d60ab61b481d9090509ae03b928b00ee14642c3805101e203fc156819b0fae29b42e6826b02ae383a135c26b06b61dd441b836a855b01dc945807701fe161c28c8275055a36cc2a283170ec6173468c42ad80ee03fc13a85870a3229b43eb85cd003e175c1b587628517005c00f846284eb161c28c847308f20e943cc904484d733548078ccc834708cc83b419b8b0e14646d983210a89065e2c385190242112c118907681ff01dc04e80f180ee161c7e780771cfe0254028817f01fe053c0928519032e055c078836903b21f041d241978b0e14640cb88b9211d03fe0288077012a05fc07f851901e20da43b183a481ff39fc28c85872176183c118861d0b0e146407f41979c72331a0cac3b114e506463f78d3d08f211d42e6876321c620c20b9c6a30749048653687d720e901ae04a805102fe01dc2c385190c3a04dc2a284bb14da1f5c03587670b6103fe225854481e310742c38519011a1514221928a811b29b431d86ad053e37e2028c0f1011601dc1d88095024202340b9842501fe02bc4fc804313661de428d8895032203e459c8c3d079a3ccc1d5805107ce3dbc1c58c1f14521bd20c8c07701e204840468173011626cc0c8849b0086025404588950a3610943bc89f9015e0ec46a58b39079a0eac02883e7081a176462541918242010c04a808b011a01dc07880ff02e61de44d9851b112a0ec405789f9178a3dcc79981250e4e0bb20b9c0f1011a03fc71c83b10b4d023603b812101e2022c1d8808d084a2a944ae89b30d3e14342988dd702e6351414b85d11cce2f7c70d8aae82e71a2c5cc408d82e6048403b80f107622a944ae81ed0992) (q (ReplayFast.packedGroup 6 0x18be0018bec8c1f000c64445cb800632422e3c003193116c60018c9c8b4f000c64f45a1800631da2ccc00318e916460018c5e8aeb000c63c456b800631c22b4c0031941155e0018bf28aa7000c643452f800631ca291c00316a114860018b0a8a27000c5ae451180062d9a27dc00316bd13860018b4889bb000c5ad44d980062d4a1f5c00316950d660018b64847b000c5a341c5a4ae3fec1834155875a15f42ab40f59cb214ba070c0e112ca25d420288c081c303844b583ff117d03861fc83f7118d02ae1ac86c70d9219c40e29031047a02ac0aa83eb01ea014c07040dd91b2247c4c1831b062a172c49d894d0eb21b2406e41cd8936073226bc14509b22342267cf910f3a08d225bc3a70701100683386830d561002067c019001a033a1eac093074e0fa424684110cfa1a0c382917d1b82276c23485110a263d2c7e6843b06760f5431744b5814a37640a9900700321bfc141903e881b1a6c34c86b90d0623cc8494395800630fc5f58491092630344368c3885431bdc1ca840d05423a9411d8bc30796356479690c08543103402b854f1d4a0df498282a104a6081c25a84b709ca248a25bcea50a9e015c9828253054e0f2c73680890af612dc1d284cf0a7e0eec23984dd213612a2267c54f1d4a015c9828253040e0a4c1be84e5120e261428085e3131912de7528057260a094c103837d0a7214d44c5890909ea261a25acea504020a6c1538057260a39b4044803d128a00ac25a84b7074a14e400844b7928a00442108ee3242112d601e8d42881b000c2bd8c930006153c64b8255135e31c42068231127231f2206c24312210e562bd83950dee30ea1cac47d096a309420682310a9e090c4888553051a1ce433f86b72182369c1ca8c2e896b0d5461f442388460e92257ca230375121e2d2859109962eca23aca210ade4aaa211c26d08c61202132c525031210b4312836903b23c0413242898b42108c23182890901118e21185f5074911762be835514f5112e0488d871dcd0e36021838d1a7510e60a7879b0c3a2daa21ac04301163aac44a90248863129c176442fa426264c1a88e1121161962112d10f044a284a206c9af1831100e09c89348803126c33b43ed875a121a1e2c57b241d0ec61f489d2875703e4037439b81121f3a1cac1c1260107560048e468063083c0188e450d5e07521c6c3db0705065688d819481b7130c610400581b600121c5c8db064226421c0c5151e810d9e743836685d3304458c8b170a321f8a13ec5870d21099676c819c83bb10846d9419391be28cc26b4157826a135a059c13d016502561a9860d0871003e1c986ce800b1b8483c400382ae003c1d8800500061d2460f4003812a000c1c781ed223604048b2888307da02663c98958800b001404a800f07622a947be8b39187a11744d48f72812b055c00783b103ba064c007800307620254080826504fa34943ad8035075641c433e8d8d0132054c7fb8ccb082a49846b084a5037635a40a4849910b634fa13ec2650006064c00783b104fa417475a812f1f7632d213ec3d3006e09f45cb8e6e84fb003c1d888931a6509960018101001e0ec47db8d5b094e052c2ba81bb1ac2054c1324193801e0ec40c981dd9f6e30d20c9c003001e0ec40c9842d00a2189c8da8f728327003c00183b11f6e2ee45db8d5b089e15d4665868d1ac104861e78afa801f00144fb8005001e4a2a073c61d088e3dbc11940c183ba1ee2007c003000a14642c3800f094a030404a806102421e0c3c484fd0f1901860308d9481a3161c28c81e680c3161c25285191f461ab4253812100c2066c3f78d3d09d60a7c83a40618a32161c25384a51f4604846d986ad096a0e3c2b780d11eae3c441c087e9063a1f9410480cf01ce0182068c4a50b0e14640908eaa801f001494580051b2a09f400280030a3203042c3854520ee0e3c1bf8f03001e06d43b4400f801e007c00180d701a2064c3b4427d800a14642c38003094a15140f3ca6d0fae0bba060c00513ee0302078c7a301e221a4203879e81e303c420087a883bb1eec1fd87b6836f3e144238942818300142c38003233a0014060928a8347378c35a40c1800a161c28c8003094e030409e81490366068c6d985451c2e2f240b9801f001e03540ee82e88347000c0608149000a129c2c381b7213238240d141b7800600140608149094e06dc2a18e090eda15ba0dbc005000603042c381b3036a365428c907703ce07840db84410ed20e920dbd039072103060028003094e161c28c80c109f606dc13e8db30a8a287418b8bc901a509f62c3851909f642ec1c59099254e37944fa8569095e09f20dcc5c10789030600285870a32025400180c10a8a0e340dc834b1056381c4a1438d800a3654001810107210e2e2c3804109a229d414381e720ee38244d28fad0add03066ca8391094e161c28c81010896065c53687d7024206e431380c105de20fc41d89a50f2909f6142827d01a50c4e2c385190ad2350483a42e1908e1b8c4a14241a3520b841d2400582ae00141208003094a446c1898c490bb23a3461d8499110625fa1c3c7d30c0a126404886850d061cd46e08f311e8d0d7e2c99268866f12647b1424182ae0c4c002842f18820e3c72e8d78832b00fc1c78195237a0cdc0808e81010a005c02d821f074a0af4947821284571764249897e80d7) (ReplayFast.packedGroup 6 0x2c9459182671846055404b811317f6049c7ba87ef182d0556611861d164a2c8c3be814d186e1b540aa839f083a106c2938c1684cf090c28b867704ce39e425383bb0e4a30c42b98c3717f61e4478f42678486025c0898bfb051a0c7c8e841138cee01dc04b8b2502261a14048808f20e204cc0168c171752308c8e7828702e222ac3d28e3b09623fb2089c113186615dc04b86c30486099c1ad8c3685c30a9402e87be851b2fec245809703ce0a842508c31186e0eb4929862b08d9079e04b818b186d044e5928b2302b502fe39f828c813f0eb41f484e51f961bec37c873f0e4611a4237839702a641642ac4097812e1bb46094097813e025c6088515181600dc825409f82261e8404b8c110b02044c28a8b190dc22c5c60690511cb6301c604809f181e079c8608c0b239e1f2464090db1bc6133405f41e7812e304428a917d0cf9027e04b8c110dc2211c170809e8227025c60881130d66301a089c2190dc2022408981e71816090417443078c0e15fc04f42e9808a30241698c1506d22cd41aa881a83cf044c60480971822086416986e1135600dc92b840d012608ec34286b90233447418341138432044c08c8c0d1c4e109c606841503cd0b863028c1483cf1f540f38045181a2c643708b17070a0e0c26683cf1e660054607848d2159079e60680971822079c1d98c150bb628220f3cc0d012e304460a81c38c0a15fc2ec85db14f1066e20c84a124a10466089809718221b840448b1702323ffc4e684a10f0204947eb8c0a8233086460a819b012e304428a81188337025c60886e10a2a022458c8b170e5a37143ce8c0a823346ac60741138336302c0898615023217fc04b8c11009f1454027419b8226185458c8b1716d9046658c8b17006e2db46054113981a17fc10c80970dc202247138113006e302c3ea8a208227025c60885151ca6024c2b986831b8246e4086c48b0775027e72c8dec812f1b842c385190bca04340a980970432027c0898c09046204dc79d907710b2302c60685ff181e305424791ba8227086420782d31356044c34c8d8b0d061c4c8478c0b1ede134c1e785450bfe111c21e8c0c813f025c37085190b0e04341a58089033615bc1718c070432179404f8c0904660b4c4d58119136d066e60381c3012e14642c3854510660b840f38c0c813f025c10c85ff0c3a303471392c50d064a2c6e0848b2371025e37085190b0e04341a585d3012e15140cd8c0710b60c4c83a901d208a027c1b7419b8b0e146404b85470dc2202460685d305d21792086c5870a32043404b85470dc2202460685d30bca066c174c231181204e417484279d6a302a174cc0d0dc2303c214808916322c5c0228ff3079e3d2c3f48f330e26201491e419b8b0e146408680970a8e1514119830d0336456a04bc6e10bca109c214852516322c5c1748505012e302a0f3cc07042212ec2168e27006a3614962410d90be043437085190b0e02240f342e18b0e1b842f28519083a0232086c85f04321b8428c8587011215142b78c1505c2043430e8c0906d216141698355151d043637080890b0e14642a2856f10be0b8460a8547043217942158e170462043242fc8590dc202243bc85190b0e218417185670432179458c8b17182a217c118842105f630241b48edb05a60d544e2485f980e20cc086cc070b0e0884108858513d22814169810d1812066c4d848338dc2022458c8b171066216e7dd8c0a90b31b842f2858716322c5c6d98421182a088460382110b0a27ca029c0531e6d1bb62bd845b89ca116a0bdc63902f61bb242bc98312c60ecc4c94847824a3bcc0ab483b8d0a1a0c36186ab04ce43d40cf4837981a31fc61f4197832e36ca35dc2d30d7520c62c4907e8da7053450c8a17037d140e746862e8397006c0e587be89f313e42818aa6869b0d3417746ad8a32179405186ad0be21b4a40bc9a11bb120060ec894e8ddb0d3405246d39bf215122f3c4a9077516b61508c3c89d713ac35644ad9b921b32205c495093e16c2204c7550252183a0c6c18d144221641d9887e8677292477d83c1076621fc19d8af4878322745788b050ade432a19dc5c114410ae62c3906c80d346248a68ffe80ab022c034405387d20e9c1e9848d08221b9c37686f30e0a1c346e08faf0712276c2348409081610dc003805300aa0cec2f385ad057245f41e086d3095a162a3fac3ff124d1fbe11884868fdb17144b94487890e28ac4f684d10b691f8e1b48a568f9f02242b346bb8a2a21dc20a86ba8f9b024434286b92062070439a8d9d1ba212ec43a40038006222a3e1c003102d09be001826e8f83000c94c40c9800603223ddc00316851ee60018b448f6f000c5b047a980062d8a3d1c00316b11e7e0018c5c8f37000c5f7479980062fc23cac00319251e4e0018c5482bf000c0af47898006322a3b5c00318d11da60018b568ecf000c5aa475b8006320a3acc00318a11d560018c528ea7000c62d474f80062f823a4c003189d1d1e0018c568e73000c63e472b80062faa393c00317cd1c0e0018b0c8dff000c63746e580062f92371c003169d1b860018be28d9f000c63646cd8006318a364c00318b11b060018c968d7b000c64d46b78006328a35ac00318d51abe0018c948d47000c63d469b8006318234bc00318c91a360018c8e8d17000c646467780062fa2338c00318cd))) (q (q (ReplayFast.packedGroup 6 0x39e6ca8ad103120d6c4a48ad506d60b1c16183b71b2a022450785310a7a0e9445787de81c70dd4110836d217e30742628a0c818f062407180c7002a38cc0898bfd079e1c7425d80e7098213146008c0517ee127c1ad858517ae1d841b48eba8227031c086c3d30029039e1c880c7818e039c60040c7818e02745fe40c79efa30140718bf70422031c96240e7813a2ff4071858101221a1439a8dcd1b3a457400a409d81ce027460040e781ce300c0c58c0481cf44bc34286c30e9e179420780b317ee084475b8c048167403c0bc87010029027680780150936160489786850e6a02746018d9d0e9e022458a8b110976130c5fb804514920f3c873840f0ff20e9204ec581225e1a1436182150cfa1bcc39f8735201e005424d80e3161e2c4c287844b127e251c134860317ee12ec25e8a49079e439c20985551f7a162c12482470f09018603085e50a32161c04480d11b66039c2a24061813a004e030886d0026161c2f2810d20fe044c1094013802601844368c45188615e422d406180c21bb43cc406180c21cac009862f094a161c2ab89f70fe101862818013823a1c0c29080130116117c059839f081e107c812872b0242161c2a285ff00c2123421a9165079e0fa421b8adb15ae1c5427e87e6824304740598799081e1192059c11d0e061484009808b08be3e8c28e851b13f202cc05783f307990476009909d02c600640528121023a048c09f882e8243117c00981631d064274089805f09da027c1cf8fc5060d027e39285ad02c6029484e805f0032072c04f81e304a5044e04585870a321794068906b0a8a06dc1b2401388be092c009816d0026092c08985ad0fa6027c0e583bb091604846258fc31f960f3c37a8f6f0cfe4c9461041218c121e1c43387190e2a1c3c38381e7183e04847b741e78c563e7a0e5cad10ae6117c444848d0396079c62541cb891a18243c387190e1e0d54335409f833a027c61540138496117c044907f0b0e17dc009811796822ce424981168027092c044907f0b0e2b4403a84a703960c4c1cf841d0836408c75f801326123bfc921431381120ba63088454839702241ee83d70fda16d40e593088497092c39584a702261c9c2ab8355092617642c282e90f3218ac334875d0de63f2a174c58713ee2bc2125c1130e4e1d3c4d5841704961e642c38519091a42b404883cf0cfa0e9c1f48eab0e0a11a43148a6c8497044c39383ed0e9d05b60b685e4813f1234315809e8227117c08982e9063e16b4208831301123e8c2fb87d30a1a22241a48f750696011411884db142a092c183436f8fa640821a5c33918410d263e98c03074e46ac810867d079e4b143bb431f894e38d2189c1130f321f4c18986e51ede0f3c7e143139eea1e62174c11305d21e642ab862b08be0e842fb85d909260c4c15084a725ee46241a443138aae17643e9814911062792174c39f0226117c174907f042622247e284e7060f0c1c62585850f2d0c1e2bd88e885d3044c22f83a10bee2224125c11315a201d41258493091a2d046258f910541092e0f38c4b0bb20fa41258f9d04420b04505424b87662b7450c89a710c64534160882683cf13941f48ad907662aca08bc62b0ae6215a089c113026e14642c385e51f461b9411082110fba16142ab41138b0e146485d845f0226045c83f816d8426043208bc5210e56187451b411388be10b43e98213021a155c09b86e5258a1a0c6e085190b0e3a142ff8545097637ba086c587014613aa00ad279022630d42b9827d002a30bc086816d184504360898c35002a30bc33b80a30b0e2c945918117012e420c0aa8cf0802b044c61a8677021a0ecc61b801501122c9459181e7012e420c67882ef04960d84146c6d310a1092e33b81e7012e1c940898c35186e09f461189ab060d079e0898c350cee043405183b3186e00546188b251646125c1ad81890112253448f836917b22b5418b82ab05de0b1c3fb410d821a308c0f38e95012e092c3428e6a8497044c61a8c37002a30c40f38e95012e125c0868c2306aa09f430385730e1e19aa0f3c113186a0434611827d0ae630bc0b6c881002a30c43c38c36821b044c61a85870cee2c94591810d185e045c04b908319e2028c0aac36102923784141926d037e034c06789a51bb2432c8a44117822630d461b8ed104f9043674a8097021a107c5fd8c37002a30c424b90a0821b19dc61b835b002a30c424b8117021a11dc741411794c22a5418b831508b1043600a8f7b1861005661b8d4d185e055461981170cee40ec0898c35014600546118b25164605b4841889f202100560aa8c33022630d433b82e5021a15cc00a8c2f03ce05b425290831da606f421281250d762fea0f3c155002a30bc61b8c33022f3b4404b4015822630d40868c3706aa0b940aa86770112159c12584a1083217cc00a855b06d2121408b8adf1dae2fea086c1e717f6055461986771f9e30bc0e88713021a04c20f3c1551866145433b8c371de64b3409282d11cf9055608989a31869044e08982a10a9e19dc044815503ce30c414683b3186e17dc24792b0851b079c33b83bb091630c42a78089186e17dc2be82678c56215a0f3c1130542099c8ce81e684cf055461b86770a9e0ecc08982a115a21394133886d012d099e24e897a82ab153c33b83b915a245fa089c1130dee30ca089c6770112) (ReplayFast.packedGroup 6 0x44c4121880a85bf077c01080970a6a13bc07183b300c216b424e8021056f253489888d883bf077c1dd42818b0a15ec625426f86b607641248c4a84d7008404b812504d604d42d6426b8f9e14ec4e64255955244c44ef41df80c2077c25085ad0042025c09a825506b61614134c81d1d7509560ef8021012e018412a41df80c2077c2ab80e704d2025c00983b9077641fc00a91bf091616b484e82478822091a134c06103be0956625857b0496092440041df80c2095404b835b03be1e646218089092a16142fb826904d5077e12a809706b601842be81df011217dc134849f04d73aec54f426994320da418b865e83bf077c2174255802649e2125c18906d2092611889af184107ce85e8014830b127407bc13514ba10ea030c58713ee03dc2c3851903e615140c2806083e7018401085d30b0e14642ff81f304921f3c17d8185811214642c38185251509262ab8585150907ce0308021012e174c4d6858703e6155c2c288da83e707cc0308021012e174c4d685870a3242ec2f28861049212ec2a1824b06d60a3c81b871d0029092e2e98021012e26b42c38519217649942108221109909264fb85871b6608c411087e083e7018401080970ba626b40ec8ee080c307cc0304247806e1f4c84f41f38026268a07bc0df0aad018607b8061134503de04b85190c5e365494584950952155c03b858501ed07ae04483a483cf21cc622415f8ba64c5208cc2db02ea0d1405240fb806e024c92b86850cfa08ec35c8d8b023103de317817f0bf60c22010c0fb01ee079c252802110da4a2c8ce83b70d1a1a2c27284990bb2057a0c8c9a7126613a437f82111435057e4f0911081f7468401040f7a0ba21b407b86c910da079c3aa8377004103de0f3802110da062422f812f03d60644734867d1b1609bc73486810dd63cd43b48e450b02085c7828dd31dda1a5473080fb01ee0ccc0af804d0d49064643681eb004204bc0f3842d03e619dc2c082470dfe0144351860d0d1a24cc31284990bb20642123c02103ce21b496286850e6a248434641f3804204bc75a41eb90da079c3c48021025e0f4c719878883cf446c0f38f830025079e0f3802120ba446c4368f83070e155a0f3d11b10da1e6c0f3802f22e5079e010886d025e4174364413787520e62010c86d00421b0425281eb03ce018c0f985530b0a085c09b856b04420dc435785870a3212ca09bc6c109a629248808cbd04761abc4a185870a3204dc318917683e7161465e8eed0cda41543578355097615ac39c82311b6507ae43680210f2a07ac761855283d70084436911b1f061caa010c1eb0042128c20c81890eda1dfc11b823505ca05344ca81cf0daa4624186831d062e1e343b987710eea0adc14083310cc60d720f5c24708320e940f5851f004207cc0a585f2848f10640f584a30902137c8ce41f3894605344ca8167053a38c20f5c021106105be01b802f0029059e20c8e651dea0f0c5d240219fba07ac4c4886d02ce05bc01085bd0ef21adc3ad87530c720b4c1a182468043059c7ee886d004207cc3ad4021894621b47ee81eb1312059c0b7928b004107ce251928a80431adc3a9835505a620943f58343159e2874010907e82df059c7ee81eb131221b4893816f03e6092c124875a8497161c13542498d6e1d4c1aa87ad05a6069c41241f382ce3f740f589890946106443685bd0d6e1d6c3a982d3025a091c1248af9138d07ae17a82db068e449a0b3cfdd10da153c12a81eb0ef2092c0f982f505be059c893424b883207ac1d28fdd09463994436819d0afa090c1258a3f147618444e68a4300d2092432b865d14f9092e29184191cca14d429c853b033646b482b86a283e72624436854f04aa07cc3cf82d3025a090c0a589be83e721b42a7825503d607ca124c419034e41fc89383430bf1091e20c84a31cca091c5268a4b0cca1974527861114a1091e20c83a50a763a7a0f9c419074a153c121835503e6117429a8a3483e710641d284a31cca3a7c30881f30a76454453441eb9fba21b40f5824300d2176440841eb81161e7c0ce812d0486052c3d541e785424a2c35740b997aa02e20f2c5b70c3d077e2ab862f0c561e620e5c33d06060b6a0dbc48d213d04fe2f8882c81cf16c45e980e71af23e0c6228ea5079608ec78b8d6281cf16c40448bd317a2039c09f8c450076015c7368ea50796222498292111ac600ac39e82012032269c3af8fbb0b3a34d427281df03ca36cc6bd413f81ce343c5e98bd1005e43b43a28d6f0cea056c33f90e519b5039e09f8d6f01ce0eec24581b71f0631120dbc5b12136458c66d8bf51ac5039e07385b0827f16c483f80e78b0e039c622837d235d04861cf909d02c600640528123068a4ab2073ccbd1af502fe01b80bf03ee39bc3ab84bb079e15d45eb819d05ee1e7c0968e71012600248f2867c817f02fc37740e38a4a0edc0718015023a3e7411080e70dca155c2ec821106b6242c50c88fa81cf04740718015018e0484044877900ea039c1ad8b410719039e2458f9d00ea15cc0738b21071904860c4808709510476624835b0bb2252450c895e822702241cf8deb08c61222073c127006a20ec04940e38ae6038c3cd85571b2a0d6c23e879881c7031c0c480e71892038c093835b0e3a234c3b7894909760c4418a8ad506d60b0c0f540e79b2a2b44073917f1895)) (q (ReplayFast.packedGroup 6 0x2560108097013a02540908015092203fc044854f00d6117c09a85811da2099404886831b8205440d880ab0776247c013830b13024b344418603018e25fc06e906107ee11ec4b840ab82a20ecc055415180d6008404b813501221a0c6e0809d01fe048400a826509222464469830b259a010c0639063070502ae04e8021012e01ac2c0813501221a1436182150d06370435c8ed1167e2cec248895704ca03fc49288db04d20e2c185831b0c16180c966893d018e09fc83083d1015504de02183b3031a0f8c1c141219d8601aa07fc09d00d6008404b872b01733b442ab409d8042025c034809d21e2155c07f8fce813b02543e7851f011210642508013013a01d426f84810abe059c0a780b8813b022425083b50a6e0e4204ac06b0042025c04a809d0f3216047618015220626b406380910d0a1a0c39a8dc1150216b424d89b920c10276010809700d602744d680c71d5a251c00a84bb1d163aac2d683cf1041027603585770a1e025404e86850e6a14ac2ff81210b5a008404b813500260732090c4a1249d02760108097218244bc00a892f0b59025604a8021012e01ac25082650b590256010809700d604842d6912f0d0a19f439a86f3012a3bbc39381371f7a02741f392d0812b008404b85ad225e1a1436d873524fa01ac0098ec31856160400a809501360d4c30682ff244e307c106827909760114784412180d604747ff8ef50bfe049422580910f321a143e785810e6a47da08ec3cf217a045e1ef801480d7004c010809700d630ec8788fcf189201a407fc49f13cd01ae0098021012e0474009879b2076022403581771de6109496689b3200202941a2811304a639dc74781cb0aca164c4328c4880d7004c08b801501fe13540358c4881ff045c00a80130042025c24d8c01082a010c3cd8847085a02245988b2f0ae60ecc0d8828902a203fc897900b02f2311c1e780a3096a296c2ae825681ff004c85f80fe822f0084807809681c71a7438440b38e9e18bc04b89ad1545027e16b82e280c318240c240138026027c05981210462018408b815f0f82038a08bc09f0026025c059812100c216b41188117225e1a14361867d202605040c5c57b2411057e00980b300c209ac07140b3816604861378013012e018460f809f1832062c61040b38166090c04f8013012e01842d6912f0d0a1ae46d381c10026025c090900f0029048600980611ede134c02293010bc20acc4fe8ea71c7638c4520899b07fe28e2059c013012e048404f80610b5a1e64059841502be031a090c09f0026025c03085ad0dda045e62184110165027e009809700c20a0404f811706b607642ab8b3d1682312c1248089090d047e19f8e412439045e009809700c20a0408b8015013e00dc860847d0d0a1a0462586c30cde1bac75b837b0976140427a811f03be142c3f1411f8026018414083090562249a04fc013012e09bc04f41178026025c030828104de3df404fcc2110e2307a009c0610026155c0098799013e1c9c14089388027018415b8117004246c42168013002a027c219811f188a19845ff411f806e06da08bc09f02c604f408c915a813f0084137809f0c5e306c5958b2d0026022411880e7002a1fbc61c828707a6126438b8bff02c6427408f8f870f62421204fc021013e187418f839f08361074030863702424bc411884bf236e045c2824121813e0c7c030840f04de308419c8c1e813f004c00a826f013e306458f8b1b00a5027e03081210c32008470881e7002600542d682df0582027c2d6848f048d0b0614085ad00260c0c1dd909d0142176c0d481af0fa620320f3cc4b0b5a048400981e70a7a49e20f3c231075a104412185170eca3cf2090c231002600541608db30a9616b428e82df0242079c625803705ed079e2d6848f0fa61d040f342c18582161c0108013002a16b416f80890bee14c40f5807509a2132c11883070622058c7c69001014a0a8c1294311891e1f4c18881e783ce05244dd43118c5605244704307806e2d046258f8d05ef404c3e98f6085bf155c3a08798858312ec11880130a9241dc28e85ad05820c0c1dd8121014244240d481af06510b0600980150f32404c437426f935e0b02071c09704de038a160c03505be073c03087990b5a312c16082f701261a1434086c30dd60c1c75b8096860f004c3ab801485ef04d417b809685bf0c1c0e782df012e01844d78c2b058200d46258eb70d7e19fc04990c1135a24bc00a4309812e14d413780e300ee26b216fc02106120c7c207806105be18bc448879886130c1c16f8726860f3eec00a8013012e04cc0308035039e024c34286c3060e0b0475b8c4a860f3eec00a8013012e04cc7ba4303a37e0ee217bc06105eb04943e98163213a029480080191d9a046a16fc013002a018412582df056f0adc2d642df8fa6204a15bc0130f5d092e0b180a520023b341b241e78042310c5998b37094e014c2d640e380c2077c29a824b05be025c0f387991886022424b83a5056e0ecc071841f0951079e125806105be025c14082f50b5a127489786830d56079c3159253018e022c2fb885685eb077c12580610a6a0b7c04b80910d061aac03b80c724a6079a16fc28108fa312a125c1df0a6a0184010809709de0b7c2ab8c4b0f9e092c124848285bf077c01085350a82018416f84190f9e01a44e683a50f32) (ReplayFast.packedGroup 6 0xd6c0d085851379002e0008f8100423ae435a4003800239a433e86f3004245d435e4001802600043cd858100260004001872b001e1c9c47a879a80070004007872700261e6c035862f00063f6c3a789ab082e0b4c00a840d022a05bc0058d990125003e00980010f361454001800f012e155c2c180550e56129c0a6923708ae17fc207852b0e6e1a1c00a80aa80ab004c000879b0aae1454035862f08223d1c3998dc1002a04345004015800201ac31780130f36000c75584bb0129003e02a80150002003c395818900d61e84059405580020162007c001002602e43cd40018026000404e814300aa003c016809700d6031c620816b0822018462440c780aa0004007802d012e02740a1826481534c142b08dd8813b0004057800301524b7c06b8271013902a602a8001001e00b404b8135002602a204ec0010006003c04e817502e201540168097026a02bc04480131e1e017c6ec8561015301040c7409d815e0284052915b001a0174139834525be0e6a016c24b25fa058c09e81f119e1003e02a806b00262cc4596851522fa1cb47a38b408003015403580130fa600045988b2d0a2a45f479c400180aa1f4c0358013005a00046208c0102d60b4c36e8c48800300b402a806b23621f4c001851501523aac25d809d0002031c306852d0e5a1ccc6c58dcb1b82003c1b9848d17fd031e02a806b05ce050204ec51500aa1f4c0358093013a19f48be8140815301543e9801502de3f5204ec0550fa6024c342873500d646c443b8335126900b602a806b0fa6000c0168149013a02a402082871096035c0698019014206b424683b081530524009818e813b01ac04e80db183502760358bff165600b40a4805523621f4c0018041050e035c06980190152040c0508cf102a6310c0718110805b01543e9800300d6004c04b80c7013a310428a912f0d0a1cd406e802d0029037602a8ebd225d036e03580130d66310204ec097018e01543e98aa280ab01540098c3b013a005406d902d0d09036e04e80aba182005204ec01300aa30ec28a806b1872000c75584bb0e961cb439b86f30d0e1cea04ac581096d01560558097013a036c04a8055052e0a8c2e785d116820dac2c1835b1d76214206dc00304e20a7414781092199015605580dd21b6015405180dd1bc64c3c0558003013a053c04a808900d6004c17782ab13860a0c16280db046a010488292df0032208a06dc00324ce249c4958c2d06460cb448b864d05a217fc06d822d1841037602a80a30156025c04e814f0006004c8ed90cd046a0a0c46691e1135902ae83f8573012a1454055801502de4962055c003094e490c2ff809520fe15cc6f6872d1b96145404e814f08ae103c044806b00aa420c1778725013e01d483480a31d5637e42b8823b1e9a40c40e086930156133c1d38b2c8157028c16e8cf1044630b4590409d80aa000c00980ab013a025a055c08900063f6c12089ad018e024434186ab0312004c11b806b03b20da452582d3033a494c0a0409d81460224253907f2106052c92180750d1e18842c685c3105102560098003012a1b5c392900523aa025c8a6830d060a31241ad85d914b1025600980891802025411b8241122a05aa04ac013180201ac6208b31165e0224001814f0d1e312404a8097135a1a9c92980150d522db433f92c5183902560018013029e2cc45978055094e33c422b86d303e2040c0fa899e80ab004c02a8c470a2e090c0358c41000626bc60e8041008a300420b8831012e26b40ac902f0d52494c62440558dee14542c08055002a05bc825405580d6310c28a80031d5612ec294872d0f4246ac6014045a19e1b5a016c5e91d55000e08e80030b5a01ac009802d008a04d43e98097049618bc2088fcb0dea48543cd4045805a000c2d683cf00d6004c0228fc31881011637b802d800616b41e7806b18860ebc04b802d1e961c4c38d86f30d0e22c2016c79905ea16b2001c09d07be000c04b809d00aa0f3c04a858101560ebc0228967079e000c04b8055013a02542c080ab075e2ca4593808f012241c40168e2724fa30648e787c9099a03fa022c003012e12545948b27079e025404e84bb0986306402283a707d23da406380dd012249f48e787c901ff32040e481a281bb19f434086f30e0e0efa055c097012a01ac5958b2d1872126c0bc8957072e103c8d8926320a207ac1288c1a80ab0f3c0f98003012e0f3c035862f075e1cac290870300aa02ca04ec3cf03e5000e001908301460f3c009809d002a1ebc2cd8b6f19e2055471981250866058c0f8409d8006004c04e8c490b020f7c59e8b4119e20a5484180a3079e30fc0358c4508220e9c5a08b3d0026312428a838106de3c9406d409d80261354035800322ca022484182ef2312004c04e907f077602ac6208c3907c6070a055c48b002617641e08b0715ca17fc5558467035e27aa04ec09d09320f7c1ca409d8bb201ac8b2918900260f7c04e83b71a3a310461c8605026d02762ec83b306fe2b7457383e900d6004c6208c390986181419d8c1a8007000c395811700b3004c761879a8007004c3cd806b0c5e0f3c20885570b0601644a087150dd612ec009879b0aae1814035862f091a10b48c4800308a6176419d8014812b01ac0098c41075e30ea035c09d00d6008404b8491012a30fc2c0835b0bb244ec41b8a190fb1)))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c3b3803b0976032414380530c1e228c42583e910aa05fc475405393da053c1148fcf05b227341f081c9147a157c75188868093005c01c8ec30aa616045cf800100760624351813301360d4c04884d7041a084434286ff0e6a1b6c05584190942367425d8f0904f249d40664039973e000401d8789002e1e547dd80370b32023c85e86850d020f3c36186eb03ee12ec01c820d114a023c34186ab0d0a1b6c00b879502d63c24099835304f20be417f82d10bfe40147ff86c91142171a01cceb70ad1005e04b80170196036c01c800123421bfc10780c9016d00e601d80390202012403087a30ece1da426c86ff0822123403886a3029202e40978755011602bc0f180530bae07f479f40b9806a4b1443d83d480a70524080803b015e3fdc94781e30bae05843e38f3e809300e4010805b009214bc37183eb00a501261e98101007610b426390351e321bbc092813901721cd497d80af1fee26749478f5102ca05842cd87c71e7e01240ce40398d9a00e42c840db812e005c06d91a10d99036e00b80cb085a036c02880011f3239a428a86850e6a3d1c34640db812e005c065842d01ba189c06d87c3082a3f5c03086a3091a100c447813081bb025c00b80cb000205bc06e83d300c2142435140dd81ba04e485e86a281bb024c34086830dd6370479a8f4b00c1036e21686270f863f5c3aa40cb802e46843c44017812e005c3b580210b8e032c000838f03da2574080808522ca0fa406d81e114bd036e00b80cb0002025c0ca876a8197025c00b876b1cd200848b785c6802f005c063cf830001005e04b842d03da25741e783db07c612ec00b86050932031c11e84e11ea2250439986711b8210fc0ab85070b12070a063c95d071e0404042820d09763d442c187310e163c9a00bc95d03da0f8c1c78097085a1b3c01081011d02039c0428f4f22ca005c1f4819514421f2c0f085fd14cd025e80780970936032c25d80db1bde16643ea84cd01ba07b406340dd8f521edc89786831b821a1436183cf07b63ccc1d7812b0b8e1b248f8850702d6062c2d340db897644bc34287350d02391406d81ed079e05e41cb874a81b73ae400040cb92ba031e87680008187103c2088415074a022c3a340c1895a1daa05fc64f1c2218f432c40b7805e41c46d581d50d0102ae36684090d45020e557883f05dd016e05580b3010600dc02d829f05260a6c15382a521823b0c7dd86810ed61644375823f0416071c4e481f70476086425d884324ae1a6a059c4a70042016c14f82a50296040477181bb03f2207c0c340ab81560dd402d881f016e07e41e98ee3016502ae05580b70173055c09780210e8e1eec3dc8052816f016c14f829b054e0a9434b8101128a3eec2b540ab80b60a7c14d82a7054a1c7475a84c50d2e15ac0808944813b049c09987588107021c01d805b0406207c04181ff09c63b8c04e80ab043202dc34b8ef50ce20fa41d383890dea19fc374908f0eae07dc7e9812d0b2212ec3b58bd70d3502de10c815707a61ed438b8c850412274407683fb139d02ae041805b0406207c04381ff1dc60a9c14f829b1fde027410382a51d863eec80780ab07e602dc05c812702661d2436484390eb102e646a88cb227e235c1fa81b0816f1e4c95b85ca81570a7c14980631dea01ac3ca858706d6217204ec293040607fc02d803b1dc601f405b85e3013a38ac367409d813a0a4c10181ff0106016c01d808700fa02dc06185e3024a450c3c181ef098a15d424f85d910d221fc1e984a10ad5027610181ff00b6207c01d80871dc601f405b80c3024a450c3c181ef098a16443a48aa30a5d021e0ff808303da016c7718c850d1a176434686cd053e0a4c1b5835b12a1020e04182a51c620e3c14985eb03fe080c02d829f010e207c01d817d00fa031405d80cb07420e8c05c809d221e139c2d2859f153218e42af80ab077611643e2854106d6201c07340ab87664a6a04ec083071e07fc02d803b00fa031410180bb019602e414f82a5010e207c0be8e31052617ac103809d134a02ac1d980bf254e07a411887c106c6212205fc3a300b600ec03e80cb018a0a7c1538db30ada15142e08623062e1d8c5178590817307fc14f82a703321e0c2b680c881574a2c0608199065e064c2608782813b0e8406281ff013a4a2c22c81991be203243c1409d852617ac14f83b3089a0dac3b1883f0d9d021e0ff805b1dc5020e02d8e81013a07fc02d8203103e00ec04180c5017602ac04383cf051602cc09390bd0ea902ce85e86cc8157080c34b8793024e0a2a04ec1ff00b6080c40f803b02ae020c062828b0175025e3468ed10f11025612d8a1080d70a8435740618d9a0084307405980d228648c49135229a422c2748f55144e016432e8653160501665138aed0c8e2bba02ac0150a22000c2ec805900c21af41f4849300aa1ad4253806b126644d46eb85a1098a2b5a035cadd10fe45941e482e880ab018435e84930a220d64850805480c3176401084a100d21ad455b849f222101667e780150b0a176435e83e90926016435a84a715b644d457840598d7a124c2c28003031242847dd87530b42228c44b9005175221ac1b49189089a1b4202ac15b0ea5005605f86b6802704d4200400f8006002e65e80008007002c00186b48017002c35e8001092a03e4782867b0cf21c3c355870d0d6e) (ReplayFast.packedGroup 6 0x560018e9506ea46fa007c00f1a06000c5df80151ad6130433680010b763c6c694401582da000a007c021001e3b0c682400f8042086400780010cda12ec17d80030042161c28c800f000219b425d85450bfe36cc85e83cf006e4304342867d0d72362c0368ce5008208c467782fd038a09e4442400f8006161c01083bb04ea39b2005c0890007005c0058587001e005c00585870006018c00e806a8017002c8d080150042000c2e5801f00721aba00fc003002a00842e5800b06ea007c7dd8f830ad6000402886270e7204b43c9401f802e1464005908f0e3a19f425d86f30a8a1fcc2ff84f309e2278a00ed1a1001500560058003002e00541e98697003a1464029401d80061abc339806a802b42f400540038006007400b8d95003e002c02a801509ca15e41128abe803b010c25380031f9e002c1ba83910092225c0278059003a023c00f80170bb2016c22890770a9a206402a405b80763f3c07490d880b322a400b404f8006002c0248017009e053c30e929513f5013e02184a700063f3c00583750722012444b848b003e00dc047801d01261c7433e86f3009e176402c87470eb21fcc1ab84f104a9016600e85d9214205041ab858504a9013e3798003002e002c33882191f96105c8d580550a1a024200ec09d003a1a6a024d18f0015010e0058003003e3f3c00b928b017e005200fc00b06ea007c49b8390803f0ee4001c00b002e161c00f83b3002a010c89b805909ca000a021c00b002e161c00f84a1002a0ecc3c785f70fbe14cc2f8401f802e161c03a800b0086013c988841900d20da47328015003e0f643a687a703060e9200fc0170b0e013c87884191cca010c988836900d2007c7ff85410c2203c403d8048809f007c02d8061126e013a030c3f30792459406685ae809f0edc02d801f009e01ec039806108b2031422a40618016005c2c38043002a007c2ec805509ca00ec03a83a1083610742fb8ae1073a14bc27d86710a0a0044205873d15d5013e00580170b0e010c00a805b133e0f3c73786e70de21bcc382868700c2107c02785d9227a3ef2030c7bd08b1016e02180170c3a0da48a685871c22002c42880148087007c01d80170042052c08080b31e3a022c30e84af10820aec947401f80160dd48ca400b802e002c00f85870086005c00f858700161a2c34684e5197a01642ec800100ce2b041d98071093e124c030401f801641fc005801f00861d9c3d1868b002e1b3402d931102b61a8c1e2875480b7002c00f80430ece1e8c00b860f07d212547b4815b0ea9010e73f800e803f002c02d8fcf002e14644fc8e8b099242ec0438f0d074a007c3eb8a6d07be010c03b82ed086241d44fb87b3029e023c1b3883e811f16c43cf86cf02520672043c3df1cfe010c13b8271053a0a3c8fd90c30211016e005805b20fe1b3424f868c80b7005c005851900ee1d54043861d13ee1a3435185d9025a016c05584a702962752043c0170016146403b8755010e183c01093110b7a12844e686a306d21d448a382ea810f0fa47b4907f0d99016e00b85bd094201a443f400b802e002c0438519011e154c02d809713ee1a342ec809b016e151425d8a6d0172182435182311bde1bfa05ccaf5114e173205bc0170ba6154c3aa841508be018402d85ff01ed026e0058087011e005c04b85d300421a342ec85530eaa105422f80611466016c28c90771b6617fc536843b0c521c6438785850ccd025e0058087011e154c02d80170a32183c06180910e26025c83b81970bfe36d435140978016021c00b8519011e154c02d860f0186024438983a707d2025c37c872313b611a40a98629128629b42a285ff1f0a10ec8dc812522b61d5204bc0170a32016c30780c3012219f439d4091874e0fa437987050ef61fca047d15f018d021e005808722be003a043c00b0d16139400780670d1a17642bc89371601016e246849b00c1002e00b858700b61a2c2a9800b0d1a13942ec849900ce01c41d99137158101c600b858700ce06445754067810e13b202dc0170b0e016c1c7800e80b7005c44180430b0e0e14887853f002e161c53186b70bb22992029c6c11f8a037a01cc9ff0d81005e01c80171cfe031a00bc01700a6172c1f4803900b600040f6916512ba0e3c6eb8cf70d81016e00b80530dfa172a029c01700421a5c0298b9f0001014e00b80210d2e1e5426e85130072018c0f6895d00d60f6c1f184bb0d82141c2c1879312ce4252027c6b50ea6091435e404980ce1f4201cc017009200e476187948073012401c80530076016c01b80710042129c0a5810101d23c7404585ff22a2267c1e783790dde1b9c35886f3009e1ea42e3808f1f5e36942cc404f806e013a047c4a71e3a052c08081bb068223f4010844f030e03f4257408b894e3c740a5810103760d0447e80210076490c6aa86d51c9a061c1d08803055202b40778601247a3f22038cec30ed5014e02480390002030401084a70296014c2e38569138608aa029cdc90001012601c80170aa61b3403080c70296129c010803b07d203a434689c31f5500e600b80391d86154c3d187670b022e7c00081890092053c029807104523f3c4e683d907c217fc51e850701ea049c3aa4071802e154c01d860f092a0fa4038836d12b6261c1d9897880e3053c0c482871146212c3aa812711ad014e00b8553029e)) (q (ReplayFast.packedGroup 6 0x13e76191a1006e013c01086fd1ad5013e5e18013007e015c0be82a101d203fc11d8d7119a2028c0909257009d019e28c858700ce34f2076c5191b660ae41188e170265038607480a103520a1206ac03b020201f4069805f057a087a062cde121a9013e0aa816a803b3e64021804f0039010e22f8043001d02be0ee80fc80a345c4860401d804242f400e845f07a6003c65e8d06802701d41dd8075002641fc2d1859505360a64147829d04e609c4250863b0bba0dac0288057018a045c01e841f25c24b940818451047202ba028c075002641fc14c84a1051e0a741b585950bba09c413b8051171e020c228844d0341014603a801320fe0a64147829d1dba0dac07c819700a1004e06a801301da049401f8b6f00ea165414783bb030e00840d983ef0bba03820c3c28f053a3b7445f80f91c662df2009c01301ab015c01d80c4802700fc0768b6f00ea0a3c14e827104ee004c02080d511863b72009c03f16de0a3c14e827104ee061c76e80d5001a02840a9819907a6004c5be4199972a0eac5c14187851e0a6c0bc80ed004205241f78187172a083c03783f91201061e010803f07a62ebc5c98b9b10ce2eea076c03f16de168c14d828f0b5209c40d2802101da4bec069842b001a010401d80f3020602840bc81ab0332061c1e98bc11e362e520c3c07512d2061c47f41a5807e2dbc147829d04e209dc0d041a38a7602ea0d0c0d301ae3b7401d419980de2e4a0cbc05f00c506561f48d6c832300f40c7c10100f906367618177a0fe01d4010816100ae05f411d85890146062c207810702ee0482083c03d020d05de5d883a70a2a3d1479e86f523d901762b1805c820f041c0bb40819d4e0202082c10502ef05dc03e4161807e463474a409780ae041404b412ba10a04260b3816081d7078403f409593ae03ac04a8a9681d7097412f8a0681cb0a5407580e5021201f40eb812a831702ec081855d0b11015602a80a30555061e130894a830b08dc4664183858a3b720bfc2930522094a0bec057017105ee02b803b014202e4040875f0001018e031822282f3018c10e407f80c60882000c07f00010206040800080fb01f40004085810a0002083c10700010416082800082ef086c000407b80f6000203cc079000104060808000807700ec000403d807a000202bc057000105d609287cc82ab0a5c0aa415182a24a2a09fc189055902be19289d880db112403640738b8201ca056c0af015904de09f81288233046409b415f807e057a0b9c02104e905c622381b880ff015c03f408180ae020203ec05700f904fe09f8164819311c423c80c9014905be05b888c820703f40b140658936419c12c868102a6391403280a0817b027c1934091811e02e40b180e91d4e0a9c1498091017a040a016c02f005902b600c80ad022d02ae20c83c8805b02ac9624003805a000a005c00b069d05b6255800282d3205c001416780160b5a04fc00b013d046608c800282cb05ec00141638f7e000a0aac15500050586884800282bf0c0c001415d80161de20acc31300050546001800b0d5905060058288827f002c231413d801611d209cc8890005034600580d0826f002c1204133801605ca098c00b0be504b600585668257002c4074129801617da091c00b0c0104866788002823b0d9400141179046000a08ac8090005044e005869e8223002c2fc410d95aa000a084c00b0bdd040e005820481ff427400140fd8bca000a07dc00b0c2103de741800281eb400400140f1a65a000a077d30f000503b697e800281d34c1400140e3a076000a06fc15d00050376126800281b73dac00140cda37e000a065c7250005032600585b2818f074400140c5801616aa061c00b0add030684180028147028c00140bf9c9e000a053c0a7000502ee00583a480af015c001402b801600aa052c0a50005028605080028173376400140b782c6000a059c169000502ae342872f0d0100fe01f80c68093000c024888880e7002c2268a20807f000c02b838f007e01cc0404099813222f2054cb7515690276001923b206613b204dc0031c6240ec8b240978006002c0544091800607bc7f681c70f7d023e170800280bf000c02f81fb1bb1022e149829f06d502260058003069e0d3405240678006147c0334087800637d46ec40738006002c963803f00ae429c4ae81ed054e01fc6d181db017501c600587ee80db11140d2899e80d745d407340698016128420c842280cf084c0f54061852a3fe202ec00b0c7e17d43c5405b8c82016c56686491591016e321865515950166249826680ab000c02e81710141014e021804e80a3231445d82611169013e98a80028087000c021824f084a05dc0f5811301da048c94182da809340ec73b4043800605dc0524039a206000a019c6d90005007622f842d003e007401984a10042086420c92510c3a430485e92550d0a19f41e786750dea1ae46c58ef5024a394467a83932331007e4ee800f801e005400ec01d06ea353200ec3f10005005600a801d1d86342a00ec00300162e245c385e50a32161c945813f1f76339a00bc12d01f6000a00ac003094e41fc945857301ce00546ec823b002e050400e8eeb0001005e0058003002a376411d80a102d2039c84182ef20fe129c94580a3002e000400ec0031e2e3eec5e585bb1a61005e00b8dc91795005e03a889f0519) (ReplayFast.packedGroup 6 0x96016800101f2009400d8015046a08dc019854f239e0a1c06781691f9e28f44e64033802a009411b8235120a00540128237046a004c01f801b19fe2e0414391db13da41041f08ea3025a02b2016c03f0002463445e4025916e00b400d80150066244c4668025007e0da448b82f102d63b0c676403380360054012803f06d204c43a189170112249c495864d1a02101485e402d800200b4141803311ee017c14381788067085c000402d800200b40e7820f00fe23da016c8b7119a0094489842d05ca0abc13d86cb0d4204ec085802d065a186c01985dd124e101c48f830f109d00ce00d803311ee0b2c49383ff080e247448f84a100c203da019c20d0bb60b3a016c01b00ba0b1c493840707fe101448f891d123612848b2402581f2000200dc161000300ec000802100ae41fc253817d0142405c005801b00fa017c01281bf00da062a012c015007e000400d807d00be003c83f869102ee3f2200dc1010001002e50b89a700f9000602b817d001603bc0128001076e027c03c801b02c6007c0b44025801603bc02b80e9014205f401f801507723f3c03c807b255e285c03b801f02c6147c3f28025008a025c6f38550803f08043f2400b803e0004250813900ae028401f8015001608d4016803d01ca045a005c015124a22dc48e932900161fd2016c015046e473c11a40018942015c07480a102fa00541d980010b12157403b401f82fa015c07480a1002a0eec1db801b0272007c11a803d01ca01f404f8ea6803f247c45b83fd1239006e1dd8015025a15744ee4015803e00fc00a918d005a161c03a90f10272023c00d8033052e056c03040338bc63b7404c401b807e005400f918d21e204e44ac8587026e258c04e80f5014a02844738253243a05fc00d8467054625242f180c10632039a016c161003f007c02b80e902fa00542c38ea7010d007e02b80150b0e01d4016861d02c6007c15389cb00ed00b636b8057003f00542c380a102d2007c0344001a55e01840008085007a488200fc0150baa11dc05580490786056200ac01f002a187401683bd22ce00cc02d8129011a2aba02dc0150c3a27dc0414033a2ce00cc0688033173a459c00a861d0252016a019d07f22ce005430e85450a9a0ae41cf8f8b22622be402d402d803e00cc00a861d1f9e02240168f5d057227dc0758043842e20f2016c01f011e3f3c83f80150c3a00b2019d07f002a18740be8fcf0086054408f402d812a022c021401fa0fe00fc00a801f005a015c7e781511ad205a43ff90bc805b007c0198013007e005430e821700e22ef46b480fd022a0ae44168ccd0976349c09380f9005901c600a861d0cda415425d850b057234da019c01f20fe00fc00a861d1a0234540cd80d10571007e00f80150c3a00fc83f8d010336039c5c885170486004c86089970d0a19f467586b9202a08c428584d1210208642a48fb905a2354c0a383c6803f145c121801500e200cc00f931101cd01c6009803f002a354c1e78bf902b500ce009803f002a2de46668071132e32da00fc01f005e145c7d4401f8a9e41fc0098057014203a40b18fcf011e0604153815a802b007c0098033013600540ec818906d200fc2f183b9019a02e407481512476029c75388fa814f13e44a7409b802a062414a82930772025601f80cd022e107c0814033894204b420c8fff1cca1e9a00ac03320fe3f3c01f801519f500ce019907f06d2117c00f8042811b178c4d3817f0129020e0418aaf02da18cc28c80fd011a0ae2021c03f077202240668aaf017227dc0bf85e2806741fc009803f033a34045c8815b002e086200fc3bb0942110c05d81130a7641fc1dd8db30a8e185c228803f0772046404780cd022e058c15380b4802b10b40538015025a106400e8e6500ae3f3c0198043003e05040ac809b04d9029e2508015801e1bb400a8d0c808f085c6e98e610476011c053400b80161d0c2ed85e3058e46242dc914d05220184117823705b629140b5819d098229c452a864714dd027e01f918d019a05f42ae812d00ee045a02ec10d06d50166086911e801f00fc02784a720fe15cc02c8057014202cc02e81010076052c95481bf143201f402f8fc9002603a416180db041a0d440be823b019610b40c48021218e0f3c0b1818d001e2f6c57d82630d8a1c4202ec05900ae013c074817d094e4a2c753805c810f00ec0c7405d80b20644027907f00b2015c04384a72516058c153817d040203040bf85e301d2032c04f802100ba031405482f3148e06745228fb502960352062c04f20fe016402b8087094e4a2c0b182a702fa0804009853f04664c240a6812325ed030600986170a6614f425c80fa8153015c05081ab00cf00ec03e405982c2013e02780590042015c07f808900ce04e4050815301820a846b68cd31aea065420b8493074e16142ec846b0e3e1c8401d81010dd21c1c03e8e6f14fe269c1e780a90c590306010804f00b2015c05081530182126401f803b020201f402f8103081e00dc84f81250b921fa42cb858f01e229d2060cd9301cd01660278fbb234200fc02c80ff000603342e7910d178d01660108089002603042ec858502aa173c4fb91890bc6269c6eb82930522031469680591a5103066978bc7018232f46ba40c18042004c06080a301fa161c9458d9501da37840af844101c1055601f918d12bd))) (q (q (ReplayFast.packedGroup 6 0xd4400b86df02ce003200bc001002e006c004800303b2004c0c4801d003e14f421085e6803f08c41438041002642143098db30121007611882870082004c1a880fd0039005e000801b000607640048231050e0104009803f06a2269400b80af001a05c400ec113003a4214048400d8dbe08c40064017800200fc4d2801b000607640048231050e0d4400b86df001b04241718057001a3b2200bc0010006002400d803f134a3c4405d81890952005a00ec231050e2da419181130255006e00080090006076401f818906a200e40a1910509522da40b880bb002f14cc1dd4009800e000400181d9007e002401c910501ce0f3c1d790bd1ab9002600181d9002200240008007002600fc6ae8bbd21da05ea008c001000e010401f8189001235740c98d67093643b40be823b265205d40d84009800e00048078ec31ae5001602b801f02c5000e00280110002001c01f804f177a357401080e70006333409780170de61c140048007004201aa00bc67d0e263d2c1e78ee500ae040404380a101a6017c07840118002001c01f8005009e2ef46ae8013024a0524001819d002219f49928ee51a4e015c04381070142017c05f40118002001c01f804f199a06740638d5c8013015c3fe80a0800b005c01f801b1cd21a0434286b90d622dec5bf802f00220b940028ce3041e3e5c037803100120ad40e98f070d8e012c1988333044d00160008007003600fc00b8cf91cd21a047228b7b16fe004417282171e0a398407982b5009a473c10c80050d29006e0038001002e430434086eb1e6a342200bc017000e015c050801b0dda345200dc001251605cc2544017802a000401b91a11d823412008c007007e34040088017000200742544017802200fc8cb4011802e004200cc0070002342200bc00100ae00645c182a1170a00fc68380e919f2005c7dd803b043233940828054803338b400ac007007e3402008c0070339003614f829100c5002e02e8059058a019a003c001001a001c0868a1d0016013c01f8011002a149487f801900360c0408e80230b9e17445d68b71025e20e2011c00106c20434009803f01b6017c07a81ab046a034c50f80410b8a29d200dc023000600a40c24019862a08da00ac001021a2874008804f007e005418a81a7113602941dd827d243900560868a1d0022004c00a81ab058a03bc05080f5037a006415583170602046c23040158002013c010803f01a605bc4d28f1107761a4429a80ba802304340da81af05aa033c050400d801a002c0108089108a002c0108089001a176c00889a7002a1ca4486826112a50056008802101121ca432d864312a900462c7859300420224008896112c6191c4a440118002008401f80cd0bc602e407f82930856062a006d14d0002002c0108007001a009c705830d003600440be80010a820d7c099855d02790046000800b000e00340138e0b061a006c01f8541009e1a441af8573004217fc099850d0a56036439b400d804200f427f400b800200b4003800b001a12a400a80111299005624c8001093e124c6814011800200fc44c81d906aa4684677400d80a6003402b817d0076028401280b1002a015c074817d002608dc11982531d4e0574153807d0a0a0042012c057014200ac00ac051046d0036000803f090604fc00e8898801700b400380430072002c022800d002a00941ad8a86804b000401f801d005e086467c907d03260cda00ac03f0b0600541ad801d19f900564a98643004a2552006c007005a01140218015006621142f1823105260b348c4800d014211cc081400d803200345b94045800200fc190831d008a177c70f80d3019e0a4c4d2817102060792022c0010086011418e83210016038c42884ff0a8201cc06180d31c3a3b74164893104690116000831d0642038c00985d1002a17b40b2861f014618d42e085bf055608d406982c91261002e012800b00ae02840be80e300260114023804900a305cc94540498076012411a810501b9011e1798aaf08e6157405d4045801600ec02282f3008e2aba005c03b0015011e02b80e902fa0ecc040404580ae028401d803f06420c74022804708e6068c000813d01750126000858d0b2e187a023c8350a821622022c0010b6e177c53a404381120004254803f10a200cc2db85df0e86387c190830d052a034c0678117078e0f92015c057007600ac1008162807b205441580a4806700cc4aa89530c8a2532019c033133219744c140338c8e194c4c0402d800e01641b4831700ba0b1c162802d0086019a016c0250002017416282c717b200fc25488531bc900a600084f6800f00a4003892a80530224012c137019218d41dd81110ac611fc0524015826e032494540078c520054003892507662462003c6430c921944003401b816e1f6c07f4015923e24ac32586530c8a001e493891722a224a2000c007000200940928688800f00940a2801b043200040168015007e33f473486811c8a19f46c58025024a085c2c080470052054c003814f0656043a016c0510001009600d8001004a03bc76e82c9005a085c47b402d804a000400d80ef1dba0afc148829703060054016823513da0104019803d1dea02b406b403d80260f8475180bb00ee111c05e40338002006c0778edd05920a441498297002a094c0b180df014a2774957807709621e92016c015046d) (ReplayFast.packedGroup 3 0x5407f801e8063054c00980a0805f3e0c0be40139f06015a002c0130009003601f800c805b004c0bd4001800204fa003c00701cd00ae00981208007000c0cf40298006245a013c03f0002001c6ae4025800e00fc5de4023807e001c6b4401f800e00fc666401d800e33aa00dc03f000e349a004c0071721001602b80e900aa0012001c001000e000c01f800d0012005c6938d5d003603e41078064803700040038003007e003400480171aba349c838867d0e0a015c0be80a10476054c72f87fb0ae64ca42bd80e71ad205cc1dd4017800e00048078fbb1a5d00360038001177a403c5e340098036000c0ec8009050e)) (q (ReplayFast.packedGroup 2 0x38ca000c02f1f0600ec0828003001e002c006802d000a000400882310051000e7c18025000e006c0018015020e00ac3768022800700c400980270936000c354867f225d001e0188013004e00d404986830d56001c00a849b0005001e0188027006a004c049867d0e0a00843fd80068027004c0138135025e) (ReplayFast.packedGroup 1 0xc00080170006003c7dd801c800300bc7c1803b0006003c0828001003200241e9800502ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26106 : (runProg 6 (evenMask 217) (s26106,get4 s26106 0) p26106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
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
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h24 h35 h36 h38 h44 h52 h72 h74 h85 h88 h99 h102 h103 h104 h108 h116 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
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
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u22 := (R u24 (R u21 (R u6 Z1098 6) 21) 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s26106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4358 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z973 91),Z5337,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 Z2235 44),Z6776,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3160⟩,⟨⟨(R Z190 u72 72),Z4664,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1331 u10 10),(R Z5546 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2429 u103 103),Z7125,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3375⟩,⟨⟨(R u74 Z602 74),(R (R Z4791 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1528,Z5863,Z1528,Z1528⟩,⟨(R u52 Z2662 52),(R Z7452 u128 128),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3663⟩,⟨⟨Z773,(R (R Z4887 u8 8) u72 72),Z773,Z773⟩,⟨Z1753,Z6312,Z1753,Z1753⟩,(R u52 (R u24 Z2872 24) 52),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5402,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z2313 101),(R Z6805 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4714,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1388 91),Z5735,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u104 Z2463 104),(R Z7171 u128 128),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3456⟩,⟨⟨Z669,(R (R (R Z4807 u8 8) u22 22) u72 72),Z669,Z669⟩,⟨Z1546,Z5976,Z1546,Z1546⟩,⟨(R u101 Z2740 101),Z7526,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3753⟩,⟨⟨(R Z802 u8 8),Z5026,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1902 101),Z6514,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2940 121),Z4092⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4540,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z5428 u22 22),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2356,Z6875,Z2356,Z2356⟩,Z3265⟩,⟨⟨(R u74 Z496 74),(R (R Z4743 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1424 91),(R Z5780 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2553 52),Z7351,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3547⟩,⟨⟨Z701,(R (R Z4840 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1585 91),(R Z6028 u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2794,(R Z7696 u128 128),Z2794,Z2794⟩,Z3825⟩,⟨⟨Z830,Z5104,Z830,Z830⟩,⟨(R Z2086 u33 33),Z6662,(R Z2086 u33 33),(R Z2086 u33 33)⟩,(R u121 Z2978 121),Z4210⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4594,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u24 Z1219 24),(R (R Z5466 u22 22) u36 36),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2388,Z7071,Z2388,Z2388⟩,Z3282⟩,⟨⟨Z534,(R (R Z4767 u8 8) u72 72),Z534,Z534⟩,⟨(R Z1498 u85 85),Z5822,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2593 u116 116),(R Z7397 u128 128),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3614⟩,⟨⟨Z751,(R (R (R Z4866 u8 8) u36 36) u72 72),Z751,Z751⟩,⟨Z1644,Z6158,Z1644,Z1644⟩,⟨Z2839,Z7761,Z2839,Z2839⟩,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z922,Z5189,Z922,Z922⟩,⟨(R u74 Z2162 74),Z6732,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R (R Z3102 u108 108) u116 116),Z4304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4368 u22 22),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z982 91),Z5366,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6782,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3174⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4672,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u74 Z1352 74),Z5601,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2434 u103 103),Z7132,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3382⟩,⟨⟨(R Z616 u108 108),(R (R Z4795 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1533,Z5871,Z1533,Z1533⟩,⟨(R u52 (R Z2672 u36 36) 52),(R Z7478 u128 128),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3670⟩,⟨⟨Z777,(R (R Z4891 u8 8) u72 72),Z777,Z777⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z6332,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4476 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5408,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z2322 101),Z6836,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3211⟩,⟨⟨Z406,Z4724,Z406,Z406⟩,⟨(R u91 Z1392 91),Z5747,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2484 u108 108) u128 128),Z7297,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3470⟩,⟨⟨Z674,(R (R (R Z4811 u8 8) u22 22) u72 72),Z674,Z674⟩,⟨Z1550,Z6008,Z1550,Z1550⟩,⟨(R (R Z2776 u22 22) u38 38),Z7552,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3795⟩,⟨⟨Z807,(R Z5073 u22 22),Z807,Z807⟩,⟨(R u37 (R u35 Z1970 35) 37),(R Z6530 u128 128),(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,(R u121 Z2944 121),Z4110⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4548,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1157 24),(R Z5441 u22 22),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2362,(R Z6882 u128 128),Z2362,Z2362⟩,Z3269⟩,⟨⟨(R u74 Z500 74),(R (R Z4751 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1428 91),(R Z5786 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2573,Z7359,Z2573,Z2573⟩,Z3564⟩,⟨⟨(R u74 Z709 74),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1592 91),Z6112,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2803 u102 102),(R Z7722 u128 128),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3841⟩,⟨⟨(R u65 Z866 65),Z5135,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u121 Z2102 121),Z6678,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2982 121),Z4240⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4610,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),(R Z5490 u22 22),(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨Z2403,Z7079,Z2403,Z2403⟩,Z3289⟩,⟨⟨(R u91 Z548 91),(R (R Z4775 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1503,Z5841,Z1503,Z1503⟩,⟨(R Z2642 u116 116),Z7409,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3633⟩,⟨⟨Z755,(R (R Z4872 u8 8) u72 72),Z755,Z755⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6166 u128 128),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R Z2853 u103 103),(R Z7768 u128 128),(R Z2853 u103 103),(R Z2853 u103 103)⟩,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z930,Z5204,Z930,Z930⟩,⟨(R u44 (R u35 Z2175 35) 44),Z6738,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,(R u57 Z3112 57),(R Z4320 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4410,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u24 Z1002 24) 52),(R Z5378 u36 36),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u37 Z2278 37),Z6790,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3192⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),Z4688,(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1379 91),Z5660,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2439,Z7158,Z2439,Z2439⟩,Z3390⟩,⟨⟨(R Z640 u5 5),(R (R (R Z4799 u8 8) u22 22) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1538,Z5966,Z1538,Z1538⟩,⟨(R u37 Z2706 37),Z7486,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3732⟩,⟨⟨Z784,(R (R Z4899 u8 8) u72 72),Z784,Z784⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z6348 u128 128),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,(R u121 Z2932 121),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4516 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,Z5416,Z1139,Z1139⟩,⟨Z2342,Z6843,Z2342,Z2342⟩,Z3251⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4732,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1398 27),Z5751,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2519 121),Z7310,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3495⟩,⟨⟨Z681,(R (R Z4821 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1554 27),Z6020,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2780,Z7558,Z2780,Z2780⟩,Z3813⟩,⟨⟨Z815,Z5084,Z815,Z815⟩,⟨(R u37 Z1974 37),Z6552,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2952 57),(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R Z4560 u36 36),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5452 u22 22),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2371,Z7057,Z2371,Z2371⟩,Z3273⟩,⟨⟨(R u74 Z507 74),(R (R Z4757 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1447,Z5793,Z1447,Z1447⟩,⟨Z2585,Z7385,Z2585,Z2585⟩,Z3575⟩,⟨⟨(R Z721 u70 70),(R (R Z4856 u8 8) u72 72),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1606,Z6126,Z1606,Z1606⟩,⟨Z2815,Z7730,Z2815,Z2815⟩,Z3868⟩,⟨⟨Z898,Z5162,Z898,Z898⟩,⟨(R u44 Z2118 44),(R Z6686 u128 128),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4254 u22 22)⟩⟩,⟨⟨⟨Z175,Z4632,Z175,Z175⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5498 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2411,Z7089,Z2411,Z2411⟩,Z3341⟩,⟨⟨(R u91 Z557 91),(R (R Z4781 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1512,Z5847,Z1512,Z1512⟩,⟨(R u52 Z2648 52),Z7439,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3641⟩,⟨⟨Z761,(R (R Z4876 u8 8) u72 72),Z761,Z761⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6256,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2858 u103 103),Z7840,(R Z2858 u103 103),(R Z2858 u103 103)⟩,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z934,(R Z5321 u22 22),Z934,Z934⟩,⟨(R (R Z2220 u99 99) u108 108),Z6746,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,(R u121 Z3137 121),(R Z4328 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4428,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,Z5390,Z1018,Z1018⟩,⟨(R u101 Z2304 101),Z6800,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3202⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4704,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1383 91),Z5720,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2447 44),Z7164,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3446⟩,⟨⟨Z648,(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),Z648,Z648⟩,⟨Z1542,Z5972,Z1542,Z1542⟩,⟨(R u101 Z2729 101),Z7517,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3747⟩,⟨⟨Z796,(R (R Z4903 u8 8) u72 72),Z796,Z796⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6394,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u121 Z2936 121),Z4078⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4528,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5423 u22 22),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R Z2351 u38 38),Z6869,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u74 Z488 74),(R (R Z4737 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1404 27),(R Z5774 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2537,Z7343,Z2537,Z2537⟩,Z3524⟩,⟨⟨(R u6 Z691 6),(R (R Z4827 u8 8) u72 72),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u27 Z1566 27),Z6024,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2786,Z7691,Z2786,Z2786⟩,Z3820⟩,⟨⟨(R Z824 u72 72),(R Z5091 u22 22),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z6564,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z2974 121),Z4162⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4578 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1199 u88 88),(R Z5461 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2379 u102 102),Z7065,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3277⟩,⟨⟨(R u74 Z511 74),(R (R Z4761 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1483,Z5818,Z1483,Z1483⟩,⟨(R Z2589 u116 116),Z7390,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3602⟩,⟨⟨Z728,(R (R (R Z4860 u8 8) u36 36) u72 72),Z728,Z728⟩,⟨(R u24 Z1623 24),Z6132,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2832,Z7756,Z2832,Z2832⟩,Z3882⟩,⟨⟨Z911,Z5177,Z911,Z911⟩,⟨(R u74 Z2150 74),(R Z6706 u128 128),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u52 (R u44 Z3069 44) 52),Z4288⟩⟩,⟨⟨⟨Z182,Z4652,Z182,Z182⟩,⟨Z1307,(R Z5532 u36 36),Z1307,Z1307⟩,⟨Z2418,(R Z7094 u128 128),Z2418,Z2418⟩,Z3355⟩,⟨⟨(R u44 Z583 44),(R (R Z4785 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1521 u22 22),Z5853,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u52 Z2654 52),Z7447,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3647⟩,⟨⟨Z768,(R (R Z4883 u8 8) u72 72),Z768,Z768⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6292 u128 128),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u52 Z2864 52),(R Z7847 u128 128),(R u52 Z2864 52),(R u52 Z2864 52)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z964 91),(R Z5330 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 Z2227 44),Z6768,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z3144 121),(R Z4344 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4360 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z977 91),Z5339,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2236 44),Z6777,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3166⟩,⟨⟨Z191,Z4666,Z191,Z191⟩,⟨(R u74 Z1345 74),(R Z5547 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2430 u103 103),Z7126,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3376⟩,⟨⟨(R u74 Z603 74),(R (R Z4792 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1529,Z5868,Z1529,Z1529⟩,⟨(R u52 Z2665 52),Z7474,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3665⟩,⟨⟨Z774,(R (R Z4888 u8 8) u72 72),Z774,Z774⟩,⟨(R Z1760 u102 102),Z6326,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u24 Z2874 24),(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4468,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z5403,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z2316 101),Z6829,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4716,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1389 91),Z5736,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2465,(R Z7172 u128 128),Z2465,Z2465⟩,Z3460⟩,⟨⟨Z670,(R (R (R Z4808 u8 8) u22 22) u72 72),Z670,Z670⟩,⟨Z1547,Z5990,Z1547,Z1547⟩,⟨(R Z2748 u85 85),Z7528,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3754⟩,⟨⟨(R Z803 u8 8),Z5029,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1903 101),Z6516,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2941 121),Z4094⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4542,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z5429 u22 22),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2358,Z6876,Z2358,Z2358⟩,Z3266⟩,⟨⟨(R u74 Z497 74),(R (R Z4746 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1425 91),(R Z5783 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 Z2554 52),(R Z7352 u128 128),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3550⟩,⟨⟨(R u74 Z703 74),(R (R Z4842 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1586 91),Z6105,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2797,Z7718,Z2797,Z2797⟩,Z3833⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5111,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u121 Z2093 121),Z6664,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2979 121),Z4212⟩⟩,⟨⟨⟨Z141,Z4596,Z141,Z141⟩,⟨(R u24 (R Z1223 u22 22) 24),(R (R Z5468 u22 22) u36 36),(R u24 (R Z1223 u22 22) 24),(R u24 (R Z1223 u22 22) 24)⟩,⟨Z2389,Z7072,Z2389,Z2389⟩,Z3283⟩,⟨⟨(R u91 Z541 91),(R (R Z4770 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1499 u85 85),Z5828,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2594,Z7401,Z2594,Z2594⟩,Z3615⟩,⟨⟨Z752,(R (R (R Z4867 u8 8) u36 36) u72 72),Z752,Z752⟩,⟨(R Z1653 u88 88),Z6160,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2841,(R Z7762 u128 128),Z2841,Z2841⟩,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z924,Z5190,Z924,Z924⟩,⟨(R u74 Z2163 74),Z6733,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R (R (R Z3103 u108 108) u116 116) u128 128),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4378,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z985,(R Z5374 u36 36),Z985,Z985⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6783,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3175⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4676,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1355,Z5636,Z1355,Z1355⟩,⟨Z2435,Z7134,Z2435,Z2435⟩,Z3384⟩,⟨⟨Z618,(R (R Z4796 u8 8) u72 72),Z618,Z618⟩,⟨Z1534,Z5958,Z1534,Z1534⟩,⟨(R u52 (R Z2673 u36 36) 52),Z7480,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3697⟩,⟨⟨Z778,(R (R Z4894 u8 8) u72 72),Z778,Z778⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z6338,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,(R u57 Z2929 57),(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5409,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2325,Z6837,Z2325,Z2325⟩,Z3219⟩,⟨⟨(R u1 Z417 1),Z4726,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1393 91),Z5748,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2490 57),Z7301,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3472⟩,⟨⟨Z675,(R (R (R Z4812 u8 8) u22 22) u72 72),Z675,Z675⟩,⟨Z1551,Z6010,Z1551,Z1551⟩,⟨(R (R Z2777 u22 22) u38 38),Z7554,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3799⟩,⟨⟨Z809,Z5074,Z809,Z809⟩,⟨(R u37 (R u35 Z1971 35) 37),(R Z6532 u128 128),(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,(R u121 Z2945 121),Z4134⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4550,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1158 24),(R Z5443 u22 22),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2365,(R Z6883 u128 128),Z2365,Z2365⟩,Z3270⟩,⟨⟨(R u74 Z501 74),(R (R Z4752 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1429 91),(R Z5787 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2574,Z7360,Z2574,Z2574⟩,Z3569⟩,⟨⟨(R u74 Z710 74),(R (R Z4850 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1596 91),Z6113,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2804 u102 102),Z7724,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3854⟩,⟨⟨(R u65 Z872 65),Z5137,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u121 Z2106 121),Z6680,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3012 27) 57),Z4244⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4612,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5491 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2404,Z7080,Z2404,Z2404⟩,Z3290⟩,⟨⟨(R u91 Z550 91),(R (R Z4776 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1504,Z5844,Z1504,Z1504⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z7410 u128 128),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3635⟩,⟨⟨Z758,(R (R Z4873 u8 8) u72 72),Z758,Z758⟩,⟨(R (R Z1657 u88 88) u128 128),Z6234,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R Z2855 u103 103),Z7834,(R Z2855 u103 103),(R Z2855 u103 103)⟩,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z931,Z5307,Z931,Z931⟩,⟨(R u44 (R u35 Z2179 35) 44),Z6742,(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,(R u57 Z3118 57),(R Z4322 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z1005 52),(R Z5379 u36 36),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z2281 37),Z6791,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3193⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z4692,(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨(R u91 Z1380 91),Z5691,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2441 44),Z7160,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3427⟩,⟨⟨(R Z642 u5 5),(R (R (R Z4800 u8 8) u22 22) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1539,Z5967,Z1539,Z1539⟩,⟨(R u37 Z2708 37),(R Z7487 u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3742⟩,⟨⟨Z787,(R (R Z4900 u8 8) u72 72),Z787,Z787⟩,⟨(R u37 Z1879 37),Z6362,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2933 121),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4520,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z5417,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨Z2345,Z6845,Z2345,Z2345⟩,Z3252⟩,⟨⟨(R u65 Z443 65),(R (R Z4734 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1399 27),(R Z5763 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2523 121),Z7315,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3496⟩,⟨⟨(R u6 Z685 6),(R (R Z4822 u8 8) u72 72),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u27 Z1558 27),Z6021,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2781,Z7559,Z2781,Z2781⟩,Z3814⟩,⟨⟨Z816,Z5085,Z816,Z816⟩,⟨(R u104 Z2054 104),Z6558,(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u57 Z2953 57),(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R Z4568 u36 36),(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5456 u22 22),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2374,Z7058,Z2374,Z2374⟩,Z3274⟩,⟨⟨(R u74 Z508 74),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u21 Z1455 21),Z5799,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2586,Z7386,Z2586,Z2586⟩,Z3579⟩,⟨⟨Z724,(R (R Z4857 u8 8) u72 72),Z724,Z724⟩,⟨(R u24 Z1620 24),Z6129,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2827,(R Z7731 u128 128),Z2827,Z2827⟩,Z3874⟩,⟨⟨(R Z904 u22 22),Z5165,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u44 Z2128 44),(R Z6688 u128 128),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4256 u22 22)⟩⟩,⟨⟨⟨Z176,Z4636,Z176,Z176⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5503 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2412,Z7090,Z2412,Z2412⟩,Z3351⟩,⟨⟨Z565,(R (R Z4782 u8 8) u72 72),Z565,Z565⟩,⟨Z1513,Z5849,Z1513,Z1513⟩,⟨(R u52 Z2649 52),Z7441,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3642⟩,⟨⟨Z763,(R (R Z4878 u8 8) u72 72),Z763,Z763⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6276,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2859,(R Z7841 u128 128),Z2859,Z2859⟩,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z935,(R Z5323 u22 22),Z935,Z935⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z6747 u128 128),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,(R u121 Z3138 121),(R (R Z4332 u22 22) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4444,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,Z5398,Z1029,Z1029⟩,⟨(R u101 Z2307 101),Z6801,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3203⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4708,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1384 91),Z5727,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2448 44),Z7165,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3447⟩,⟨⟨Z665,(R (R (R Z4804 u8 8) u22 22) u72 72),Z665,Z665⟩,⟨Z1543,Z5973,Z1543,Z1543⟩,⟨(R u101 Z2732 101),Z7519,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3749⟩,⟨⟨(R Z798 u8 8),(R Z4952 u22 22),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z1898 101),Z6494,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2937 121),Z4080⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4532,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1148,(R Z5424 u22 22),Z1148,Z1148⟩,⟨(R Z2353 u38 38),Z6871,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u74 Z489 74),(R (R Z4740 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1421 91),(R Z5775 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2541,Z7347,Z2541,Z2541⟩,Z3525⟩,⟨⟨(R Z694 u10 10),(R (R Z4831 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1572 27),(R Z6025 u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2788,Z7692,Z2788,Z2788⟩,Z3821⟩,⟨⟨(R Z825 u72 72),(R Z5095 u22 22),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R Z6566 u128 128),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z2975 121),Z4178⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4580 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1206 24),(R Z5462 u22 22),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2380 u102 102),Z7066,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3279⟩,⟨⟨(R u27 Z518 27),(R (R Z4764 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1494 u85 85),Z5819,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2590 u116 116),(R Z7391 u128 128),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3603⟩,⟨⟨Z733,(R (R (R Z4862 u8 8) u36 36) u72 72),Z733,Z733⟩,⟨(R u24 Z1626 24),Z6146,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2834,Z7757,Z2834,Z2834⟩,Z3883⟩,⟨⟨Z913,Z5179,Z913,Z913⟩,⟨(R u74 Z2152 74),(R Z6708 u128 128),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R (R (R Z3099 u108 108) u116 116) u128 128),Z4292⟩⟩,⟨⟨⟨Z187,Z4656,Z187,Z187⟩,⟨(R Z1328 u10 10),Z5538,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2420,Z7118,Z2420,Z2420⟩,Z3357⟩,⟨⟨(R u44 Z585 44),(R (R Z4788 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1524 u22 22),Z5854,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u52 Z2656 52),Z7448,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3649⟩,⟨⟨Z770,(R (R Z4884 u8 8) u72 72),Z770,Z770⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6309,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u52 (R u24 Z2866 24) 52),(R Z7848 u128 128),(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z5333,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u44 Z2229 44),Z6769,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z3149 121),(R Z4348 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4364 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z979 91),Z5359,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 Z2239 44),(R Z6778 u128 128),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3172⟩,⟨⟨(R Z192 u72 72),Z4668,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u74 Z1347 74),(R Z5548 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2432 u103 103),(R Z7127 u128 128),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3378⟩,⟨⟨(R u74 Z605 74),(R (R Z4793 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1530,Z5869,Z1530,Z1530⟩,⟨(R u52 (R Z2668 u36 36) 52),Z7476,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3666⟩,⟨⟨Z775,(R (R Z4889 u8 8) u72 72),Z775,Z775⟩,⟨(R Z1761 u102 102),Z6328,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u52 (R u24 Z2877 24) 52),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5404,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u101 Z2317 101),Z6833,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4720,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1390 91),Z5737,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u104 Z2470 104),Z7293,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3463⟩,⟨⟨Z671,(R (R (R Z4809 u8 8) u22 22) u72 72),Z671,Z671⟩,⟨Z1548,Z5992,Z1548,Z1548⟩,⟨Z2753,Z7529,Z2753,Z2753⟩,Z3756⟩,⟨⟨Z804,Z5033,Z804,Z804⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6522,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u121 Z2942 121),Z4096⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4544,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1154 24),(R Z5431 u22 22),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2359,(R Z6877 u128 128),Z2359,Z2359⟩,Z3267⟩,⟨⟨(R u74 Z498 74),(R (R Z4747 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1426 91),(R Z5784 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u52 Z2557 52),Z7356,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3551⟩,⟨⟨(R u74 Z704 74),(R (R Z4846 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1590 91),Z6107,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2800 u102 102),Z7720,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3835⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5127,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u121 Z2096 121),Z6668,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2980 121),Z4222⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4600,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),(R (R Z5470 u22 22) u36 36),(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨Z2392,Z7076,Z2392,Z2392⟩,Z3284⟩,⟨⟨(R u91 Z544 91),(R (R Z4773 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1500,Z5832,Z1500,Z1500⟩,⟨(R u52 (R u35 Z2600 35) 52),Z7405,(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,Z3620⟩,⟨⟨Z753,(R (R Z4868 u8 8) u72 72),Z753,Z753⟩,⟨(R (R Z1654 u88 88) u128 128),Z6162,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2847,Z7766,Z2847,Z2847⟩,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z925,Z5191,Z925,Z925⟩,⟨(R Z2164 u108 108),Z6734,(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3105,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4380,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R Z5376 u36 36),Z989,Z989⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6787,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3178⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z4680,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u27 Z1377 27),Z5656,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2436 44),Z7135,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3385⟩,⟨⟨Z621,(R (R Z4797 u8 8) u72 72),Z621,Z621⟩,⟨Z1535,Z5960,Z1535,Z1535⟩,⟨Z2700,Z7481,Z2700,Z2700⟩,Z3727⟩,⟨⟨Z780,(R (R Z4895 u8 8) u72 72),Z780,Z780⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z6340,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,(R u121 Z2930 121),(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,Z4504,Z35,Z35⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5412,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z2329,(R Z6838 u128 128),Z2329,Z2329⟩,Z3232⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4728,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1395 27),Z5749,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u57 Z2499 57),Z7304,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3489⟩,⟨⟨(R u6 Z679 6),(R (R Z4815 u8 8) u72 72),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1552,Z6012,Z1552,Z1552⟩,⟨(R (R Z2778 u22 22) u38 38),Z7555,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3810⟩,⟨⟨Z810,Z5077,Z810,Z810⟩,⟨(R u37 Z1972 37),Z6548,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2947 57),Z4142⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4552,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R Z5447 u22 22),Z1193,Z1193⟩,⟨Z2367,Z7053,Z2367,Z2367⟩,Z3271⟩,⟨⟨(R u74 Z504 74),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1430 91),(R Z5788 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2577,(R Z7361 u128 128),Z2577,Z2577⟩,Z3572⟩,⟨⟨Z713,(R (R Z4852 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1597 91),Z6114,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2805 u102 102),Z7725,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3861⟩,⟨⟨(R Z878 u85 85),Z5144,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z2112,Z6682,Z2112,Z2112⟩,(R u57 (R u27 Z3015 27) 57),Z4250⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4622,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5493 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2406,(R Z7081 u128 128),Z2406,Z2406⟩,Z3322⟩,⟨⟨(R u91 Z554 91),(R (R Z4777 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1507,Z5845,Z1507,Z1507⟩,⟨(R (R Z2645 u99 99) u116 116),Z7434,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3637⟩,⟨⟨Z759,(R (R Z4874 u8 8) u72 72),Z759,Z759⟩,⟨(R (R Z1658 u88 88) u128 128),Z6236,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R Z2856 u103 103),Z7835,(R Z2856 u103 103),(R Z2856 u103 103)⟩,(R (R (R Z3990 u8 8) u22 22) u72 72)⟩,⟨⟨Z932,(R (R Z5317 u22 22) u36 36),Z932,Z932⟩,⟨(R (R Z2217 u99 99) u108 108),Z6743,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,(R u121 Z3132 121),(R Z4324 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4414,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 (R u24 Z1007 24) 52),Z5382,(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R u37 Z2285 37),(R Z6792 u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3194⟩,⟨⟨Z300,Z4696,Z300,Z300⟩,⟨(R u91 Z1381 91),(R Z5710 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2442 44),Z7161,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3441⟩,⟨⟨(R Z643 u5 5),(R (R (R Z4801 u8 8) u22 22) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1540,Z5968,Z1540,Z1540⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7488 u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3745⟩,⟨⟨Z789,(R (R Z4901 u8 8) u72 72),Z789,Z789⟩,⟨(R u37 Z1880 37),Z6378,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2934 121),Z4050⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4524,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R Z5420 u22 22),(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨Z2348,Z6846,Z2348,Z2348⟩,Z3257⟩,⟨⟨(R u65 Z450 65),(R (R Z4735 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1400 27),(R Z5765 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2529 121),Z7318,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3517⟩,⟨⟨(R u6 Z686 6),(R (R Z4823 u8 8) u72 72),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u27 Z1559 27),Z6022,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2783,(R Z7560 u128 128),Z2783,Z2783⟩,Z3816⟩,⟨⟨Z819,(R Z5088 u22 22),Z819,Z819⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z6560,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,(R u57 Z2955 57),Z4154⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R Z4572 u36 36),(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5458 u22 22),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2376 u102 102),Z7062,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3275⟩,⟨⟨(R u74 Z509 74),(R (R Z4759 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1470,Z5800,Z1470,Z1470⟩,⟨Z2587,(R Z7387 u128 128),Z2587,Z2587⟩,Z3589⟩,⟨⟨Z725,(R (R Z4858 u8 8) u72 72),Z725,Z725⟩,⟨(R u24 Z1621 24),Z6130,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2829,(R Z7732 u128 128),Z2829,Z2829⟩,Z3875⟩,⟨⟨(R Z906 u22 22),Z5175,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u44 Z2129 44),Z6702,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 (R u91 Z3041 91) 121),Z4272⟩⟩,⟨⟨⟨Z177,Z4640,Z177,Z177⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5505 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2414,Z7092,Z2414,Z2414⟩,Z3352⟩,⟨⟨(R u44 Z572 44),(R (R Z4783 u8 8) u72 72),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1516,Z5850,Z1516,Z1516⟩,⟨(R u52 Z2651 52),Z7442,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3644⟩,⟨⟨Z764,(R (R Z4880 u8 8) u72 72),Z764,Z764⟩,⟨Z1712,Z6282,Z1712,Z1712⟩,⟨(R u52 Z2860 52),(R Z7842 u128 128),(R u52 Z2860 52),(R u52 Z2860 52)⟩,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),(R Z5324 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z2224 44),Z6764,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z3142 121),(R Z4334 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4456,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1036 u88 88),Z5400,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z2310 101),Z6803,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3204⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4710,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1385 91),Z5733,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2451,(R Z7166 u128 128),Z2451,Z2451⟩,Z3449⟩,⟨⟨Z666,(R (R (R Z4805 u8 8) u22 22) u72 72),Z666,Z666⟩,⟨Z1544,Z5974,Z1544,Z1544⟩,⟨(R u101 Z2734 101),(R Z7521 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3750⟩,⟨⟨(R Z799 u8 8),Z5021,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1899 101),Z6510,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2938 121),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4536,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z5426 u22 22),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R Z2354 u38 38),Z6872,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u74 Z491 74),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1422 91),(R Z5776 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u52 Z2542 52),Z7348,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3545⟩,⟨⟨(R u74 Z698 74),(R (R Z4834 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1580 91),(R Z6026 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2790,Z7694,Z2790,Z2790⟩,Z3823⟩,⟨⟨(R Z827 u72 72),(R Z5098 u22 22),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),(R Z6568 u128 128),(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,(R u121 Z2976 121),Z4180⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4584 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1208 24),(R Z5463 u22 22),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2381 u102 102),(R Z7067 u128 128),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3280⟩,⟨⟨(R u27 Z522 27),(R (R Z4765 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1495 u85 85),Z5820,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2591 u116 116),Z7395,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3604⟩,⟨⟨Z739,(R (R (R Z4863 u8 8) u36 36) u72 72),Z739,Z739⟩,⟨Z1629,Z6148,Z1629,Z1629⟩,⟨Z2836,(R Z7758 u128 128),Z2836,Z2836⟩,Z3887⟩,⟨⟨Z920,Z5180,Z920,Z920⟩,⟨Z2160,(R Z6710 u128 128),Z2160,Z2160⟩,(R (R Z3100 u116 116) u128 128),Z4298⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4660,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1329,Z5539,Z1329,Z1329⟩,⟨Z2421,Z7122,Z2421,Z2421⟩,Z3372⟩,⟨⟨(R u74 Z592 74),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1525 u22 22),Z5857,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u52 Z2658 52),Z7450,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3651⟩,⟨⟨Z771,(R (R Z4885 u8 8) u72 72),Z771,Z771⟩,⟨(R (R Z1737 u33 33) u38 38),Z6310,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u24 Z2868 24),(R Z7852 u128 128),(R u24 Z2868 24),(R u24 Z2868 24)⟩,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),Z5334,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u44 Z2230 44),Z6773,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z3150 121),(R Z4352 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4366 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z980 91),(R Z5363 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z2242 44),Z6779,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3173⟩,⟨⟨(R Z193 u72 72),Z4670,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u74 Z1350 74),Z5591,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2433 u103 103),Z7131,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3380⟩,⟨⟨Z608,(R (R Z4794 u8 8) u72 72),Z608,Z608⟩,⟨Z1531,Z5870,Z1531,Z1531⟩,⟨(R u52 (R Z2670 u36 36) 52),Z7477,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3668⟩,⟨⟨Z776,(R (R Z4890 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1763 u102 102),Z6330,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u104 Z2888 104),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5405,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z2320 101),Z6834,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z352 u103 103),Z4722,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1391 91),Z5744,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u104 Z2476 104),Z7296,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3469⟩,⟨⟨(R u6 Z673 6),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1549,Z6006,Z1549,Z1549⟩,⟨(R Z2774 u38 38),(R Z7530 u128 128),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3763⟩,⟨⟨Z806,Z5039,Z806,Z806⟩,⟨(R u37 (R u35 Z1969 35) 37),Z6524,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,(R u121 Z2943 121),Z4108⟩⟩,⟨⟨⟨Z88,Z4546,Z88,Z88⟩,⟨(R u24 Z1155 24),(R Z5432 u22 22),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2361,Z6881,Z2361,Z2361⟩,Z3268⟩,⟨⟨(R u74 Z499 74),(R (R Z4748 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1427 91),(R Z5785 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2560,Z7357,Z2560,Z2560⟩,Z3563⟩,⟨⟨Z707,(R (R Z4847 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1591 91),Z6110,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2802 u102 102),Z7721,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3837⟩,⟨⟨(R u65 Z859 65),Z5131,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u121 Z2100 121),(R Z6672 u128 128),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2981 121),Z4226⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4608,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),(R Z5486 u22 22),(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨Z2401,Z7077,Z2401,Z2401⟩,Z3285⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1501,Z5840,Z1501,Z1501⟩,⟨(R (R Z2641 u99 99) u116 116),Z7406,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3632⟩,⟨⟨Z754,(R (R Z4869 u8 8) u72 72),Z754,Z754⟩,⟨(R Z1655 u128 128),Z6164,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2850,(R Z7767 u128 128),Z2850,Z2850⟩,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z927,Z5192,Z927,Z927⟩,⟨Z2170,Z6737,Z2170,Z2170⟩,(R u57 Z3106 57),(R Z4314 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4408,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1001 24),(R Z5377 u36 36),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2276,Z6788,Z2276,Z2276⟩,Z3181⟩,⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),Z4684,(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1378 91),Z5659,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2438,(R Z7136 u128 128),Z2438,Z2438⟩,Z3386⟩,⟨⟨(R Z639 u5 5),(R (R Z4798 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1537,Z5965,Z1537,Z1537⟩,⟨(R u37 Z2703 37),(R Z7482 u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3729⟩,⟨⟨Z783,(R (R Z4898 u8 8) u72 72),Z783,Z783⟩,⟨(R u104 Z1857 104),(R Z6346 u128 128),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 Z2931 121),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4512,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5415,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2341,Z6842,Z2341,Z2341⟩,Z3233⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4730,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1397 27),Z5750,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2516 121),Z7305,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3491⟩,⟨⟨(R u6 Z680 6),(R (R Z4819 u8 8) u72 72),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1553,Z6018,Z1553,Z1553⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7556 u128 128),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3811⟩,⟨⟨Z813,Z5082,Z813,Z813⟩,⟨(R u37 Z1973 37),Z6550,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2950 57),Z4148⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R Z4556 u36 36),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1194,(R Z5450 u22 22),Z1194,Z1194⟩,⟨Z2368,Z7054,Z2368,Z2368⟩,Z3272⟩,⟨⟨(R u74 Z506 74),(R (R Z4754 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1446,Z5789,Z1446,Z1446⟩,⟨Z2584,Z7383,Z2584,Z2584⟩,Z3574⟩,⟨⟨(R u74 Z716 74),(R (R Z4855 u8 8) u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1598 91),Z6115,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2806,(R Z7726 u128 128),Z2806,Z2806⟩,Z3866⟩,⟨⟨Z883,Z5157,Z883,Z883⟩,⟨Z2117,Z6684,Z2117,Z2117⟩,(R u121 (R u91 Z3029 91) 121),Z4252⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4624,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5497 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2407,Z7085,Z2407,Z2407⟩,Z3326⟩,⟨⟨(R u91 Z555 91),(R (R Z4780 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1510,Z5846,Z1510,Z1510⟩,⟨(R Z2646 u99 99),Z7438,(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3639⟩,⟨⟨Z760,(R (R Z4875 u8 8) u72 72),Z760,Z760⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6252,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2857 u103 103),(R Z7836 u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩,(R (R (R Z3992 u8 8) u22 22) u72 72)⟩,⟨⟨Z933,(R Z5320 u22 22),Z933,Z933⟩,⟨(R Z2219 u108 108),Z6745,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3136 121),(R Z4326 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4416,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 (R u24 Z1008 24) 52),Z5383,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u37 Z2291 37),Z6796,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3201⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4700,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1382 91),(R Z5713 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2445,(R Z7162 u128 128),Z2445,Z2445⟩,Z3443⟩,⟨⟨Z647,(R (R (R Z4802 u8 8) u22 22) u72 72),Z647,Z647⟩,⟨Z1541,Z5970,Z1541,Z1541⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7512,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3746⟩,⟨⟨Z793,(R (R Z4902 u8 8) u72 72),Z793,Z793⟩,⟨(R u37 Z1885 37),Z6390,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2935 121),Z4054⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4526,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R Z5421 u22 22) u36 36),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R Z2350 u38 38),(R Z6847 u128 128),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u74 Z486 74),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1401 27),(R Z5771 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2532 121),(R Z7319 u128 128),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3519⟩,⟨⟨Z687,(R (R Z4825 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1565 27),Z6023,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2784,(R Z7566 u128 128),Z2784,Z2784⟩,Z3817⟩,⟨⟨Z822,(R Z5090 u22 22),Z822,Z822⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z6562,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z2973 121),Z4158⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4576 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5460 u22 22),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2377 u102 102),Z7063,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3276⟩,⟨⟨(R u74 Z510 74),(R (R Z4760 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1476,Z5817,Z1476,Z1476⟩,⟨(R Z2588 u116 116),Z7389,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3595⟩,⟨⟨Z726,(R (R (R Z4859 u8 8) u36 36) u72 72),Z726,Z726⟩,⟨Z1622,Z6131,Z1622,Z1622⟩,⟨Z2830,Z7754,Z2830,Z2830⟩,Z3881⟩,⟨⟨Z910,Z5176,Z910,Z910⟩,⟨Z2148,Z6704,Z2148,Z2148⟩,Z3052,(R Z4276 u36 36)⟩⟩,⟨⟨⟨Z181,Z4646,Z181,Z181⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5507 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2415,Z7093,Z2415,Z2415⟩,Z3353⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1519,Z5851,Z1519,Z1519⟩,⟨(R u52 Z2652 52),(R Z7443 u128 128),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3645⟩,⟨⟨Z765,(R (R Z4882 u8 8) u72 72),Z765,Z765⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z6290 u128 128),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u24 Z2863 24),Z7846,(R u24 Z2863 24),(R u24 Z2863 24)⟩,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),(R Z5325 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z2226 44),Z6765,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z3143 121),(R Z4342 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5401,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z2311 101),Z6804,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3205 u128 128)⟩,⟨⟨Z343,Z4712,Z343,Z343⟩,⟨(R u91 Z1387 91),Z5734,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2454 44),Z7170,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3451⟩,⟨⟨Z668,(R (R (R Z4806 u8 8) u22 22) u72 72),Z668,Z668⟩,⟨Z1545,Z5975,Z1545,Z1545⟩,⟨(R u101 Z2738 101),Z7525,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3752⟩,⟨⟨(R Z801 u8 8),Z5022,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1901 101),Z6512,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2939 121),Z4086⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4538,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z5427 u22 22),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R Z2355 u38 38),(R Z6873 u128 128),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3263⟩,⟨⟨(R u74 Z495 74),(R (R Z4742 u8 8) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1423 91),(R Z5779 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u52 Z2552 52),Z7350,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3546⟩,⟨⟨Z700,(R (R Z4838 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1584 91),(R Z6027 u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2792,Z7695,Z2792,Z2792⟩,Z3824⟩,⟨⟨(R Z829 u72 72),Z5103,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u57 Z2067 57),Z6656,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2977 121),Z4184⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4588 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1210 24),(R (R Z5465 u22 22) u36 36),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2382,Z7068,Z2382,Z2382⟩,Z3281⟩,⟨⟨(R u27 Z531 27),(R (R Z4766 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1496,Z5821,Z1496,Z1496⟩,⟨Z2592,(R Z7396 u128 128),Z2592,Z2592⟩,Z3613⟩,⟨⟨Z749,(R (R (R Z4865 u8 8) u36 36) u72 72),Z749,Z749⟩,⟨Z1635,Z6152,Z1635,Z1635⟩,⟨Z2837,Z7760,Z2837,Z2837⟩,Z3891⟩,⟨⟨Z921,Z5187,Z921,Z921⟩,⟨(R u74 Z2161 74),(R Z6712 u128 128),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R (R Z3101 u108 108) u128 128),Z4300⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4662,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1330 u10 10),(R Z5545 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2424,Z7123,Z2424,Z2424⟩,Z3373⟩,⟨⟨(R u74 Z593 74),(R (R Z4790 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1526 u22 22),Z5858,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u52 Z2660 52),Z7451,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3661⟩,⟨⟨Z772,(R (R Z4886 u8 8) u72 72),Z772,Z772⟩,⟨Z1752,Z6311,Z1752,Z1752⟩,(R u52 Z2870 52),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z5335,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z2233 44),Z6774,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3158,(R Z4356 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26106 ok26106)
