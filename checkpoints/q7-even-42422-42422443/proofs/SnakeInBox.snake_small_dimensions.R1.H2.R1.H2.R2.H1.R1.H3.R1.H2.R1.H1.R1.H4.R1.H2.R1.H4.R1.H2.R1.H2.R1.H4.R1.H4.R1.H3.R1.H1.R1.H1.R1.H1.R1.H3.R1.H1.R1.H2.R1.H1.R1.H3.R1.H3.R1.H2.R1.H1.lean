import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s39752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 8560280132286187012132) (lf 57349)) (node (lf 103915728511117) (lf 11544100904) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107619411) (lf 1008922876307046484) (lf 6107619411) (lf 6107619411)) (node (lf 130307833233580) (lf 96766150443016) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 147336437276676) (lf 3195229) (lf 8781713137456840015942) (lf 147336437276676)) (node (lf 466983) (lf 14362214486) (lf 466983) (lf 466983)) (node (lf 14832853147) (lf 1144050658216755320) (lf 14832853147) (lf 14832853147)) (node (lf 2007157) (lf 103363488743436) (lf 2007157) (lf 2007157))) (node (node (lf 4093878299) (lf 3473791) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977629) (lf 9298113859841822457880) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329681) (lf 999897532962947084) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889361469) (lf 9445804899425009385484) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 125906229436549) (lf 123158725681248) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118384) (lf 9150611967044938924060) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407277777063) (lf 1112519961656279088) (lf 131407277777063) (lf 131407277777063)) (node (lf 70926889394241) (lf 130857722298476) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597603) (lf 3359031) (lf 8191246178216592326704) (lf 1597603)) (node (lf 7449485359) (lf 12886310976) (lf 7449485359) (lf 7449485359)) (node (lf 134155184283858) (lf 837768494254080052) (lf 134155184283858) (lf 134155184283858)) (node (lf 139654017663206) (lf 8707556831907562078216) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14161207443) (lf 3359079) (lf 9445804936808404729936) (lf 14161207443)) (node (lf 2023575) (lf 139654889193596) (lf 2023575) (lf 2023575)) (node (lf 139103322218715) (lf 1117018059967430756) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549845) (lf 8707556834106585333772) (lf 16980549845) (lf 16980549845))) (node (node (lf 990895282651873420) (lf 15436636262) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472885) (lf 1134990677303492632) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345474257) (lf 11811577904) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224719037) (lf 120957285662756) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11745419399) (lf 1135032463510175844) (lf 11745419399) (lf 11745419399)) (node (lf 1468220762757849094) (lf 8412553059507934543912) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 66528037642341) (lf 1062958375723958342) (lf 66528037642341) (lf 66528037642341)) (node (lf 1157564759124410592) (lf 8560081968405024210970) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 8707908134668730171440) (lf 4764803079)) (node (lf 1369155863667154990) (lf 13423247412) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1108007568553951382) (lf 1117002671636545600) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 62129722695761) (lf 8560136001704948105224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677910025) (lf 3309935) (lf 9445804944504986124382) (lf 1677910025)) (node (lf 16711622837) (lf 8264952076524132401176) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451415) (lf 806234502379896840) (lf 69825364451415) (lf 69825364451415)) (node (lf 113643749955258445950943288) (lf 8781442889593360089100) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6510092313) (lf 107213927809064) (lf 6510092313) (lf 6510092313)) (node (lf 4362592287) (lf 864785696924631068) (lf 4362592287) (lf 4362592287)) (node (lf 7047258211) (lf 15838576691) (lf 7047258211) (lf 7047258211)) (node (lf 70927023726687) (lf 114361826410556) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 89464347826477860678582280) (lf 98966247473176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044949476249747592) (lf 8265105207707556298792) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020816129425576) (lf 1044956071842349148) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326217) (lf 8191345245313766752282) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061028098481635332) (lf 3293515) (lf 8560226107782356140102) (lf 9740061028098481635332)) (node (lf 1532083) (lf 136352327729216) (lf 1532083) (lf 1532083)) (node (lf 1549304248956272664) (lf 9298276011418640646208) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2023669) (lf 8560280116893024223240) (lf 2023669) (lf 2023669))) (node (node (lf 10404369013426501156891) (lf 3424633) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 138001528627387) (lf 864774698855563288) (lf 138001528627387) (lf 138001528627387)) (node (lf 122610245099679) (lf 1112473779751305228) (lf 122610245099679) (lf 122610245099679)) (node (lf 8255135803) (lf 8781587004781436207116) (lf 8255135803) (lf 8255135803))) (node (node (lf 10773348921001831055364) (lf 1035935128759353396) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1581121) (lf 837755300114546716) (lf 1581121) (lf 1581121)) (node (lf 134705812644005) (lf 1071955127940530202) (lf 134705812644005) (lf 134705812644005)) (node (lf 2105473) (lf 127557308317776) (lf 2105473) (lf 2105473))) (node (node (lf 128104984289417) (lf 102265050841116) (lf 128104984289417) (lf 128104984289417)) (node (lf 1712209) (lf 864793394579767354) (lf 1712209) (lf 1712209)) (node (lf 16040943843) (lf 1153052358504087662) (lf 16040943843) (lf 16040943843)) (node (lf 3244321) (lf 7305757420083579682852) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286727) (lf 3440943) (lf 8560289139485441769508) (lf 286727)) (node (lf 130304812884133) (lf 105564391079976) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 1135032461966671972) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 120955406614536) (lf 1957999) (lf 1957999))) (node (node (lf 11543879812) (lf 3342685) (lf 8560280156475442823248) (lf 11543879812)) (node (lf 1564857) (lf 15033303136) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 1135023662652325972) (lf 14698569883) (lf 14698569883)) (node (lf 8121131061) (lf 122055186694156) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569883) (lf 13087522846) (lf 51131384569883) (lf 51131384569883)) (node (lf 11658900736126696767516) (lf 9150548914451132366872) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8657838173) (lf 1044933529236733964) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792889672658419772) (lf 108861986488346) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8412526037914533249156) (lf 963886881576763476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231119024) (lf 1144000075715706908) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9076870068535266394310) (lf 1112497972228702268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 70926084087873) (lf 6936714446720102334490) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 8191291214212866113584) (lf 2483101701)) (node (lf 12819243183) (lf 15033794656) (lf 12819243183) (lf 12819243183)) (node (lf 134155184283858) (lf 1135006070466281524) (lf 134155184283858) (lf 134155184283858)) (node (lf 1144045712696983726) (lf 7674584199774221926408) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5838725143) (lf 3309929) (lf 9445732885811436437596) (lf 5838725143)) (node (lf 3825639465) (lf 8264898033328603856920) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928797) (lf 1135043453861691504) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443416757) (lf 7674584201973245181964) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080595991) (lf 17047249022) (lf 2080595991) (lf 2080595991)) (node (lf 103915996946589) (lf 9372080980121890029592) (lf 103915996946589) (lf 103915996946589)) (node (lf 1153045214564942032) (lf 12617932860) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139104664527069) (lf 130852890460196) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1384489) (lf 1135033563021803622) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789314) (lf 8412580081105698816040) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282196226605860044900) (lf 1071965570952183878) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 1157563659344150720) (lf 8781496940485470027802) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 8191246184813662093372) (lf 10134560903)) (node (lf 106114751783081) (lf 105565599039546) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510272597) (lf 954868681635692608) (lf 6510272597) (lf 6510272597)) (node (lf 62129722499121) (lf 8117459179931387346952) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 204809) (lf 3457393) (lf 9445804952201567518828) (lf 204809)) (node (lf 12416524441) (lf 9150395792063801491480) (lf 12416524441) (lf 12416524441)) (node (lf 69825364353055) (lf 936847137911209992) (lf 69825364353055) (lf 69825364353055)) (node (lf 1153058410315284712) (lf 8781496932788888633356) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1297089473536049180) (lf 107213658914856) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8523341871) (lf 1116987276057837596) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 15972810803) (lf 59930430971941) (lf 59930430971941)) (node (lf 115457138711701987074490430) (lf 129754989428796) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128104447402149) (lf 116558433779736) (lf 128104447402149) (lf 128104447402149)) (node (lf 876635) (lf 8486529186987256873000) (lf 876635) (lf 876635)) (node (lf 1117020815994978472) (lf 1153042462899437660) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3260685) (lf 8707863086577828479002) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110512261111941) (lf 3244369) (lf 8191345269503022563398) (lf 110512261111941)) (node (lf 33538930286629) (lf 15302459492) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241869907) (lf 1117009269243183188) (lf 6241869907) (lf 6241869907)) (node (lf 2007219) (lf 8707863076682223829000) (lf 2007219) (lf 2007219))) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004373065261234) (lf 954873082366558232) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1008928926708973726) (lf 792710508217499660) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16980598971) (lf 8707854071681992327180) (lf 16980598971) (lf 16980598971))) (node (node (lf 99517413499043) (lf 1144021519816441908) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862567473) (lf 9150449837458353291292) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099005867797004452) (lf 1112497970618089508) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70927023841345) (lf 122060555403356) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8560081976655523119240) (lf 117658213859356) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 184725470322766) (lf 109964049088576) (lf 184725470322766) (lf 184725470322766)) (node (lf 62129722712165) (lf 6493884492663606050824) (lf 62129722712165) (lf 62129722712165)) (node (lf 3195173) (lf 8117459195324550135844) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 8707908128071660404772) (lf 1204357)) (node (lf 1062952877965025444) (lf 125355600674856) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8043744303020015894674) (lf 900825490267832366) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361578709332567834702) (lf 130851011411976) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1294470) (lf 3277151) (lf 8707863116264642429008) (lf 1294470)) (node (lf 1564851) (lf 15301738596) (lf 1564851) (lf 1564851)) (node (lf 68725718605909) (lf 1117015860944175200) (lf 68725718605909) (lf 68725718605909)) (node (lf 7852564565) (lf 140746884644876) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569869) (lf 13087703092) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187741) (lf 9298167903037351002136) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838173) (lf 1071933684510515212) (lf 8657838173) (lf 8657838173)) (node (lf 141304224768237) (lf 127553684439066) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6912548903) (lf 1035945575126450262) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 864785697729937448) (lf 1859779) (lf 1859779)) (node (lf 9076870067985174806694) (lf 936857586157355078) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304359002305) (lf 8191093043734633545754) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 303109) (lf 3195197) (lf 8191345257408394657840) (lf 303109)) (node (lf 1071961176731410598) (lf 16912842876) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376054855) (lf 9150449853951027707962) (lf 6376054855) (lf 6376054855)) (node (lf 62129856946225) (lf 8781388844198808289288) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893319) (lf 3260781) (lf 8781713149551467921500) (lf 10268893319)) (node (lf 4362543129) (lf 954857689203769368) (lf 4362543129) (lf 4362543129)) (node (lf 1008927827197329564) (lf 806221308240166920) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 974951) (lf 8707601870102859120652) (lf 974951) (lf 974951))) (node (node (lf 14966579355) (lf 1026927927625547800) (lf 14966579355) (lf 14966579355)) (node (lf 7084401006900703232156) (lf 900812294920142876) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7181492323) (lf 13960110160) (lf 7181492323) (lf 7181492323)) (node (lf 9445872513900345131228) (lf 114361021104176) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57727649128485) (lf 139651063988336) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 1035937876733116456) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 999913478498795600) (lf 136904835915977) (lf 136904835915977)) (node (lf 3350935) (lf 8560181047596826542106) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3211591) (lf 8560280145480326545468) (lf 1368199)) (node (lf 105564995961004) (lf 138550948364346) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510272537) (lf 1008911877164236864) (lf 6510272537) (lf 6510272537)) (node (lf 70926083956785) (lf 8781541966586139164680) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 101165338640520) (lf 3391859) (lf 101165338640520) (lf 101165338640520)) (node (lf 1531963) (lf 7822257240352062128152) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 1071955126732570632) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1153058410315186360) (lf 8560181039900245147660) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 303139) (lf 107214464712756) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 783712104586002460) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 17181335680) (lf 7315693605) (lf 7315693605)) (node (lf 140204578824415) (lf 120959567364166) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 101716705222821) (lf 126454038577176) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925339) (lf 9150620980841263448104) (lf 1925339) (lf 1925339)) (node (lf 7449960547) (lf 1071978769118249054) (lf 7449960547) (lf 7449960547)) (node (lf 3227927) (lf 9445795899922336022554) (lf 3227927) (lf 3227927)))) (node (node (node (lf 900812293645844612) (lf 3162451) (lf 9445723866517553774662) (lf 900812293645844612)) (node (lf 103916265447589) (lf 17047289982) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255168603) (lf 1117015866312949856) (lf 8255168603) (lf 8255168603)) (node (lf 2023603) (lf 8781695088973470040072) (lf 2023603) (lf 2023603))) (node (node (lf 120409073901723) (lf 3416479) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126004372998078618) (lf 1117002668952191000) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 891789700019830796) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 8707863078881247084556) (lf 16846250171) (lf 16846250171))) (node (node (lf 95119098552453) (lf 963877535526600768) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268288241712) (lf 1117002669220626460) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 61029942616135) (lf 999897534573559844) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023743073) (lf 140752253354076) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 163831125229602) (lf 136349911810076) (lf 163831125229602) (lf 163831125229602)) (node (lf 15034097864) (lf 1144019870012129344) (lf 15034097864) (lf 15034097864)) (node (lf 1639371844329750628) (lf 8117197971152999383048) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3375401) (lf 8781541981979301953572) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 9445795905419894161444) (lf 1335431)) (node (lf 8707709976289488437388) (lf 139649252048936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 761941) (lf 109962840637486) (lf 761941) (lf 761941)) (node (lf 110621361574202983892762670) (lf 7305604282303086018568) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1812127763) (lf 3514795) (lf 8781695128555888640080) (lf 1812127763)) (node (lf 1564823) (lf 16912449648) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 9372063005305799114848) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114405) (lf 7674539165976971395084) (lf 16712114405) (lf 16712114405))) (node (node (lf 121508719730829) (lf 14228676692) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399599773) (lf 9150611964845915668504) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838161) (lf 1153057303689166860) (lf 8657838161) (lf 8657838161)) (node (lf 139105067180221) (lf 96768029491236) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11342766215) (lf 1135030264486920288) (lf 11342766215) (lf 11342766215)) (node (lf 21744091140) (lf 94569275195432) (lf 21744091140) (lf 21744091140)) (node (lf 57731273498665) (lf 990900777659367494) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304224751841) (lf 7305703371390492999706) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 90169349832837) (lf 3375425) (lf 9445723854422925869104) (lf 90169349832837)) (node (lf 62126769446959) (lf 11677859886) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609976631447) (lf 954873085050912832) (lf 122609976631447) (lf 122609976631447)) (node (lf 70926084202577) (lf 8117360100739585015816) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10671546503) (lf 3211631) (lf 8781695136252470034526) (lf 10671546503)) (node (lf 8120639513) (lf 1116987275789402136) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 12013600776) (lf 1826911) (lf 1826911)) (node (lf 2023655) (lf 8117360102938608271372) (lf 2023655) (lf 2023655))) (node (node (lf 4362330141) (lf 954870333855924252) (lf 4362330141) (lf 4362330141)) (node (lf 9298010295745849426076) (lf 756690506821730332) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504007331) (lf 16577691740) (lf 15504007331) (lf 15504007331)) (node (lf 9335178535360133824700) (lf 129754184122416) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57727649128457) (lf 86871619387416) (lf 57727649128457) (lf 57727649128457)) (node (lf 127557309112518) (lf 7896161319033439420456) (lf 127557309112518) (lf 127557309112518)) (node (lf 136904835899561) (lf 1062963873282097232) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211529) (lf 8191291202118238208026) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3162443) (lf 9445777904215524180028) (lf 1122313)) (node (lf 483379) (lf 123158187999296) (lf 483379) (lf 483379)) (node (lf 8120868889) (lf 9150620994035402981440) (lf 8120868889) (lf 8120868889)) (node (lf 111225898279994892218925104) (lf 8560226073697495678984) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50029859676187) (lf 3539315) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341787) (lf 9150422813661565763608) (lf 4228341787) (lf 4228341787)) (node (lf 140202833862871) (lf 12013633548) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389615707) (lf 8117504218126684389388) (lf 8389615707) (lf 8389615707))) (node (node (lf 15235063971) (lf 107214061568046) (lf 15235063971) (lf 15235063971)) (node (lf 17114325179) (lf 9297969746852769595420) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425509) (lf 891811142845382682) (lf 128108474425509) (lf 128108474425509)) (node (lf 9445881521099734106302) (lf 130855172161606) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 128105521160357) (lf 139648178307096) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449747535) (lf 837768498280611892) (lf 7449747535) (lf 7449747535)) (node (lf 1007723) (lf 1112519965414375528) (lf 1007723) (lf 1007723)) (node (lf 3293467) (lf 8117360116132747804708) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1155085) (lf 3277145) (lf 9445732873716808532038) (lf 1155085)) (node (lf 9002857885867424759972) (lf 14227996756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825608357357961242) (lf 126457259884646) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1859795) (lf 9445804897225986129928) (lf 1859795) (lf 1859795))) (node (node (lf 981886983818403986) (lf 3359103) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723839311931) (lf 8412670144302153367576) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338141) (lf 936825696293617676) (lf 6510338141) (lf 6510338141)) (node (lf 70926889607277) (lf 8781695091172493295628) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 125905424130181) (lf 1116999922857476160) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115557171377) (lf 9150593952646429409308) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214755541699262988326) (lf 1112518861339328548) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926889590881) (lf 140752387571806) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1342130966965370914) (lf 117658348077086) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 15034097864) (lf 126457260376166) (lf 15034097864) (lf 15034097864)) (node (lf 130307900350637) (lf 8781280757807751200776) (lf 130307900350637) (lf 130307900350637)) (node (lf 3522857) (lf 8707800041680603316260) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 8707854084876131860516) (lf 155653)) (node (lf 130304812916909) (lf 95668786282536) (lf 130304812916909) (lf 130304812916909)) (node (lf 12470404365078758055954) (lf 1117009267364134996) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 138554371817644) (lf 103363220307976) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 95118293049477) (lf 3244381) (lf 9445795924111591833670) (lf 95118293049477)) (node (lf 516135) (lf 136353804124246) (lf 516135) (lf 516135)) (node (lf 14967070931) (lf 8265105231896812109908) (lf 14967070931) (lf 14967070931)) (node (lf 8389599349) (lf 108861046964236) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241361947) (lf 3211649) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311925) (lf 9371900836136794882072) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338129) (lf 999876091076919308) (lf 6510338129) (lf 6510338129)) (node (lf 68727329366109) (lf 90170288537626) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6641602578041397330052) (lf 13423370352) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602264933595545776) (lf 1035913683719208988) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108608413863) (lf 1153019922709741616) (lf 128108608413863) (lf 128108608413863)) (node (lf 70926621089889) (lf 140753327095916) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 873787397950718084) (lf 3408183) (lf 8560181059691454447664) (lf 873787397950718084)) (node (lf 11142328850567662002214) (lf 1638572) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14765695186) (lf 864790092018352180) (lf 14765695186) (lf 14765695186)) (node (lf 131407344877742) (lf 8781343808202534502408) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161240211) (lf 3408231) (lf 8560289170271767347292) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 7084252369413516525592) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890977949) (lf 1135032458745348196) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980549813) (lf 8781343810401557757964) (lf 16980549813) (lf 16980549813))) (node (node (lf 990895282651873420) (lf 1597552) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557073053) (lf 1143997876692451352) (lf 106115557073053) (lf 106115557073053)) (node (lf 1153045214564942032) (lf 12013928496) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224653533) (lf 122056797306916) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15503581351) (lf 1144039662764933220) (lf 15503581351) (lf 15503581351)) (node (lf 1468229558850871302) (lf 900825489865179176) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 62129454227497) (lf 1112518863621029958) (lf 62129454227497) (lf 62129454227497)) (node (lf 1157564759124410560) (lf 8707655920994969059354) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 8781695110963702595632) (lf 4764917767)) (node (lf 1369155863667154984) (lf 123157382692916) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1108003719927611542) (lf 1144024269400817728) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 62129722695729) (lf 8781496930589865377800) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 204823) (lf 3342703) (lf 8781713156148537688168) (lf 204823)) (node (lf 12953526441) (lf 8412526029114077249560) (lf 12953526441) (lf 12953526441)) (node (lf 69825364451359) (lf 846775145363636232) (lf 69825364451359) (lf 69825364451359)) (node (lf 141303956283625) (lf 7305757406889440149516) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1297071879068287000) (lf 878307491728326696) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8523358271) (lf 1008900885000749084) (lf 8523358271) (lf 8523358271)) (node (lf 7315693667) (lf 15839158380) (lf 7315693667) (lf 7315693667)) (node (lf 70927023726655) (lf 120958896275516) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 89464347826477860678565896) (lf 102264782405656) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127557309112456) (lf 8412679160297501147176) (lf 127557309112456) (lf 127557309112456)) (node (lf 1049465172316979368) (lf 1112516666074136668) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178765) (lf 8560280126788628873242) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188972293469052934) (lf 3342667) (lf 8707800060372300988486) (lf 1188972293469052934)) (node (lf 1466531) (lf 138551351017536) (lf 1466531) (lf 1466531)) (node (lf 1549304248956256280) (lf 963886881912307796) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2056437) (lf 8707854069482969071624) (lf 2056437) (lf 2056437))) (node (node (lf 10404369013426366930962) (lf 3449251) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 138001394393243) (lf 9150449835259330035736) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612319) (lf 806234502648332300) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114833147) (lf 9445669791436188024844) (lf 17114833147) (lf 17114833147))) (node (node (lf 10773348927598900822020) (lf 107214464221236) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592317) (lf 9297996768450533867548) (lf 4362592317) (lf 4362592317)) (node (lf 134706081079461) (lf 806241101328810020) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023841401) (lf 129756331606096) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 128105521160329) (lf 105563585773596) (lf 128105521160329) (lf 128105521160329)) (node (lf 62128917192783) (lf 109963646435386) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846282987) (lf 76974940848136) (lf 16846282987) (lf 16846282987)) (node (lf 3277089) (lf 8117414159328276348964) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3457327) (lf 8707863092075386617892) (lf 286739)) (node (lf 130303739076749) (lf 13423149096) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698602707) (lf 1144039661221429348) (lf 14698602707) (lf 14698602707)) (node (lf 69826572574823) (lf 122054918258696) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11544002701) (lf 3162463) (lf 8707854109065387671632) (lf 11544002701)) (node (lf 1515687) (lf 136354475212896) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 1144030862041284692) (lf 16846119067) (lf 16846119067)) (node (lf 8389566565) (lf 127552744914956) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093878285) (lf 13087604776) (lf 4093878285) (lf 4093878285)) (node (lf 11658900736126696718364) (lf 9371909843336049639448) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 794717) (lf 1044912087350706188) (lf 794717) (lf 794717)) (node (lf 114852675792889672658288700) (lf 114359544709146) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8412526040113556504708) (lf 116561319690324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620096901296) (lf 9298275991627431346204) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9076870068535266394278) (lf 990895284127760444) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 116061638510497148122693696) (lf 7305649328194964455450) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 73733) (lf 3391803) (lf 8560226095687728234544) (lf 73733)) (node (lf 16040468655) (lf 15302230116) (lf 16040468655) (lf 16040468655)) (node (lf 16376365269) (lf 1144013269855240244) (lf 16376365269) (lf 16376365269)) (node (lf 62129856946281) (lf 8117306057544056471560) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84023517438318590189256710) (lf 3178861) (lf 8707908158857985982556) (lf 84023517438318590189256710)) (node (lf 3825639449) (lf 810742501127651352) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218653) (lf 1144050653250650224) (lf 139103322218653) (lf 139103322218653)) (node (lf 9298276040562678857908) (lf 8117306059743079727116) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6375596059) (lf 878307490654584856) (lf 6375596059) (lf 6375596059)) (node (lf 139100905971885) (lf 774711505353768988) (lf 139100905971885) (lf 139100905971885)) (node (lf 140752589668560) (lf 16577429564) (lf 140752589668560) (lf 140752589668560)) (node (lf 139104664527037) (lf 140748495257636) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 22542605918217) (lf 1144040762276560998) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 9150449844055423057960) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282160193960349040680) (lf 1112519963132674118) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162371) (lf 7674737332057157451802) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 8560181066288524214332) (lf 11208302727)) (node (lf 106114751766697) (lf 123157785346106) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120885333) (lf 9298113881832055013440) (lf 8120885333) (lf 8120885333)) (node (lf 70926084153425) (lf 8191246156226359771144) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 466969) (lf 3482023) (lf 466969) (lf 466969)) (node (lf 16711622825) (lf 9297969744653746339864) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 990890333439754248) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445854497302812360888) (lf 7674737324360576057356) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1297089473536049176) (lf 1116999921246863400) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8523341855) (lf 1135001674567352348) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 15973376110) (lf 7852597349) (lf 7852597349)) (node (lf 141304358985967) (lf 130854501072956) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 97318121824393) (lf 117657945423896) (lf 97318121824393) (lf 97318121824393)) (node (lf 181426532859982) (lf 1026913081534218280) (lf 181426532859982) (lf 181426532859982)) (node (lf 1925227) (lf 1153057309057876060) (lf 1925227) (lf 1925227)) (node (lf 3293453) (lf 8781650062872800903194) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261243017) (lf 3260753) (lf 8560280150977884684358) (lf 110512261243017)) (node (lf 93091568025198314593337380) (lf 1638512) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8255152219) (lf 1008923977697722454) (lf 8255152219) (lf 8255152219)) (node (lf 2056439) (lf 8781650052977196253192) (lf 2056439) (lf 2056439))) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (node (lf 9224227824150620029082) (lf 963880281621315608) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144037465621479582) (lf 1112492471449255948) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 17114816747) (lf 8781641047976964751372) (lf 17114816747) (lf 17114816747))) (node (node (lf 125905692565667) (lf 878307492936286266) (lf 125905692565667) (lf 125905692565667)) (node (lf 8657575997) (lf 9298023790048298139676) (lf 8657575997) (lf 8657575997)) (node (lf 1099008066820260004) (lf 936847139790258212) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70927023808625) (lf 127558113624156) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8560118005452542083208) (lf 123155772080156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1513271053890756686) (lf 1026926279700283456) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 68726792478821) (lf 6936606350433440595976) (lf 68726792478821) (lf 68726792478821)) (node (lf 3227941) (lf 8191246171619522560036) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 8781695104366632828964) (lf 1335429)) (node (lf 1062946280693858444) (lf 11275206696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 864786793483468846) (lf 1744981) (lf 1744981)) (node (lf 110620845065368920025317422) (lf 140746616209416) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1425542) (lf 3293535) (lf 8781650092559614853200) (lf 1425542)) (node (lf 1466535) (lf 136354743648356) (lf 1466535) (lf 1466535)) (node (lf 68725718556701) (lf 1135030259722092640) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852564533) (lf 6493947545257412608012) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914386186381) (lf 13087752250) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472891) (lf 9371954879332323426328) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838161) (lf 1071933685114978316) (lf 8657838161) (lf 8657838161)) (node (lf 141304224768221) (lf 129752707727386) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6912598055) (lf 117660831318102) (lf 6912598055) (lf 6912598055)) (node (lf 6778691589) (lf 109962706878504) (lf 6778691589) (lf 6778691589)) (node (lf 1908841) (lf 1112503470458011718) (lf 1908841) (lf 1908841)) (node (lf 141304358969569) (lf 8560027925209495666714) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 9463472261) (lf 3277117) (lf 8560280138883256778800) (lf 9463472261)) (node (lf 1450033) (lf 98967723868206) (lf 1450033) (lf 1450033)) (node (lf 5839052823) (lf 9150593969139103825978) (lf 5839052823) (lf 5839052823)) (node (lf 70926084202601) (lf 9445471630853560107016) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14429659287) (lf 3309933) (lf 9445795936206219739228) (lf 14429659287)) (node (lf 8120705081) (lf 963864888458526744) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520860) (lf 630578722608611336) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974935) (lf 8781388846397831544844) (lf 974935) (lf 974935))) (node (node (lf 14966579351) (lf 1035935126880305176) (lf 14966579351) (lf 14966579351)) (node (lf 9298023808194401697964) (lf 8264898035527627112476) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023779) (lf 13959618640) (lf 15504023779) (lf 15504023779)) (node (lf 9445872513900345131196) (lf 120958090969136) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31338833158153) (lf 1135043458626453624) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614601) (lf 109962437984296) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915945) (lf 999913474472263760) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 8707755000186771390490) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3227975) (lf 8707854098070271393852) (lf 1630343)) (node (lf 105564995961000) (lf 13423345728) (lf 105564995961000) (lf 105564995961000)) (node (lf 8120885273) (lf 9150593972437638709312) (lf 8120885273) (lf 8120885273)) (node (lf 111225898279995991999184976) (lf 9445624753240890982408) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 101165338640520) (lf 3424627) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228358203) (lf 7896044216647034552344) (lf 4228358203) (lf 4228358203)) (node (lf 123710025195735) (lf 1153019920025387016) (lf 123710025195735) (lf 123710025195735)) (node (lf 2056315) (lf 8707754992490189996044) (lf 2056315) (lf 2056315))) (node (node (lf 319523) (lf 125357413204068) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 6862999529118679597084) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 17180917879) (lf 7852564517) (lf 7852564517)) (node (lf 140204578824383) (lf 122059079008326) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 97318121808009) (lf 10201464856) (lf 97318121808009) (lf 97318121808009)) (node (lf 15705260226) (lf 1116985074618597416) (lf 15705260226) (lf 15705260226)) (node (lf 8255299691) (lf 1112519964743286878) (lf 8255299691) (lf 8255299691)) (node (lf 3162395) (lf 9445804907121590779930) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7379454317793297612932) (lf 3490135) (lf 8560289158177139441734) (lf 7379454317793297612932)) (node (lf 134702859493557) (lf 117661971955796) (lf 134702859493557) (lf 134702859493557)) (node (lf 6376087579) (lf 1144037464077221984) (lf 6376087579) (lf 6376087579)) (node (lf 2056419) (lf 9445777875628221857800) (lf 2056419) (lf 2056419))) (node (node (lf 837756402579759250) (lf 3441021) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1548349) (lf 1135017067461705752) (lf 1548349) (lf 1548349)) (node (lf 6510338141) (lf 1112497969007476748) (lf 6510338141) (lf 6510338141)) (node (lf 16846119099) (lf 8781650055176219508748) (lf 16846119099) (lf 16846119099))) (node (node (lf 125905692598437) (lf 1026927930309902400) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421873) (lf 1135017067730141212) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808365639) (lf 1044925280483172388) (lf 61029808365639) (lf 61029808365639)) (node (lf 70927023743041) (lf 127558247841886) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 163834346455074) (lf 138548935098396) (lf 163834346455074) (lf 163834346455074)) (node (lf 15034097864) (lf 116561655726164) (lf 15034097864) (lf 15034097864)) (node (lf 1639378441600868458) (lf 8190984947447971807240) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3408169) (lf 9445624768634053771300) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 9445804912619148918820) (lf 1597575)) (node (lf 1433647) (lf 11678351406) (lf 1433647) (lf 1433647)) (node (lf 7852499029) (lf 9150593962542034059310) (lf 7852499029) (lf 7852499029)) (node (lf 131407411994799) (lf 7674539163777948139528) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5570256915) (lf 3375461) (lf 9445777915210640457808) (lf 5570256915)) (node (lf 2023615) (lf 17046683760) (lf 2023615) (lf 2023615)) (node (lf 12839492372788973043740) (lf 9372081019704308629600) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16712114389) (lf 8117261023746805940236) (lf 16712114389) (lf 16712114389))) (node (node (lf 103364630364300) (lf 14362894422) (lf 103364630364300) (lf 103364630364300)) (node (lf 139100906021037) (lf 1035911484695953432) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025212113) (lf 12013748250) (lf 123710025212113) (lf 123710025212113)) (node (lf 139105067049149) (lf 103365099356196) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15503532199) (lf 1035953271707844708) (lf 15503532199) (lf 15503532199)) (node (lf 178127595274244) (lf 1116987276863143976) (lf 178127595274244) (lf 178127595274244)) (node (lf 66528037642343) (lf 1112510067527876678) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304224751809) (lf 7674638252865355120666) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1105927) (lf 3408193) (lf 8560289146082511536176) (lf 1105927)) (node (lf 62126769446953) (lf 138550143057966) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211661586583) (lf 963880284305670208) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926084202545) (lf 7305757404690416893960) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14429708439) (lf 3244399) (lf 9445777922907221852254) (lf 14429708439)) (node (lf 12953526453) (lf 8264925054926368129048) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 9127780360) (lf 69825498701911) (lf 69825498701911)) (node (lf 2023639) (lf 8191147079233580695564) (lf 2023639) (lf 2023639))) (node (node (lf 4362330137) (lf 1116999920441557020) (lf 4362330137) (lf 4362330137)) (node (lf 9298023808193998979228) (lf 9150341751067296202780) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772442787) (lf 14899634270) (lf 15772442787) (lf 15772442787)) (node (lf 9445872510601273245884) (lf 130853695766576) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 89464347826477860678582308) (lf 92369177608216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 114362699792520) (lf 8265096200508301541416) (lf 114362699792520) (lf 114362699792520)) (node (lf 128108474212521) (lf 1112518864292118608) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227913) (lf 8707800036183045177370) (lf 3227913) (lf 3227913)))) (node (node (node (lf 22541666164743) (lf 3195211) (lf 9445795918614033694780) (lf 22541666164743)) (node (lf 417827) (lf 125357211287616) (lf 417827) (lf 417827)) (node (lf 8120967193) (lf 1116998268758130752) (lf 8120967193) (lf 8120967193)) (node (lf 1007733) (lf 8707800026287440527368) (lf 1007733) (lf 1007733))) (node (node (lf 50031738740763) (lf 3252619) (lf 50031738740763) (lf 50031738740763)) (node (lf 8254873627) (lf 9371783742546483036184) (lf 8254873627) (lf 8254873627)) (node (lf 123710025162911) (lf 9396215820) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389615675) (lf 8191291194421656813580) (lf 8389615675) (lf 8389615675))) (node (node (lf 1017911383462019235) (lf 878304193998700596) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819226783) (lf 7084387479601361141788) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681061) (lf 936847139119169562) (lf 130307497681061) (lf 130307497681061)) (node (lf 9445881521099733975230) (lf 140750776959046) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104447385737) (lf 92369446043676) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989319) (lf 864790096044884020) (lf 6375989319) (lf 6375989319)) (node (lf 16040960235) (lf 1153049059969204328) (lf 16040960235) (lf 16040960235)) (node (lf 3326235) (lf 8191147092427720228900) (lf 3326235) (lf 3326235)))) (node (node (node (lf 147336437276676) (lf 3440987) (lf 8707908146763358076998) (lf 147336437276676)) (node (lf 1098981675520925874) (lf 136353669906516) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967087323) (lf 1117019164847833190) (lf 14967087323) (lf 14967087323)) (node (lf 1859763) (lf 84671790792716) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952621714) (lf 3383707) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064504349) (lf 8486457120597125791768) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338129) (lf 990890333708189708) (lf 6510338129) (lf 6510338129)) (node (lf 68727732019261) (lf 9445777877827245113356) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 99517413499013) (lf 1135014321366990912) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728441) (lf 9298167905236374257692) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407277777123) (lf 1153019921904435236) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926889590849) (lf 129757942218856) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 103915728511141) (lf 123155906297886) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 13423181936) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639725) (lf 9445363544462503018504) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162411) (lf 8781587017975575740452) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 8781641061171104284708) (lf 286725)) (node (lf 130304007577741) (lf 98967321215016) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 1117010366875762774) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413930598572) (lf 108860778528776) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 94568470126724) (lf 3277149) (lf 9445804931310846591046) (lf 94568470126724)) (node (lf 93696104730989123072213014) (lf 139652339056726) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 9150548947436481200212) (lf 16846151899) (lf 16846151899)) (node (lf 8121131109) (lf 114358605185036) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025421) (lf 13087473688) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311901) (lf 8265105198911463276568) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838175) (lf 1112511163147206668) (lf 8657838175) (lf 8657838175)) (node (lf 68726792364093) (lf 96767358402586) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8412526040113757855906) (lf 138551888470140) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231151800) (lf 9150620974244193681436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407143526599) (lf 891816085010481203) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926621089857) (lf 140753461313646) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1089541) (lf 3424567) (lf 8707755012281399296048) (lf 1089541)) (node (lf 11879702695) (lf 14228488276) (lf 11879702695) (lf 11879702695)) (node (lf 134155184283858) (lf 8265096207105371308084) (lf 134155184283858) (lf 134155184283858)) (node (lf 139654017663150) (lf 6493992579054663139336) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 945853788618670227) (lf 3424615) (lf 8707863122861712195676) (lf 945853788618670227)) (node (lf 1515577) (lf 900805697581842456) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 1144039658134306916) (lf 139103053766813) (lf 139103053766813)) (node (lf 16443547861) (lf 6493992581253686394892) (lf 16443547861) (lf 16443547861))) (node (node (lf 120958896808076) (lf 16644595832) (lf 120958896808076) (lf 120958896808076)) (node (lf 139101174472877) (lf 9298275989428408090648) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709958095056) (lf 11812134960) (lf 123709958095056) (lf 123709958095056)) (node (lf 141304224653501) (lf 127554355527716) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15503515783) (lf 126456924340326) (lf 15503515783) (lf 15503515783)) (node (lf 1468229559387742214) (lf 7822284270745919422504) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 66527500738601) (lf 1071965570347876403) (lf 66527500738601) (lf 66527500738601)) (node (lf 1157564759124213952) (lf 8781442897289941483546) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 7674737350748855124028) (lf 4765048839)) (node (lf 97318524526761) (lf 12080513076) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553853078) (lf 8265096213702441074752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926084186193) (lf 9445579717244617195528) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1677910025) (lf 3375473) (lf 9445795942803289505896) (lf 1677910025)) (node (lf 12953526425) (lf 8486313005409049673752) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418639) (lf 891811141637423112) (lf 69825364418639) (lf 69825364418639)) (node (lf 136905641238713) (lf 8117414146134136815628) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1297089471254331416) (lf 1026927928699289640) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4228341807) (lf 1035922482765021212) (lf 4228341807) (lf 4228341807)) (node (lf 6778806309) (lf 15838666860) (lf 6778806309) (lf 6778806309)) (node (lf 115457138711704186634747966) (lf 122058407919676) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 97318121824421) (lf 105563317338136) (lf 97318121824421) (lf 97318121824421)) (node (lf 745551) (lf 9150548923247225389096) (lf 745551) (lf 745551)) (node (lf 9150634525732254580904) (lf 1112518865097424988) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195149) (lf 8707854079378573721626) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188972293469052932) (lf 3178833) (lf 8781587036667273412678) (lf 1188972293469052932)) (node (lf 1466515) (lf 139650862661696) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 1008922878186094676) (lf 1794139) (lf 1794139)) (node (lf 2007267) (lf 8781641045777941495816) (lf 2007267) (lf 2007267))) (node (node (lf 87421711769747) (lf 3473785) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001528610971) (lf 9298023787849274884120) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202699579551) (lf 1112479277309526028) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599019) (lf 8191345237617185357836) (lf 16980599019) (lf 16980599019))) (node (node (lf 95119098552483) (lf 1116999922052169780) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592305) (lf 8265006121918684200988) (lf 4362592305) (lf 4362592305)) (node (lf 1099008067021611234) (lf 846775147242684452) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023841393) (lf 130855843250256) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6789194545579406164104) (lf 13423050780) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1513271053890756686) (lf 1008908582655885370) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1126030764565946594) (lf 5682227753418909384712) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3293473) (lf 8781496945983028166692) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1161947396767268868) (lf 3178801) (lf 8781650068370359042084) (lf 1161947396767268868)) (node (lf 130304812884109) (lf 116559507521576) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 138550008840304) (lf 14430134419) (lf 14430134419)) (node (lf 62129856897071) (lf 127552476479496) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 94568470126724) (lf 3211615) (lf 8781641085360360095824) (lf 94568470126724)) (node (lf 1515671) (lf 138553498501216) (lf 1515671) (lf 1515671)) (node (lf 9224371956933029675162) (lf 9372081013107238862932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566549) (lf 129751768203276) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241361933) (lf 1597612) (lf 6241361933) (lf 6241361933)) (node (lf 106115557187765) (lf 1008889886931681304) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010313297) (lf 1112516660705427468) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852675792889672121417788) (lf 120956614574106) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8412526040113757855876) (lf 1135023667417153620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630403) (lf 8264898036627138740254) (lf 1630403) (lf 1630403)) (node (lf 9076843046387410583718) (lf 1112510066856788028) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304359002361) (lf 7674584209669826576410) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 8707800048277673082928) (lf 2483134469)) (node (lf 16040452263) (lf 1409136) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 8412580091001303466042) (lf 1761367) (lf 1761367)) (node (lf 70926084202605) (lf 8191093033839028895752) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268893331) (lf 3195245) (lf 8781695135152958406748) (lf 10268893331)) (node (lf 8120639541) (lf 837764098891923480) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717661) (lf 1144052852273938544) (lf 139103053717661) (lf 139103053717661)) (node (lf 991351) (lf 8191093036038052151308) (lf 991351) (lf 991351))) (node (node (lf 10671579287) (lf 109964250251288) (lf 10671579287) (lf 10671579287)) (node (lf 139100905971869) (lf 6420223628153316507676) (lf 139100905971869) (lf 139100905971869)) (node (lf 140752589652176) (lf 13289021510) (lf 140752589652176) (lf 140752589652176)) (node (lf 139104664395965) (lf 103365904662576) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 26940786663433) (lf 136352529055856) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035937878814244998) (lf 1008916278968844328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608659657) (lf 1153030368271532102) (lf 128108608659657) (lf 128108608659657)) (node (lf 3252619) (lf 8117459189826991996954) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 8707755018878469062716) (lf 13355786375)) (node (lf 864788446912544936) (lf 125356808634426) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839167513) (lf 9371900858127027437632) (lf 5839167513) (lf 5839167513)) (node (lf 70926084153393) (lf 8560181037701221892104) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10268885128) (lf 3539313) (lf 10268885128) (lf 10268885128)) (node (lf 16711622809) (lf 9371756720948718764056) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 999897532694511624) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1153058410315284664) (lf 8117459182130410602508) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1297089473536032792) (lf 1135014319756378152) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953575611) (lf 1144008873822109724) (lf 12953575611) (lf 12953575611)) (node (lf 7047258149) (lf 15972884590) (lf 7047258149) (lf 7047258149)) (node (lf 141304358887647) (lf 140750105870396) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 128104984289447) (lf 123155503644696) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794243) (lf 9150611973642008690728) (lf 1794243) (lf 1794243)) (node (lf 7449976939) (lf 1044957171353976926) (lf 7449976939) (lf 7449976939)) (node (lf 3326221) (lf 8707908122574102265882) (lf 3326221) (lf 3326221)))) (node (node (node (lf 756688309476966532) (lf 3293521) (lf 8707854103567829532742) (lf 756688309476966532)) (node (lf 11363716799950966136882) (lf 16644636792) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241869851) (lf 1117010368754810966) (lf 6241869851) (lf 6241869851)) (node (lf 2023651) (lf 9445732839631948070920) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776339) (lf 3375485) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126004373065261210) (lf 1008916277895102488) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1144037465621446814) (lf 891789696731340812) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17114816731) (lf 9445723834631716569100) (lf 17114816731) (lf 17114816731))) (node (node (lf 125906229436579) (lf 1144021520219095098) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362543153) (lf 954873082634993692) (lf 4362543153) (lf 4362543153)) (node (lf 1099008067021611172) (lf 1112503468176310308) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70927023808609) (lf 129757136912476) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8560118009301034123400) (lf 125354795368476) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1513271053890756686) (lf 105564659908672) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 68727060930661) (lf 7305541231908302716936) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309861) (lf 8560181053094384680996) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3326257) (lf 9445777891021384646692) (lf 1597573)) (node (lf 1062952877965025420) (lf 136350717116456) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 696403) (lf 1008916279371497518) (lf 696403) (lf 696403)) (node (lf 110621361578709332567638062) (lf 6493947543058389352456) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1425566) (lf 3318163) (lf 9445732879214366670928) (lf 1425566)) (node (lf 1466519) (lf 15435956326) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861204) (lf 1144037459111051360) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 7852433461) (lf 6936669403027247153164) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506572230797) (lf 13087801408) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399665325) (lf 8486529178191163850776) (lf 103916399665325) (lf 103916399665325)) (node (lf 794705) (lf 1112519959240359948) (lf 794705) (lf 794705)) (node (lf 141304224768189) (lf 130852219371546) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 11342766243) (lf 1026943873429831776) (lf 11342766243) (lf 11342766243)) (node (lf 21744091220) (lf 954857690277511208) (lf 21744091220) (lf 21744091220)) (node (lf 62129454243941) (lf 990900775847247923) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304358969537) (lf 8781388854094412939290) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11074084997) (lf 3309885) (lf 8707854091473201627184) (lf 11074084997)) (node (lf 35737416622121) (lf 102266258800686) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038389123694614) (lf 1026922977138868282) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129856913489) (lf 7305703361494888349704) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546515) (lf 3342701) (lf 9445804943405474496604) (lf 10671546515)) (node (lf 3825541145) (lf 1008900884732313624) (lf 3825541145) (lf 3825541145)) (node (lf 1135028616763703452) (lf 1112466082901360648) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2040055) (lf 7305703363693911605260) (lf 2040055) (lf 2040055))) (node (node (lf 14966841503) (lf 107212585173016) (lf 14966841503) (lf 14966841503)) (node (lf 9298023808194401697948) (lf 8412471988117571960860) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772459235) (lf 16577593424) (lf 15772459235) (lf 15772459235)) (node (lf 9445872513900345000124) (lf 122057602613296) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727112224777) (lf 1144052856904466556) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 1117002670025932840) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 1044949474772582480) (lf 128108608430249) (lf 128108608430249)) (node (lf 3383707) (lf 9445624763136495632410) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 8781641074365243818044) (lf 13355901063)) (node (lf 105564995944616) (lf 116561118134336) (lf 105564995944616) (lf 105564995944616)) (node (lf 8120967253) (lf 9298167925027583557696) (lf 8120967253) (lf 8120967253)) (node (lf 111225344864161882050265136) (lf 8117504215927661133832) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12349284488) (lf 3473779) (lf 12349284488) (lf 12349284488)) (node (lf 4094124059) (lf 8264979098121896673304) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862875) (lf 1153057303420731400) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523849851) (lf 8781541968785162420236) (lf 8523849851) (lf 8523849851))) (node (node (lf 811043) (lf 13087637616) (lf 811043) (lf 811043)) (node (lf 12819325103) (lf 7084360458003596869660) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 17181892736) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 140203773386943) (lf 127556637229126) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 128104984289445) (lf 136349643374616) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465223) (lf 1144006672785473576) (lf 5436465223) (lf 5436465223)) (node (lf 909419) (lf 1062977067421630568) (lf 909419) (lf 909419)) (node (lf 3195163) (lf 7305703376888051138596) (lf 3195163) (lf 3195163)))) (node (node (node (lf 900812294652502150) (lf 3211609) (lf 8707863110767084290118) (lf 900812294652502150)) (node (lf 134702859460773) (lf 123159530176596) (lf 134702859460773) (lf 134702859460773)) (node (lf 6107586587) (lf 125357748256868) (lf 6107586587) (lf 6107586587)) (node (lf 2056403) (lf 8781713103371979554824) (lf 2056403) (lf 2056403))) (node (node (lf 981871590655615122) (lf 3473789) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738222026805) (lf 7896161310237346398232) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051153) (lf 936825693676134412) (lf 53332690051153) (lf 53332690051153)) (node (lf 9372081034554964132026) (lf 9445732841830971326476) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 99517145063557) (lf 1035935129564659776) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197744829) (lf 8265096193911231774748) (lf 141300197744829) (lf 141300197744829)) (node (lf 61029808136231) (lf 1044925281490239524) (lf 61029808136231) (lf 61029808136231)) (node (lf 70927023611969) (lf 129757271130206) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 163834346553390) (lf 92369580261406) (lf 163834346553390) (lf 163834346553390)) (node (lf 1712328) (lf 123158725492832) (lf 1712328) (lf 1712328)) (node (lf 1639378441399517284) (lf 8559919828922833928200) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424553) (lf 8117504231320823922724) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335443) (lf 3473717) (lf 7674737344151785357360) (lf 1335443)) (node (lf 3288719399) (lf 12081004596) (lf 3288719399) (lf 3288719399)) (node (lf 958549) (lf 1144009971320356910) (lf 958549) (lf 958549)) (node (lf 140203773485231) (lf 8117261021547782684680) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10109185075051814371347) (lf 3391845) (lf 8781713142954398154832) (lf 10109185075051814371347)) (node (lf 1368215) (lf 138555109113976) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 1035953266137808996) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712114357) (lf 8191048000041778364428) (lf 16712114357) (lf 16712114357))) (node (node (lf 120956816408716) (lf 15033983072) (lf 120956816408716) (lf 120956816408716)) (node (lf 106115557138605) (lf 9150620972045170425880) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490653) (lf 16577151002) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224719085) (lf 108862657576996) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745419427) (lf 125357412712548) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 900815594260381736) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 999907980940656710) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304224555201) (lf 8117360110635189665818) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 8707863098672456384560) (lf 1543577607)) (node (lf 1369129474381430824) (lf 102266661453876) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122609976533143) (lf 1008916280579457088) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856716849) (lf 8117414143935113560072) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429642887) (lf 3260783) (lf 8781713150650979549278) (lf 14429642887)) (node (lf 12416622761) (lf 900818891721572376) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 16577003528) (lf 53332690001951) (lf 53332690001951)) (node (lf 2039929) (lf 8560081960708442816524) (lf 2039929) (lf 2039929))) (node (node (lf 4362313753) (lf 1135014318951071772) (lf 4362313753) (lf 4362313753)) (node (lf 4362592315) (lf 810742501396086812) (lf 4362592315) (lf 4362592315)) (node (lf 8634112179769926238370) (lf 15570722920) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 2089087) (lf 140749300564016) (lf 2089087) (lf 2089087))) (node (node (lf 89464347790445215167578120) (lf 11543969816) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1044949476249747592) (lf 8412670153098246389800) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835670185) (lf 1112519963803762768) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260681) (lf 8781587012478017601562) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1188963496369373188) (lf 3244363) (lf 8117504250012521594950) (lf 1188963496369373188)) (node (lf 417811) (lf 126456722931776) (lf 417811) (lf 417811)) (node (lf 1549304248956272724) (lf 1135012667536048192) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1007715) (lf 8781587002582412951560) (lf 1007715) (lf 1007715))) (node (node (lf 10404224882845128286226) (lf 3375481) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 94905178124558541550665754) (lf 8265006119719660945432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862815) (lf 16577036300) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523833435) (lf 8560226075896518934540) (lf 8523833435) (lf 8523833435))) (node (node (lf 1351717) (lf 878307492533633076) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 900822190524940316) (lf 17114325167) (lf 17114325167)) (node (lf 134706081112293) (lf 936833392875012122) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445881518900173848766) (lf 120960238452816) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 101716705222793) (lf 11544002588) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449731143) (lf 109963243782196) (lf 7449731143) (lf 7449731143)) (node (lf 15906726115) (lf 1112519965682810988) (lf 15906726115) (lf 15906726115)) (node (lf 3178785) (lf 8707655926492527198244) (lf 3178785) (lf 3178785)))) (node (node (node (lf 17985282052) (lf 3490139) (lf 8781695123058330501190) (lf 17985282052)) (node (lf 1098979476296319140) (lf 123159664394326) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853203) (lf 136352864600176) (lf 14832853203) (lf 14832853203)) (node (lf 1728691) (lf 90169349013516) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 3408255) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 954846691403137048) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838175) (lf 1112510063635562508) (lf 8657838175) (lf 8657838175)) (node (lf 70926889492573) (lf 8781713105571002810380) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125906229502117) (lf 116561655914580) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728433) (lf 9371954881531346681884) (lf 141300197728433) (lf 141300197728433)) (node (lf 128108608643271) (lf 1112503468981616688) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926889525345) (lf 130857453863016) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 97318390243469) (lf 10604118046) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 136352865026168) (lf 6107603027) (lf 6107603027)) (node (lf 139104127590573) (lf 84671522357256) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195179) (lf 9445669804630327558180) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155655) (lf 3359023) (lf 9445723847825856102436) (lf 155655)) (node (lf 103915460010125) (lf 102265856147496) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 1117015864433901664) (lf 14698586323) (lf 14698586323)) (node (lf 138554371768492) (lf 114358336749576) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10470137988) (lf 3293533) (lf 8191345275000580702288) (lf 10470137988)) (node (lf 1515699) (lf 126458870415456) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 9150593983432754987092) (lf 14967070875) (lf 14967070875)) (node (lf 8121131093) (lf 120955675049996) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237069837) (lf 13087506460) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810909) (lf 963853890657894424) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321745) (lf 1044912086343639052) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792889672658419804) (lf 103364428267546) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8412490009117514285188) (lf 139651400097918) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151792) (lf 1116978477548830748) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407143297191) (lf 891816092325429308) (lf 131407143297191) (lf 131407143297191)) (node (lf 70926620958785) (lf 6493992588950267789338) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 872488965) (lf 3522871) (lf 8117504237917893689392) (lf 872488965)) (node (lf 131403519221927) (lf 14362706006) (lf 131403519221927) (lf 131403519221927)) (node (lf 16376307922) (lf 1026919678603984948) (lf 16376307922) (lf 16376307922)) (node (lf 139654017630382) (lf 6936714436824497684488) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5838659603) (lf 3457383) (lf 8781650099156684619868) (lf 5838659603)) (node (lf 4362543157) (lf 774706007527112728) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 1117019159479058534) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443547829) (lf 7305649320498383061004) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302559) (lf 16913031292) (lf 1302559) (lf 1302559)) (node (lf 139101174472861) (lf 9372062965723380514840) (lf 139101174472861) (lf 139101174472861)) (node (lf 140752589668572) (lf 16577331248) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224522429) (lf 129753378816036) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8486285992611741450374) (lf 1117019164512288870) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 7896071247040891846696) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 1071965574978715718) (lf 66528037642281) (lf 66528037642281)) (node (lf 1157564758855778496) (lf 8560136011600552755226) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1122439) (lf 3227973) (lf 8117459208518689669180) (lf 1122439)) (node (lf 106114751783085) (lf 138550545711156) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 8412670166292385923136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926084186161) (lf 7674737322161552801800) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 3825410057) (lf 3441009) (lf 9445804950002544263272) (lf 3825410057)) (node (lf 16711688377) (lf 810731503327019032) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 1112497968739041288) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956185273) (lf 8560136003903971360780) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10625756967207314882584) (lf 1035935127954047016) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 8523341883) (lf 94568469889052) (lf 8523341883) (lf 8523341883)) (node (lf 7315726437) (lf 16577822828) (lf 7315726437) (lf 7315726437)) (node (lf 115457138711704186634616894) (lf 127555966140476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 92919941079177) (lf 13423018008) (lf 92919941079177) (lf 92919941079177)) (node (lf 876623) (lf 9150593959243499175976) (lf 876623) (lf 876623)) (node (lf 1117020816129196200) (lf 1071977669606621276) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3244301) (lf 8781641055673546145818) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110511187370117) (lf 3211601) (lf 9445669823322025230406) (lf 110511187370117)) (node (lf 1482805) (lf 15034024032) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 116561655234644) (lf 6376104027) (lf 6376104027)) (node (lf 2007251) (lf 9445723832432693313544) (lf 2007251) (lf 2007251))) (node (node (lf 102815008792731) (lf 3539321) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 9371810764144247308312) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144037465621479638) (lf 792710503654096908) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16980599003) (lf 8560280119092047478796) (lf 16980599003) (lf 16980599003))) (node (node (lf 125905424130211) (lf 1135014320561684532) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362575921) (lf 864776897878818844) (lf 4362575921) (lf 4362575921)) (node (lf 1062977070778040484) (lf 891811143516471332) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70927023841377) (lf 140751448047696) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8560118009301034123428) (lf 116558702215196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 184724396580942) (lf 1135009372222488634) (lf 184724396580942) (lf 184724396580942)) (node (lf 1941613) (lf 6051162634893771505672) (lf 1941613) (lf 1941613)) (node (lf 3326241) (lf 7674737337554715590692) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 9445732855025110859812) (lf 1106053)) (node (lf 846773498580074636) (lf 123156577386536) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 139649520484464) (lf 14698569875) (lf 14698569875)) (node (lf 69826572574767) (lf 129751499767816) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745353863) (lf 3244383) (lf 9445723872015111913552) (lf 11745353863)) (node (lf 2023609) (lf 139653010145376) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 9150593984532266614870) (lf 1810525) (lf 1810525)) (node (lf 8389566517) (lf 130851279847436) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241624093) (lf 13087653934) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187757) (lf 9150593950447406153752) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510321745) (lf 1062947927746248716) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792886373586534460) (lf 122056126218266) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3154452519) (lf 1026938375871692886) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 864777997390446622) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 999902483382517820) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304359002337) (lf 8117306067439661121562) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 106501) (lf 3178813) (lf 8781587024572645507120) (lf 106501)) (node (lf 16040583343) (lf 16644407416) (lf 16040583343) (lf 16040583343)) (node (lf 5839151175) (lf 864793390553235514) (lf 5839151175) (lf 5839151175)) (node (lf 62129856946257) (lf 8707601867903835865096) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671562903) (lf 3244397) (lf 9445777921807710224476) (lf 10671562903)) (node (lf 4362543145) (lf 109962706747416) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232520916) (lf 630578718045208584) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1040503) (lf 8560027917512914272268) (lf 1040503) (lf 1040503))) (node (node (lf 12819095707) (lf 954870333587488792) (lf 12819095707) (lf 12819095707)) (node (lf 139100905906333) (lf 7084306414808068325404) (lf 139100905906333) (lf 139100905906333)) (node (lf 6913040483) (lf 13959299123) (lf 6913040483) (lf 6913040483)) (node (lf 139104127525053) (lf 108863462883376) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 26940786647049) (lf 138551552344176) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035945575395639430) (lf 1026930677478359080) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608659625) (lf 1153057307581481030) (lf 128108608659625) (lf 128108608659625)) (node (lf 3318163) (lf 8191246166121964421146) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 3162439) (lf 9445624781828193304636) (lf 1237127)) (node (lf 97318457409704) (lf 12483166266) (lf 97318457409704) (lf 97318457409704)) (node (lf 8120967255) (lf 9150548936441364922432) (lf 8120967255) (lf 8120967255)) (node (lf 62129454063665) (lf 8707754990291166740488) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12349284502) (lf 3359091) (lf 12349284502) (lf 12349284502)) (node (lf 9150449853405299277976) (lf 900822190256504856) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664121374) (lf 1062947927477813256) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1121531563521933496) (lf 8191246158425383026700) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1335331) (lf 1144021519011135528) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 7084333436405832597532) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 16577839214) (lf 7852630117) (lf 7852630117)) (node (lf 141304358887615) (lf 114362497499206) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 128104447402121) (lf 125354526933016) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925315) (lf 1035920280788975656) (lf 1925315) (lf 1925315)) (node (lf 893035) (lf 1112518865231642718) (lf 893035) (lf 893035)) (node (lf 3490067) (lf 8781713113267584204826) (lf 3490067) (lf 3490067)))) (node (node (node (lf 900803497552822404) (lf 3342673) (lf 8781641079862801956934) (lf 900803497552822404)) (node (lf 11363716797751741530148) (lf 16913072252) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6376087635) (lf 123158725001312) (lf 6376087635) (lf 6376087635)) (node (lf 2023635) (lf 8707908112678497615880) (lf 2023635) (lf 2023635))) (node (node (lf 120407194820755) (lf 3391869) (lf 120407194820755) (lf 120407194820755)) (node (lf 1126003273486450842) (lf 109961364242456) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144036915530088606) (lf 891811141905858572) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17114816699) (lf 8560289126291302236172) (lf 17114816699) (lf 17114816699))) (node (node (lf 99517413531813) (lf 109964250579008) (lf 99517413531813) (lf 99517413531813)) (node (lf 8657575985) (lf 1026930676673052700) (lf 8657575985) (lf 8657575985)) (node (lf 1892455) (lf 990890335318802468) (lf 1892455) (lf 1892455)) (node (lf 70927023808577) (lf 130856648556636) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8560118009301034107016) (lf 10469900316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 184725470445649) (lf 1135012670757371968) (lf 184725470445649) (lf 184725470445649)) (node (lf 13429788193594314408036) (lf 7674476113383164837896) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326245) (lf 8707755005684329529380) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 8781713118765142343716) (lf 1204359)) (node (lf 1062952877763625100) (lf 138549740404776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6241820755) (lf 1026930677881012270) (lf 6241820755) (lf 6241820755)) (node (lf 110621361578709332299202606) (lf 6936669400828223897608) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11678236806) (lf 3342687) (lf 8707908152260916215888) (lf 11678236806)) (node (lf 1564839) (lf 16643981424) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 9298276029010826690656) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980582645) (lf 7305604284502109274124) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719730843) (lf 1638595) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021045) (lf 1026904285441196056) (lf 139100906021045) (lf 139100906021045)) (node (lf 1056865) (lf 1153019920293822476) (lf 1056865) (lf 1056865)) (node (lf 139105067180253) (lf 140747824168986) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11745435815) (lf 123158389456992) (lf 11745435815) (lf 11745435815)) (node (lf 21743960068) (lf 1008900885806055464) (lf 21743960068) (lf 21743960068)) (node (lf 66527500755045) (lf 990900781685899334) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304358772929) (lf 9445471640749164757018) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 8781641067768174051376) (lf 11074117765)) (node (lf 62125695688745) (lf 105564793733166) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631495) (lf 1135009369001164858) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129856913457) (lf 7674638242969750470664) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429642899) (lf 3162479) (lf 8707908159957497610334) (lf 14429642899)) (node (lf 8120639529) (lf 1026915283241828376) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232471708) (lf 9127223304) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2089207) (lf 7674638245168773726220) (lf 2089207) (lf 2089207))) (node (node (lf 999903581552459926) (lf 107213927710748) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808194401632412) (lf 8486258964412544385052) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772475619) (lf 14765416540) (lf 15772475619) (lf 15772475619)) (node (lf 9445872513899808129212) (lf 127555160834096) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31339370061833) (lf 85772107743256) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035209) (lf 1135017068535447592) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 1112516665268830288) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178761) (lf 8117504225823265783834) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 8781695117560772362300) (lf 13356032135)) (node (lf 434227) (lf 117660629778496) (lf 434227) (lf 434227)) (node (lf 6510256153) (lf 9371954901322555981888) (lf 6510256153) (lf 6510256153)) (node (lf 111225898279995991730552880) (lf 8191291192222633558024) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1269787) (lf 3506547) (lf 1269787) (lf 1269787)) (node (lf 8254890043) (lf 837753101091291160) (lf 8254890043) (lf 8254890043)) (node (lf 123710025195679) (lf 9395658764) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389615723) (lf 9445624755439914237964) (lf 8389615723) (lf 8389615723))) (node (node (lf 11208532131) (lf 138551552737404) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 810733702350274588) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132963) (lf 806234503587856410) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445881521099734106334) (lf 129755660517446) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101716168319113) (lf 138548666662936) (lf 101716168319113) (lf 101716168319113)) (node (lf 6376005711) (lf 95669055258670) (lf 6376005711) (lf 6376005711)) (node (lf 876643) (lf 1112518865902731368) (lf 876643) (lf 876643)) (node (lf 3277083) (lf 7674638258362913259556) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900812294652502148) (lf 3227993) (lf 8781650087062056714310) (lf 900812294652502148)) (node (lf 846777897163571364) (lf 125358553464916) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8255135771) (lf 1117018065336205412) (lf 8255135771) (lf 8255135771)) (node (lf 2056371) (lf 9445795890026731372552) (lf 2056371) (lf 2056371))) (node (node (lf 981886983952629915) (lf 3539325) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738222026781) (lf 8265096191712208519192) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329693) (lf 936847138179645452) (lf 70925010329693) (lf 70925010329693)) (node (lf 2072701) (lf 8707908114877520871436) (lf 2072701) (lf 2072701))) (node (node (lf 125906229469349) (lf 107215269527616) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744817) (lf 1008892085954936860) (lf 141300197744817) (lf 141300197744817)) (node (lf 108203214782563847118798886) (lf 1112516662316040228) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926889590897) (lf 130856782774366) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 163834346553378) (lf 105563719991326) (lf 163834346553378) (lf 163834346553378)) (node (lf 1835217) (lf 125357748748388) (lf 1835217) (lf 1835217)) (node (lf 139104127639781) (lf 8707493781512778776584) (lf 139104127639781) (lf 139104127639781)) (node (lf 3457321) (lf 8191291207615796346916) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597587) (lf 3522869) (lf 8117459201921619902512) (lf 1597587)) (node (lf 4228259887) (lf 12483657786) (lf 4228259887) (lf 4228259887)) (node (lf 7852499029) (lf 7084387492795500675124) (lf 7852499029) (lf 7852499029)) (node (lf 140203773452463) (lf 8191047997842755108872) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403111059) (lf 3457381) (lf 9445795929609149972560) (lf 10403111059)) (node (lf 2023591) (lf 139654620758136) (lf 2023591) (lf 2023591)) (node (lf 123709890978005) (lf 9150621013826612281444) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549861) (lf 8559982881516640485388) (lf 16980549861) (lf 16980549861))) (node (node (lf 120958896808090) (lf 15302418532) (lf 120958896808090) (lf 120958896808090)) (node (lf 106115557138589) (lf 1116976278525575192) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345490641) (lf 12013830180) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224719069) (lf 114360215797796) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15503515811) (lf 1117018065000661092) (lf 15503515811) (lf 15503515811)) (node (lf 1468229559387799623) (lf 900822191330246696) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 66527500754985) (lf 999907976914124870) (lf 66527500754985) (lf 66527500754985)) (node (lf 141303956119745) (lf 8191147086930162090010) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 8781650074967428808752) (lf 2617319431)) (node (lf 1369155862660497448) (lf 105565196386356) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1108007568553951430) (lf 109964048597056) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926084186217) (lf 8191201120230085984264) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1253401) (lf 3285391) (lf 9445795937305731367006) (lf 1253401)) (node (lf 12416622745) (lf 7822230218754297856024) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 806229004821676040) (lf 69825498701855) (lf 69825498701855)) (node (lf 8658034793) (lf 8707655913298387664908) (lf 8658034793) (lf 8658034793))) (node (node (lf 6510092317) (lf 107212987826206) (lf 6510092317) (lf 6510092317)) (node (lf 4362592303) (lf 837764099160358940) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 16577790056) (lf 1876069) (lf 1876069)) (node (lf 70927023825007) (lf 108864268189756) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 89464347826474012186542088) (lf 95667712540696) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127556839325832) (lf 9150539916047970631720) (lf 127556839325832) (lf 127556839325832)) (node (lf 1117020816129425608) (lf 999920075568562268) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293449) (lf 9445669799132769419290) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188972292462395396) (lf 3260747) (lf 8191291226307494019142) (lf 1188972292462395396)) (node (lf 1482931) (lf 12885819456) (lf 1482931) (lf 1482931)) (node (lf 1549291054145634328) (lf 1144019866925006912) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 111830139851395718072385586) (lf 8191345235418162102280) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404368998033204142098) (lf 3408249) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105016045559963) (lf 8412580072309605793816) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612375) (lf 806229005090111500) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523833403) (lf 8707800028486463782924) (lf 8523833403) (lf 8523833403))) (node (node (lf 55528894308389) (lf 1026927929504596020) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 8264979100320919928860) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132901) (lf 1112518860668239898) (lf 130307766132901) (lf 130307766132901)) (node (lf 9408965512754617893054) (lf 122059750096976) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 128105521225897) (lf 98966515908636) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449862223) (lf 1135006073687605300) (lf 7449862223) (lf 7449862223)) (node (lf 16846266603) (lf 1153057310131617900) (lf 16846266603) (lf 16846266603)) (node (lf 3211553) (lf 8781442902787499622436) (lf 3211553) (lf 3211553)))) (node (node (node (lf 17985404941) (lf 3178845) (lf 9445777909713082318918) (lf 17985404941)) (node (lf 1098981675319574692) (lf 125358687682646) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16846135515) (lf 139651399532656) (lf 16846135515) (lf 16846135515)) (node (lf 9224480056518695862450) (lf 96766418878476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1946378253) (lf 3441023) (lf 1946378253) (lf 1946378253)) (node (lf 68723570860061) (lf 9150539907251877609496) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 999876089398845452) (lf 794719) (lf 794719)) (node (lf 70926889492541) (lf 9445795892225754628108) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 125905692565637) (lf 117661167542358) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197695665) (lf 1026906484464451612) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777095) (lf 1071955129416925232) (lf 131407277777095) (lf 131407277777095)) (node (lf 70926889525313) (lf 140753058660456) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 130304007577765) (lf 139648580960286) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704933395) (lf 963886880033259604) (lf 5704933395) (lf 5704933395)) (node (lf 138554371817700) (lf 90169080578056) (lf 138554371817700) (lf 138554371817700)) (node (lf 3244331) (lf 8191345250811324891172) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p39752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ac40788670482086c04b801700360f4c2f1923f1b5a1d541748c2f01f60b547da5233a4661d347ac523f89d613c41f7523d878e086c91dc2d503e948e6475880f246f090491ac21b012948c623d874d246148ce23d92318a3a13aa917c6a10e6548b60878498a4570f1c7ab85f3115a23ac4339224a453009c9064fefa09a08cc769921711d6203c1208243043606a404b8017001e00640238e4f004e06bc03e8fef0f96225441a922701fa0444082906d17763eca913c30b04ce08540c152258a260fba90bd2172447011c0485221821601fa90fc7cd243b20dc43783eea43712ac5315219878e17cc83a52178f8a22b41e385f31c9e3b4c90ac02700f9484e1f78243242347b4436520f90ce0fba906c3c723f9482e35d86b709dd482635d86b709cd481e149867b0b1548162bf8622a407009c02f47d7917e1f5a900c8e90fa647fe16a80e08e2b1c54390867ea3fb47d403e51fb8be6439403f51f98be6478c44351f784ca098c01151f5a1ca17ca8f9c895116617ca8f8c1b9141547be37b85f2a3db225440950958e9a1e82284c509212a13ec28390a8a12b142484784f32129142627e85130a12421a8f5c011011947a6038806f0592033a8f3c1912199479628783eea3c7225445951e18592034a8efc3d109d1477605b8440a2cb1adc1ac91648eb71adc3ad51db86361ba439951d98daa1abc3b2860f0e89475e12f82bf04f50b9e13082e6a3ab0544871486390c60f2a8e9c02f23a30f9c8e7c397239b211443351cb805e472603e91c787ce47163e6883710dd0b9e1ab82e6a3870d4c1c146cd8d6a1b325e2c6b51789470602f918991b61eea368c6b50da123e68c488f8a37f23ac45650ff8d6a43fa8b4d16904d946f605780cea3770a2c1c451b9821a3e7216ec25905b946de47d88f8a36b0a641c451b388320e5a422c8eb108946c68a28398a35f1a6c8aa51ada1ce1f0a8d5c02f2353468c03d4bc58b7a2f128d3c4050885469603e91a3872e46863e688371099467e44588e910c920fe41f884111ed206e471881a905323ec414519d8aae19fa8cdd17f04d9458e35a82cb22c5466635a85b90d95465e32886470c7642728cac6b522c5464e1a88388a32319d439a518f86ba188a877c1bb050a43bc3f8518d8d4609f240fc1111e8d1ece3d9881e84db095c136518b8d6e1b8c3ab432184be0c8415d86a304f5462647d88dc8fef232c3fb5187907a238647188e0a30b1a7c39a427f84be09fa8b6c26122d9460e3fb88cb11c9460607f8f06a2ff459c46f517d828a45ee3e2917991d61f7a8bbcf07020e3d0a8bac6a30e6945ce3d9883ea2e33f0c07f8ee6a2df14cc2b2516d869a0b9a453c8cb114d233e35a869d05821b2a3dac7b5119e197a8b5c5330b1945a641d916791e220628b2c6ef0eb520863da882105091fd647187f4914323ec45051638d2e1b2a464c8cb1191458633b82a2a2bf1a9c13e427984be09e213ec25f04f9457645088fb0fe1456e2e785f2a2b31b8c3ac51579572115455841a782ae069a8aac405084d2eee24080f48e770984174866b054509de12f82768e6f1cec33187369757098437482ee974f1ad434c8b08974b09841734adf95c22b7c2f68ae48adb1ad45dd45678d72067c29c858a87172eac5d3844b174903562b386650ad9033606a828d01990e1e1c58289070d454e144829703d5454662d8ca90ed232aa8a7c6a50ac945363cb83530eb522a616280d286ef0dfc1bb82a28f5f1ebc454514b8416452601b8088a28f448c8939145915e450e46d8846a2830a5c1c14875858e1b42412c84511d621d2404c223050a20244718824875b0e341d6513f8d6a2f1616586d08857151c31f8ca08847108c333842a9017198c33a84208e9307f404441ef8d5e0d243a482231202232c40541e983d20a2c0f74b0985961b3a582cb0515fe2c242248b0e977f0b343684bbb859a1b3a5dccbb9178a2f1c2248bbe97732ee45e0844b17752ee6227845517712c1689e8b0508962bda89ec44f08aa2bd289dcb271616112c5815139834614cc2c551378d321b2289ac0bb09ca0d7c22086750eb544ce3e288eb101d44c6048809300e201bc05d835b0592437a897c643224544b647487faa2571f0c4218397082644a604080fd09691ec63d88856a24f151c0158398a24b01f43d6c7c70f5a211c1cc51238a8e17c2890c2bb0709447e45f8884a23b15441cc511b8aa200c41cc5119805206d402f51178f5e200a88ac5db07a5058e018839902c6444e42587ed912a1fb2888c4830cfd443e394867ea21b176c300510b91d61ff2884c48707a5438e01690e300f9441e38285f4a20b00c40d791038082017a880c5d5044207ca87fc6970d9943f60f08070a1f701c403782c903cd43e61628388a1ef23c4468484f91d2213a87ac6310be143ce2e785f0a1e30a1440b90ef91f62082876c1d300e143ae3fd88e90f8543a60ed8070a1c30d7c37190e0a1cf23a43e950e5916622543e550e382c21f1c3f5c8db0fd5438635b84dd0f1e1d6a86fc6b903360a8a86ec3590dde0baa86dc16702f2008a86cc2c5019d329e35b861f17a7068c2c84bd197a6329c2d18bd097a716542cc8bd2a1af066c2c550d58b2a14bc2aa50d383be073415150d180aa0eba867c2a705ea0dc2866c52f0aed05c60b281710045432e15382b11591) (ReplayFast.packedGroup 6 0x18a93fc12b24fb13fc93dc0c9028949e61e2841907de125c93bd24310cd0bb61768f3ea4eb22b44758866a4af1e943d082c7070204d411784eb07a218928d3d2310266469a90fc02f243e01f2423c3c72246151c45588af11d2236c3fd884703e600141cc478b858a0e0414c80d085db1e2c17692571ead1eee1b380c904862044032c8db0f76018e032800100c549ce20c91aaa4e30a641c042ed85da1e2c9388f570a421bfc7ad51b1a246151c8d8527187ee0bb2454c0af115149be929814ca4db139c221c6bb0176110a935c8e91085499e28d83f6a4ab065c118523fa41613a40488405247d488642287de85d3098417442ed85da3d3a90ec7d311d21f72176c78b07ae488417690690e0a41d2176c78b244249541ec9267024e04d4098921d20da420484183670a1e043c3a692510fca225440982eca43b1c147d681010a2a4872933c78b2442488c92b906d1c9e0d9c287810f0192499c8f252578e0a3d42910d22124ad49a6023803300e14876928921d0fcd499e0a6886f24c720dc3f3522187b21e2c37b83c52442049c098813324c61bfc7d98519020249448ffc7df11d61f548ff52639eb2469c7ad524da4720f4a8d3c47b0a3a1d3425784e70d76469a91cc5e30bc219fa910c47b244248e408a924981ea004404352398f1648e437f83691f66493404a5239a4920f647ac52218f1648e49109240a4ab1bfc380906ca483418c382905ca4431e2c91c9255078a0d9c08592210f961f0c3e2889511d223ac40987d30fbe090410d9241012a049c09892510a1e47fc7d652559da61c14766525186ce0522481c90305aa20043eb80e0a49348c47ad5239a4724904765905f2442042c1b387cb0f8a225447588130fbe090410d8093008e4124723524187ae3b3c1b3922102161f2c3e2889511d6204c3ef82410436024c04a8047024e49547255239a4723b2c910810b06ce1f2c3e2889511d6204c3ef82410436024c04a8047024e4954723523984660f6493192411da642041b392210f8a23ac3ef923924761464922c127029149063c586ff2473498c1ec878b0dee48e41b392210f961f1444a88eb10261f7c120821b2482025291cc47b1dae3b5428e9231247212ca91ec51513d548ee9188387042a288291cc131023548a610a8b40a44f486483283df20bd48661ec83d720ed48363a68624a4031ba417451f3872219fa827c033010d412627f9045819205327dac2c5070113de27b849892070f1c91d48b3a25a22aa418c1b91bd91e2e7da8233078e47cc45988312092413482285f3115a22c447588bf0fbe240c4429201241a413c1b785050f1613240a4520d878a0fdc27885210932411a418c8b3046620c4900c0fd23f7021c0458037042120c67da88b323e60f1c1e2836723f6049c9069201244e23ac4568831110217cc1848fb305a2485c24c906d022a1204043801101f148068fd8127078e4804924520d86ce0f1c82f90630be622b447587df09fe05228fdc367116647cc1e383c501220254007821b010e090440788eb115a1ff444092190be648f47d9811520da13e424c48b3878e22cc8268ec3245248342f98e3b000a22ac02388e901261fec7f7c21b03e522ce9318fb5078e0d9c7f7812723f622cc2f98ed300fe1f1447592278fbe052490bc4f107ed22ce45988950f9601fc74151fb878e418c8fd8eca9fdf0f1c90b88eb101e0904121821b012e003c00c80471fde06a411988b1116622fc44a88330f9601fc6f681af244e3a9a7f7c5f31fdd47ce79f923923e604c4922524782023eaa8f9d23901fa47cc048800f010d48e679f83c72472049c09a813106ce491c9288fb30be622b447587df24a9491e5d29246a4730d9c1e39267247217cc6d08fb3090e024404a8017003603ec1e983550de20ba2933c0950436090440788eb1062497291cd2391159499628f83f6a3e747cc79f926382163a0a8f9c3c723e641348fd8ec2a3e70f1c1b391f3024e498c76985f3115a23ac3ef880f0286090410d80c924be37b2931c367078e01fc3e587c5112a23ac45988130fbe17cc120814304360324727925f808e024a8f9c367078e485c92f88eb101e090410d8097002e47cc74b8ed3090e03ec2f982d124c322c4184925b917e20ca8f9d21711d6203c120821b012e011c1e3807f24b61f2c8f98e4ea4bf0f1c90b88eb101e0d9c120821b012e011c92f8ded23f6393a92fc3c724b63b4c2f988b1117e20cc92ec2d50611496e9148feea4b320dc3e65241824e49027dacf3f1f6a495e1eb8f52a4ab03240a15253917e1f8a928c3c71f6638642f98047115a024c475821b249f203c120524d843648f4120924b8ff623a44065201878a4804455524391d622027dacfb5078e490c924c5f31ead0bb67d98241043618942f182ed248f0b545275243826222c445f883306ce490c922c1011e11490e18482d51e11490628a81489f6b3ed479f523f809e110a915c6bb08853ed61eb8fb5243222b44758867241f14541f74fb5a4560f1c1e28fb51eae17cc45888bf110a483c9209070a41f0f1c7ab85f3247e483c3a684eb07a20d9c45688eb101e090410d8624a483143c916520f878e13c47ab85f3115a23ac907523f87b20f1c1e2908120de17cc287810f246722c488f84989f6b0d9c1ec922b04660f1c23d9233210a420c1c385f3115a)) (q (ReplayFast.packedGroup 6 0x8cc92b86f706ce1f9c285811f13d51f9e7db92a110311ec66d082ed11621d343fe906520b613c491183671c8e1ec43f34e47a48241749678e46a0b70244007874d09d6121c9194da1a0ca08cc92e48b18ffa4194176905b07ba423484e810f06ce1c144588da09cbb078c1514da1a11a42743828367021e488c72e47fda0ca0bb41e283d50c920f8c327905b20da41ec3a6810f06ce1ff4093813124a247fc7d947fd821e36846d183c7012a0244911821b045a08bc0278e4f05464b3c06486c70dee05343d187df058a0aec47589c10ffa0bf40fa525d842a04944ee5065a4ba4194918813125224a0a94bc01507a54a2e0859298a50749748329231024e08cc28e92570dee04c49415247a22e1f62832d24724ba4192413c2851082209a923d25d0a3a0bb4119905b2462495c09381310dee491c94b525d8a3a0bb41ea864907c6416c918813502622e947d982d5149522060a4888109311f5647587d48fcf0f543f392cf1c0d1f9e1ea8e5525a6032411b814d00c61f8e94587e28f630d9c3d8821b24b91ec61ea80970c4a189c01d83d10ade13bc21687e70e0a1ec472d47e79caa1ec6064814d074a1ec43f3525d87aa0f1c969870524ba396a969c3d5078e395492ec041019205343ef87e311d622fc3fe87bd24b94b4616183809cbb3974967c3c50a164b128bcc14d110345e444052c98b92171c2998590a58b126444080c911d61f7c0a651978776170a7dfcfbf0c8e4b127dfcfbf25462062850d19721414a0e9418f0a9163049c09888b11f794b164588fbaa56b00d40ed818ca52f3eac941c367116145de8bb90630ca2420a8bbc6470c92419a832c3dd1ec9416e82d906307b2420282dc6310c924192401c48702624ad23ddd1771d2a040c76242ed90060bb41ed87bb1e8941660dc8062908f1ee43e2c8eb0f891eee3dd8803252e211a722c17303d1211e1199265070e1cdc423928320b5211e1fa8233070e4b249678e4524be086c9628c5d06de211c82c52c5908e4b12967c059259d4b261198387076e4b3c722ce45259238f2967c0c9019a274a966c38f07a54b2e1b78f4ca5930dbc37e8c5ca58f009c40952c5a0b21bf482850dd84c24372442c885117e2122961c47b09614ad607a92af802e0242935c6ed0eb547ee38285f2a267009c0dc807d2266090a3fdd26b0ff5469e144823090074abc95a82ed07b608cc40180fd0216043c8fd8ee490074abc95a87bb05da0f6c1b391a7214a0fdc27883c7078a4b0c92f821b0832125c4438885112a22fc401884903e600141cb52c384664b1473451a78f760bb41ed92b5255e0d9c1fb84f1234e0fd4963925f076e086c96152c78466397c962c0c914be1e2c4e952c3908e428a960c38714bd4afe3a7822f0c494ace0858e88a55f1eec95782330a424aca175c26106ae0baa95ec7c511d64aee3dc92b98192017295bc10b0202043c74d52b58f7608cc93292b3870e4aca8d3c3c7078a1c148d352b386ce297a958c2d514914abe1fb87baa55b299452c876d14c114462888498a55311ec95452ab819e0a2c11852a9823612ca952c36704814a5e93387ba914b238c4524815906e205294ac4050cfd49760f9800500b9234646881e3058a01b2919c11f010d469e91985f291a31b1c3d148138372440a3ddc2ed07aa1eec7a047e591a2197a3ddc2ed07b60f547af91a705da0f543dd908b021e0d9c3f2812702623eec40988b185aa20661e2929690270bb41ea87bb234e1f940988fbb024e0d9c845810f0dee1c0484f82d507aa0f7484e8233078a4a923f2c3d506ce422c08782332446396c40c84870fca0e1c39b909f0e02298a3f2c04106ce0f541ee909d0e9a13ac27784f1085a03240a687e50fce225441b881310ae09041d2821b0ade189a40cc3d51f760b541b38819012922b6071800b03ed20661e3821b0482203c88581f48f77469c17687bb07aa04c440c88338202043c7db48198f7604c4093836707aa0f1c1e29295255217cc45688b111d622fc3ef880f1066221418492a109360d9c185869506120f5412082430286086c92f881924ba386a40cc2a9068a063c12b80c1035e09bc40c88f110460a1416a8d5ca5530d9c11983c50dee1bfc382908f1f6e4a84952c0e10fa623a43ee925709e205223ddc3d50f764a760878f5c8f770d9c1e392a5090e4aa41ea83dd24464a9424392ab06ce0f1c37f8705253a423c72a84f10e9a010427780c90f7610b40a681a903721f7c3f3908911d620dc456885714be17c41d2879f0a7e15bc2e052ab86ce0f1c8468705255317cc45688b111d622fc407883304820c2410d82d1254f025c00b80faa54b047c4f7529d87aa1c1437f908f0dee4a72951c2d51f7d4a8616a8fb6a53f00640c3529d8466495a94dc0c913894a660808e98a46f086c0938094a34f0bb48d3928d246e4a3a94bc30901c2439c417528f87aa3d8a91bc3c706ce4a4c2f988ad116223ac45f880f106648dc09883d5251d4a561ee83d51ec94a4e1ea86ff1ecd469e17683d51ec60bb48d383db07aa3d7c1e385f3116222fc41983dd07aa3d949188131251f4a441b3928ea5230404785528f86120b5478551a78dee0bb48d3928d87b60f547af51a787ba0f548d38f64a4af1d3492b528b917e1ef2944c02f0a8e4492943c50b092d4a1605791e8a5070dbc52f52818192) (q (ReplayFast.packedGroup 6 0x4dcc3d852838f6201041ed843125054de6097937787a603e437882e8a6eb11ec25753738f721f144745371824e025a9b7c437082105b60b68022905b20b432f536d851204da9b5c12b08e6037a9b4c5d503e54d9e0278051054523be1ee88ee903304bc40c53658322417444c5363803206229b0c5cf03ee43ac03f535f871a44529aec05705454d6e06689b6a6b3173430685f0a6af176c884535586ae21029a9c1b522054d460178547269f1eb403d534d85b20b6c6d0534b841600dc0465349840a022a993c69d264d4b8601a92e0a68f10c41ee8571073d4d16017854d22494d0e2ef93418bba19fa99fc6a704fd4cf60c181870ac609ea99dc85311054ce621883a0a66f175490a925910c5443e1e984b30bbe443a99ac7fd0cfe177c1e9531f8bb6157c98f53338baa1f42998c7d111194cbe33c8440a65b45ac311532b8352017a994c5db24094c9e16086cca64b07a45055323803a061a423c8471f7d4c86160827aa63f156498c531d891219fa98dc8a310f6155298cc5ff259b1ca438b87fd259a19fa98bc35510814b1e42392c6a62b176c0ff8600a6274414423c847242944f6093913ca623184c45c88bb2216214c880800907454c3e38e867ea61b1c8c2ff530b805a054404090eb22014c2600692f2a60f1d7c3d253058dee17fa1d2c44d07494c0e2b783a2a6030d64377875ea33b15748ce52ff8a66162a97ec5551116216a97dc78d0e694be687581f2a5ef1014220529388ce4a4a97ad25900f54bce3e1807aa5e315341cc52ef8abe1802976d1d700d94bae26692e991222152973c84f0f6d4b96015914323654b8e01b81fd01094b860ed806ca5bf102405252dda2860e5a96dd11703e54b663a684e6a5af0a8c96ac0b50172008a969c2e9108219d433192cf884e12d2950c15103e54a662bf83a8a52713cc24b5291809a008a947c5cf0fa14a369208398a5071edc42783a0a4bb49740f9527990fe125a92ec80510c548660ea8254a40f1d7c3d1455982b21562900c7e51145479e029913d8436025a898c02f2365433e0ab8022a19b17cc1e4849891f7161c0d348f19182184a477c571074523ae01a81d300d923a6013807a91c708ac04948db805e0e5a46cd0d304a515662ac857b0a79235e115809491ab014c04b48d38dde0d6417448cb8afe0eb20e5c1cb03ba0a8a45fc053012122de0239130913f141c93c489d87aa0fa244cc6b123cd225622d913c8d831ac486645798d6215e22bbc6b10aed10d635984348d5b1ab436047478d5e1d1a3a2c6af0e8909ae12b826a84df095c137485d867a433a420c26124011f9e3f383d5243120b6420882c8ff321043fc483791c62172402c83710091fbe41b87ee8fb720dc3ed47d191d61f423f4c8eb0fd111e644c8478813b226404e4873913221ca445c8cb113d1f9647887e490fb23c4477487b91e22272415c8f11055201e47d8806906b225441a4879917e21e2055c8db015521de46d887690a7236c429440391d2100a3d5c8e90f550036474800c90e323a445b486191d2222a32fc8d90cbd217e46b865e90bb234c32f485b91aa197a23cc87d08f1216643d8478880721c420143cb90be0f2a411c85d07951f4642d83ca8f9f21841e547ab90b20f2a142c823050902ae3e880aa813b1f3c04e400d8f5600328ecc34923b1477620691dca2b31adc8ac5199859646628b5c6b922d5453635b914ca26b1adc89a4bbf8d6a2efa89bc6b5226d21d635a887496131ad458451398d7244e21d7c38d075d0ea61c683a8a1a30e3486847578d6e1d5a865c2b321950bc613082f085df0984177475f8d6e1d7a3acc6b70eb110461c784108d9f1ad436746cb8d6a1b2a364c6b50d911d7635b875c814b0994052427b84be09ea2c6c6b90b192f4e35c8bd28b231ae42c845898d72162286bc6b921ad162e35c858a8b1f1ae42c743ab871a0eaa29ec3910a79056e131815a887f1aec21f44478d76111a220c6bb0881111635d84448ce319c49034ba78b722e9a92bc413096122f645e8891917e2242920c8450f711ff623f87fca47710c41e583a110b623ac4285227844a069a90dc2250545230644a88c0a3ff1d0430a51778456188a87bc02f21431544892404b8092012a832c56f0b85012e02582a2a0bb45740dd47cd873245142f847c1906e1f0203bc7cd106e21bc1f4407580ea003c03b505b8a420fda826c70509313efe02092029c8f0324285814c8f63010495c42ed8f620bb47a04da1850a197c87b882285db0bb41ea86492099240e1e2890284cf0764151418d84ce08540c2c18d00260612458c051045a024a440c69f0e71206609682a28ffb11f433f47d3805e44923d8c7b1251a1ec417687d31e9d1f9e91383db07ba424a3e9c3d507ae192483a47b185da1ec48bb83d50fa603f408088031e151f4e17687b122ee0f541ee90a106ce08cc1c387e70fa61ff41b38233070e20640988803022a48ea40cc36708f6278c90d84eb024e3efa3e9c3d507ba42841b38233070e1f4c3fec73714c51f4e1b387d3024e04c47df47e785da1ec48bb9293251d1f4e23d80950122187400d83d28f6341943fe87b101fa200c41947b18ffa41941e287b1024e04c440c84f106ce1f4c44087e68fa70d9c1e288b105aa03843e988e90fba0522458cfb70e0a3eea40cd0650ffa22c43d881270262) (ReplayFast.packedGroup 6 0x381c1ec8e10a6bb3d7c1ec8f7680ab01549ae543b822a50eaa79c13101f553c63a0861097c30b545f04c07815e13a25afc2d516bd0fb628983ec9803301c22c8c00a9df145c0a654ed90d60f9aa75c351026e0a341c254e9871a0f4aa73c0ff2915539602983aaa9c70b141c254e1816648aaa6fc2990512034a43dc87b11bd53760af830aa9b727c44f3844b13d15036a06805ca6c7003c9b154d98a2a0512a6bc3d90c7a0fa2a6ad3710285534e1ea94d18a2a0f9aa67c01d0311019603287c6a99b1ca438f8f82a9971cbc3968564a993129c350873098ef13745edc35f0eb92ed608c808c967f110444a4b3d948a297c17a8a4e85ef2cfc17b8b3d05ea2d0217bcb3f05ee0bec5ed4bb198ee2ed42cd8bb097fb07fca324bf797f62fdc2d08bfca95f0f5c27d83e697df15fc0298bd988820eba59fcb3f17b20c045f04be7a95e3ad25efd4c917de2f7c17a8be6a99353245f082fd17b5532617c830317b1531e015928d297d531605880ad0045530e1cc94c1a39a0f9aa5fc02b00b952f6017807ca97703f425b54b98a8e0e628d0d1a1010152de2ab87fca69f00bc9a754b5816e008aa59c3d10af6188a636c585075d31ae05a802295d73abc2a88ef691fb1b54a36870b10fa23f2228caeb08a22bb42278af088a3114c2288c7095d731ac575845b18d952c627d83d707d94ebe8e683e8969717b45a54e2f837206c471751a5986a3a2a651c3d10bfd23de34493ae8f671ecc47b4c8f91c2231a642c59f170531ee41488ec98ef169c2ce8c7a986b00bc8d24c278d721adc3104b05994630d417e8c26912b2c1444a8c7708a211346434c77990a115c647489588b222542298c8298eb16b48b54baf975e31dc63a85a518f931de2d185a718ed2ebe5d98bb50b422ebaa57c4311d7552b62e683d90f5552ae093842d09a14f1e9e387c8a003106480054a988ce0f5c3e854a788da040c94354a5a38a522aa51c7c70f8a450c433839707ce104c27884b6a943068ca4fc35b046102e605c80af00dd52760179428a937447c24e549980664e8aa4bc1190402022aa4ac861108547d68fa80808937221424d538d87b610c49c65493883252461cb8885092d523e2e781f6a91b01041d051d18a0e10648e8548b805e01ea901c1a9240552263fb885aa83b11b4a0e5487832216640df54858eba1d5c14486630d99520e2de8b08a903068c2c5514d8dc613648a6547f804647dc0ce82a28dcb1b9437383d2a8fb0b34069434986921d12a3dc00f0032062aa3cc22103e951de23387cea8eb0ed402688caa8e71b7c16e5471863e0e12a37c053012551b636a8744a8d719843378426a8d30f1c43483e8a8cf192444e54658bb6180aa31c6e30eb513de23384f6a88b1f1c3e29143223a51141cc546188f60f4aa2fc3d90c6a0fa2a2ec74d0c4d516e020945991de18d4a02889ca8af0434a0188b4a8ab0d7c3af54538a1a18e41f2545188224d02a27c5cb289b1bdc301544b88224d0a3a4c0370e9151268ef84e706be1d62a23c153032607caa22c0410f7221449b2c05d00be0e8c15a9364a887176c2ff54418fee2072a1bc1bb286e1552a1fc47b09d150f61e88600a87712042585439a1aa50de43d87f2a86b013c1bb54338d5a461c1b854318a2a503495c542fa85650b68e288b4a857009ca14c10d00f5509e8c487b0a84b0f54a11c51528431ec4a06d40d07cd507e24080f8a83b0f2c88f8494a8371ad42e053418c0e18043729340a8330754a0bc1ff04a94c260a89308a737119c9cd54158cf21792a09c46d28231eac43248b58a1e0f9a3f7c6410b9e15242f881610fde22d2a07c86507c950363e0886ea7f74fec1d1540b836a438aa04c723095d501e42080fa82c305440b0540590a621a2996c5db045622c49968600a807471403d50e5a1ca01f2a00c89d27ff471403e53fd88da1f429fdc59922054fe628e84b2a49b0e3492653f78a8e190c3e653f5805646ca9f9c5db0c494efe35393bea7e305441cc93ef8ff607ca478c8f10f9d4fb61cc93eb909621343f687c102c2002402f53e980624f9e20c93b0a7cb1eac9e553e380524a0a9f0c43109994f7e01893daa227444c0b053dd80564f6e20c9287110a0e5a9ecc34510114cce1ee9332a7af1f0402f53d5a4364f4e0998090a7a314cc33f439b806215441cd53cf8b9e1eaa9e6c85310454f2e43f9286a79321249e3d11f250d4f1620c93c3a50e21fc44190e72286037c0018396a78321141cc53bf82fa09e29dec74d0c414eee911835b24bd4ee609a9222a76f173c0f9535581f24d5407a53b583b606229d8d3b1072d22de02683ad116e0eaa9d9c115010d4ec64429292a75f0ab435653ad853a08c29d5c7fb07314ea69bc8bba86b31bbc1ac8758a74f04c491153a590fa1c229d1c20501114e8643c8854a73f14ec0ad539d8fc605129cdd11f07954a16942806ea50f10649435399833e14e40ad53978aa243d29cac0bb088943d62e690f4904b0e5c412845e9cbb073c72e527988da4dac27c90e724f14e4e2e7912ea7230f7c3d5538f8452025a9c6c0ff08e604ac266888d111e1f5442980df000e0e8290dc0912436024a9c5c35505d14e260869272a70f08b411782a291d7011c475538582664e0e09a82a2a4370d6c90d5381806a011c876537f881a48aa9bec21b01254dee9a681f6a6e7)))) (q (q (ReplayFast.packedGroup 6 0xd54178559386aa1892071d12d21ce07d40f883c90016038aac8c87d11bd563e3549154ab1b14fc9a748cb8762232aac3c69d2b0d562e1a88384ab13193c1f4558785821b3aac2c2c10d3a09e2ac1c7250c0556068db87f0aaff0d545d2557d8e5e180a411d143104553861c6838f29c155ee48e8022aaf31e3487f51c3858e1e548e155778c7a0fbaabac2c9054555ce5e28bbf00d955c61918386aadf490c24c53e188ce4f82ab6c03504e2075c0c1556b847e0abc12055698232553aab3c115011955960a89100aac700b403e55618b06069aaafc07d0f8a219ca6b555d8e5a19faaabc47b2aad556e24184e685bf0b7c118555980a6008aaabc51b09d5553e01b954eaaab143c1f55553806e081c044553388da0b54a99800b2a1d55461b3810f1c8d553e103808ca8f31754a3c554d90d2483aaa5c2bf04ed55260ad8022aa57014c436952b11820f243085547809a01c2aa2c42d075d550e1e78022aa8308aca37553f801e021294fc00f253d4d4e0149352aa7b0f74a7a553b900a230aa9cc3b3009a0eb2a9bc33f10114b9e0078088a207010488192e711dd1f663ec9535a22e07daa99c2d50212038aa98c115209d54be15e8276a9e31754a78552d8ac6156c33f552b90da21944608861099e132c093842d012e0ebc10d856f0c2d54a60c885798a5e15e2a93c3250e6d5496029858507594fee015886710ca21a4422884f23124fec1cc55238c9e0fbaa90c5cd0ba64bf2a8fc5db28c249ac1e954b9a75e52e2a8ec55f04164432a8dc187030a0564a8cc2750cfd1f3e2e782d507961f3c3eb911701c6002ca475517841a022aa8ac3670485544e0239284a5d7010421892eb0741413608784f908ce4132a88c10b0101543e873912d01c248dc0f852758c92173c1f592750be154360158396a50b4a14911550ba88e1b02a7ac041074552860d7805ea4af0dbca7744c581fa495a065c0cb1eca52842628f5907b6499c7bb44c5a9ea3844066802b01921314747950b1efa543479d81b900c61ee4422912725e23e048a58f28aa1b00ac3a48f2925e206d442687c100c5542e06480cb2a163d92262d4f51c220324066838d01963d94a8580c9005652847be950d1e764a247c0950f01fe3c5424083d30bbe1312a87c0c9005601ec9a787c72312018c2d189d2898b3df40658f65294203f40858f4b04061cbc30384b509661a9420984f10a36148436488251eee1d5c7c284c50d7e2c9aa86c02b0372018c3dc87c500f9542e1d889c6aa13145c57654f581963d941d983f487e7146c1f954a1a9423d641ed8f771ede53d47089223024e04c478a93c582060f149e24885872e221424a54f580b23dbc06680c9084610644e454a181963d94a7a83b32941541e05d8440aa03199421454f5a9ea3ddca808f6eaa07157c30355019c22014c1e39503004a1064a8083971d1e212c01b91171e52024ca82c21b2541540e20c950100560e5c7478849010e447c07e9292aa03106401394ff872e212488f810d252553f602683b300de0eac05991e8a9f70434a7cc49925eb4bd444454f787620fcaa7ac0cb1eca3dbc211841929420ecc1d88e111efa00ac1cb884910f23844066850b01922bdc231851f0d7e3e12a50c0cb07ea3d929aec0a3082122be28f83f0825300cc04440cb82523a3c4578f3b01960f547ac805307c20f5c9ae88bf0126086ca50851507de219c436884523da09041b38f4b040e0834794911b1f015286a7a94a1075d53d626d93d98a2a28a2457c0cb02523a3c4578f81040a28b2457c3e102523a3c45794f501960f1c01587cd0aa23ca406681fd235b03244de48af82523a3c1ea8f5907c2352c01988b7076a52647be88af1f0121ce8d6807a81970f547ac805307c20f5c9ae83e3019621ca88ec3790499353639286068197032c0948e8e8fc30de40e8825481970f547ac93d907c20f5c9ae88bf026a04cc0298d4b1a9e032c05f80c91c2200cc1da806d1efa072c3278f3a81970f841eb935d07aa3d6445f81311e2a049c1f183c7078a353420984191ede11eca7b911d028a1f7c3f087d52312037c003805d0196384288ec0fd0202021c25a8f4b006e1cbc794911d1f0153de424884d24a61f040a280fd0202021c827808b1e9600dca7a82011e52018c0d78f3a9a9b35344248396a7b300ac0188e111e520ed48a58f7d0c823e026a6d25310f205140a584630202040c1b086bd0f0a3d2c7b78f850e4e14743d44d4988f61474a044873875622fc26d8a66825321cc0948e1092074f640fb4873804e01f43e288670f92494c3e391890f96445c1ea8f5900a635246a6851501924ae41f78063001210d601e803f05b30f1c0f981f7043608dc1a280971012049c157814a82530f841e38c3501970f5c9ae83d51eb210647b7847b082a1074209838d078a0f4c4818e8f005e01f43e587c30f8e1f2488b90e710ee494c0948f81019612d42fd872f1e96042c4ee40cb9eb214540268d491a9a03f49be80cb1e2a055609888be82530f547ac8515243e22bc32490f71efa3cec79483b52701032e0f981f50016054c0aa82d905b6037c42f87e5025221cc142843501961184159814c92074e9c911925f209e3c54093821b01fa04644818f4a915f0f1c2a394f7228e448ca7a88ab115e44b48a18399000a0f1c7f7925ea9ef19043158f64a9eb) (q (ReplayFast.packedGroup 6 0xeac05990f30a7e033c16685c8a3cf049c8f356df82024942b6ec1352b0308bc46a5487a3c64e4c74552af8aa2478c2e796dd21e543d609892af01f51d1e31885cd118247b48f1822121ea17cc30a8613047e0904ab587472b02521ab6ed1170fda058411b92a0adab11b4b6a56db843651bab6cc2210c295b5e32386ff24c349842f956d58206125ab64cf4105da5b229cdd39b20995b4e1178135012d5b461b78505029154a6ae2887f209949d6236955522bb52b443242678392099a40ac6490442205493a823f2ad654a48ae9486ad9f045424084b4ad9b044c10841a78b02069a461c22111855b2e08082d528f2491cb3344cd825611cc26651f9a09a1c148fc56c982021f3a406c36702020b5412080e310195b1e37b87051e82044c1038336a91304549cbc48101ed230eb4088b3272d205611085cd0c620f7c478861308de11c445c88c3237e442c40a93970be24404ab5823f0a9e150c0a99489037d527e45f949f28dd5b16110861281db0d5c0768136ad87011c0199284ad83044c09b56bf82160522b1bc5db2c6d5af61b58148ad773c9478e8f23268e3ca2b5cc047006a47dab5bc04700a60efab5ac229012a0d441284f0d81fe0434786416d830205b2b59c18506420952991c01126455ac612f826303155abe01d932b253d5ab65e983b10b155aaeb3296ab01f146060859180ad57028c9a153d3809e4f4ab54c131254d5a9e1c683bd122d5a961e88602ad47014490d56a184520252b4fc6b90d765a7602983aead3704146fe43ed87b218e41f65535805e041416a953501015a661ec83d7214d5a5e31a8639215d5a561ec83d51ca15a4e20c8d36ad230f541eb8e4aad1f080c3978606ad1b00bcb45d3ff07d15a262a6815122255a1e35c83ae839751bc11488bf2b6e011c0f081dd039601a41d683ab0ce202ec86f41cb83ba0784a378229044a22fc1c695b7008e47dc45b963f075e1ae42b381caad0b0ee40385683840655f2b40c15126d159fe09384d0acfb0f6431a83e4acf70f74a46567987aa59de02093faaceb08acb39c5db241959c6b0994aeacdf0f5cb36c4730f554e4623385d5272159ae0e8964c9f7311b42338fb8acd3011c9ea566788e604ac07055cdab9a1262b32c26504c203e2065c3d9019542a628185192151598e048812d243559860988090acbf075c036531d89164c72b2ec53f0fa5596e8e683eeacb30f5c8e8565787a2181244fd49d021a1f14433889f2aa95956351827aaca72014437565187860eb203bc07d07b201dab27c0150042060ab26c2710309592e33186730ad1592602988bf2c7e0ebab23c051012559161d783beac8717742c55641823a0cc2b1fc6bb01760a8ab1ec33301ce0ceab1dc72528c5506e35c941aac67097412d802f00fa1f0c006803b2c6558e601d8090ac6f15fc8bb51ff849e094416181ea90e321c44324c6b87be47fa0e5c047039601a4635563586f20952b19c0930436096412d802f00fa43ac0f85631805e584c44e562f821a4d3ab16c399239a579ab15c8672c51444e0189112a61300b4984523f917e48faad8d18b2b6150ce11d9432a5d70f6c97554f187be53c2b14c3d5116951de1eb9476a8a70f64a295279820649e2b13c02b257143f61db90fca2ff0ab48bf55a38eee568aa88c0272a2151c615d9470ac4b00c4978562380524bc2977c1ff25dd027612e809cac430d44a7155ab8b2a56aaad0c2ad2b411d1e1a18746aa531664a945473868e51ca44cc599113115662f08558a3bb1aec8ee51998d324662b0fc5d503ed2a8654f8a650ef62a82b0ed61307d1586e13d818491eb1fdc47a56198baa583ab0bc48129d1585687581f6a1db01341d990ecac2747341cc55358f961754a9a561187620fd2b07c25904b607dab06c3b707e9582e1b78240ac131cbcafe5607805e557ab02d117291d580e23384cca78f04349e3949ca31f463c31054b98c8252e2b00c041297d57fe1ea94f4abfb120408b84b4abf7083404455f98bb6188aafbc4ff08620f6c26650ed806a43b2afad223293e497aaf9c6650d3216442e155f1859a1b32af7c3d929a153f601994fc8fd71fac3ff55ed88324a4aaf5c4a107a557a68698254a5cb4b943e355e787ae13d41f355e5882630d2af1c46103521af42e44b4b96962d1aaf0c03b2571577e00492b8abbb119c24c540b82a21534a0555db8f6a23b438555d987a647ce1c791f2abaf4eb409b55d5824e02429d4c1150902021c00880152751574e01591d0aba31ed447655cf84161812ae6c3c507cd1fbe01487ee9503274c2298a80ab9727342298a7cab931a6c36455c787b218bc1f455c588ce0f6c3d555c38c46189c1af85e309ba1d6a3f7c1b50fdd570643494d0ab7f010499c54ed892e0f5c88f94eca227444c1cc55bd8826236a9ebd3d7109956ee2339390ab73190444e55b7808e238aadac31b262d45fead0917f11ed433e1c68057219d4ce61ed9338ab6702cc06755b18eba45941a98336ab5f18741e955ad8db61c2a95bc68b0db617b438447bba56e1eeaad5c1930c1a1b02ad4c6850b4a569e15b86ac905320a440b55a58e16566eacd88f2a8670abc2d386890f0a50caad1c6830b4e1ab2ad0c68904d509e63518278ab3f1e6c16390feab3b1a5c364559b903609b2accc6db05b9565e1ae875c8e8f1da436a8746ab2b) (ReplayFast.packedGroup 6 0x2344b7687a70dee3d742788419278a5072618c5cf0a7e150c0c48185029e081c0f98f4105da2e94b6487ff10020d9c08082d508ee450c4299253028e30c422786c0ae67190caa6571788e64cc42665383a70e025c0d39382a9b302cc74247f981663d8a0e7c0cf00d902ce05996e30ff2073aa56c46d29594eb62228894a34f497c8d380cf1b070a649d64d7f8b9e43cc3e688ab000a44b49db4d638aa2444a612c35106460e025dcc6790ac929fe20c88248ff3536453f8d630c8219146c187f9244602bc6bf47f982ba5b0c035805924464eec0578137088a033ca9882a5057e0b3428a852508462ee40e187f911ce3094643c4191e65309664388f71849360e6b1864514fe53649e993a7019e360c16682c50a2a3cbc1ea8f3d0e9a1e8cb7686f71e0a3ccc2e7841928395bb63a6851d0f4d358ea6c8d632dd9469e14591a69ac7536453f97151ac65c5ab97c30322fd5cb62a896f0ae2f145479783d507ca5b3643388452557446c78c4d6383b6497c10d93d30066145479783d507ca219c8df8d630a7e43ca6c1d25f27a64ee49554d63a2162a0606782bf0312053c9db4a7fa9b200cc023806d00de0ee497085b50b7616f454086450c5e358c6c19223017604b4b668551152629fc22989cead9b5c947ed8fd51f0e140cb9694ae9b07011c019806f07724b846bfc03303c6413cb6680889ac700cc023971723ee360c6bf83cf27792a06023803300de01b42de85bb25c2358c9dd8e5d1502488a04fc09f00452a0605d8a80ae5b10c4432886109992a065408a96ae2f4ee49e98e5c9ac747dc6b18551133953663249717241e02fc911812729b15ca68c186acae2f5ca43249717008e4b84b8d9726ae531924b8b8033008e4ee49e997292e5a0f1c1ea82ed2e5e3c74b98c0310aa21f32b97c2f30b26057406790d9057e0b3454b8a4514be0dbc8bf572d808e00cc32493b927a65ca405f9223024e0fa4a6cc86f24c65362b95c25f04c60622b94c06d1cba248c8fb572587aa0f5c81056e58a6a0f4a0f1d3bb026e488a0e7c0b32dc65c94b8a81db039e078cb728033008e488c9dd96c32e3601ac2de85150a4a2a2c48e91f72c7e572ab92c0b32e4a5b8ab93c5252dcd5c96b729223008e00cc0368127017e5364929886b295e3dd2b72cf392dca5c52b91c63d1f015c7e1ec83d52101536682780fd29b15b96b6193d3277200cc02396e503b63974035971b0cfa19a48fb922b0842246c482844d12315b96911812727a6164c019804700da5c7c0ae96e5019e5c8432880bf057e0b3428a83e710de498c0a5823b06ce28548bf8a04ae3f5c6cb8f972187aa3d5ab8fcf271eda5c7601891d0ae3700cc827808902320842b72d223024e4e9cb7257198ae25b12b8bc3b914d55c561dc96c2ab83450cae057138ca2582ab88d5f7086211c4360570f8c9e5c3644e970ba39a5892b84c29d0516033ab83c297026d5b8eb718e8c8d830e7c1d08001008a0e641cb86c10d221054900570583ae071c151421f843a087c14256ffa236450c43494d2adeb00240f956e3adc639fab74d4af1d755b8eb7180592dea164c32496ff07aa05741f4886710da2194427925f04361d1e46091ed221646fc2e793b72e061f4400487472dd21852b81c5cf21e64edc11f956b0012054c0df83a30fe22284a855701815e0a8a40ad1ed07b21d1c2818814adff02cc74156f5adea39fab37d66f10c95bf642788eea75f446c1ea93aeadeb3a2c32496f481db02d407656df82565b7ab7dc2b5037d5ba626083a088031004757d2012a1502ce023838d01663abc019925f23ee22dc1da96e91e72497c023838d006647dc45b83b52dd203547bd8f27006206c42a68a11073201ac0cb81e70586450c4e78a5b10d20504a9156e9add2086c78c96f9a236212c88b96f78b9e4a82aa6c5472a995ba6324920f10ce46fc422911b27263c92aa6c5cf2dd200143e64eaf8166011c7578ebf1d62553477b9475076a3bf41d683d90c7a535c2b7886d11825b12aa6c0310c9e1534aa683989d5f02cc7578ea52236450c43496f71d7a51d4ae38ec0adef446c8a188690c82483a757c0b3008e19247579475076a0eb42b7920f10ce21b442288c122363acc1ec96c49d5f02cc3248eaf2deb151c90796f390ce46fc8794eaf8c923abca34d11b006215448a194690f995bc62e687ccadc719249078867108a4f2688d8e7c816702ccb7193c91e714f0e20c846d02064f0a9e4d6e327915bbe23681090f9d4f2692f96c3076a5bc49d396ef04363cdc78285472de63ccc20c846d02064f241ca56f38b9e55a48278f2d01fa0b5489180e311555bc6b7696ef8c823cdab76cf352962173c4338865295259bc79995311e095b8e91181272d860ed4b7196ed274e5b943278f7aadcb1454907886710de3c4c92192632dca529c7b656edadc6488c09396c3076a3dec3278515241e21bc93196e50a4a108c7b696eb883229d2b72d569209e5b947a456e3a4be086cb6183b5006a5b8ab74d39311664edab71c6492dc55b9e28a8a88adc7483c433886d237e442c8f696e2adcb03f492856e38b9e43cc9c993b70be607d4120823f0a7e053c17c81a9030e081c7a340b3816639faaa6d1432a995b861aa8230816702cc74656c58baa5b12059c0b310da521e324920e8167192401a804723c6521c1da81db00e6))) (q (ReplayFast.packedGroup 6 0x4624a8683990d224dc2468c7471bba1ad414d828f005655a446883810ca2377cb7692831b9d30c624892af1862404432491a6a5b34fd47f45011a72653340299011035e4b6442687c125014046a6b802b2006405c2879523297e4042a66d72129a14e4e434918929aa219c42293f5200530c6a668649241e1244a668c3100a621a48c4802b10ce2114a86841310de498c88591bf0c924e4a618c491299a4abc1428c311e39533695784912a8a53640648515241e0f9c1e38f27035e018c3dc87bd2216494c950821b04725332aa2d4d9295e483c328954505da5342aa2c1190a2a0f9c1ea907521061c9c6dd54d990d2462479394d5835e4a02a66c8d5024e052a957d2af0c9212448d3d20f005621a48c488672216032495c806300124edc10d8235234d52ee3248867108a4fd44688f50a8d31b1c2e051e78c922344ab4802b10ce21b4434886f108a47b48c492632a1a104c8f3910b237e192479f80532727032495c806300124e4a8f3c36723ce4a92a23c21b29a94e4e2e793b70be6086c11a86f7012e049c0a5814309e252ea957c491255e511c9c99468a88f511ca34d4d71f01511eb91886d23da55a47c08f4927f30d9c6be52e184422032957c49100564abc9fc864f272652bca6883d507c651a4a2382ed00a63db497094bf8afe0ebca44c42d14ff032453f54698056429485b907501921064029857f2a8a2092a23c207006e3db497085591eae0e3402996dd0afe47dc1d7843d086e099c9c18271030a158491c867f0ea21882970c02b20f60f0c064841900a64b841d5541d8d8617029fcd20f2727219c42292d9a7ea3db2957c037092255a495794af241e19447ba802b0a2a0f9c176838d00a647dc06492d90a3a3e0a96cc47b29d23e0c96c842d086e209491c84130e3e12ba970c42d10494abeab4802b10ce2114a868413255e194432792e11e914dc61ea804129ea017c98dc1ad10294b861b3886f24c655a46a18f7b1f0615649708f750a065b7c7898115090250ec25a879d019a1c4ca6680c9234e24ac33f822f01464dda970cf8308f648c428e84b1024e03f428a9250a55f00acab48f4906ce21b48f6824123cf086c8d3c86f24c621a48c480c90a2a4ae40a590cd80764dc270fc3692dad36ee23d93f88923124470782851bfd1cb639692389b1315fc1d747f38b9a17ca248ce0f0c921244907449784362032248ce0f09220f5c1ea83c510ce211488592430fe636241cb8005276e086c7048e051c16143c24b88d5020604c46fe4d89883238223f9c649078e219c8df85f307ae211488595691b12104c1cb8005291e1fcc23d84811c7e0b5470f4d89aad21bdc7018e0b0dfe11ec709851d095d124624880051b1136de382810f219917ae1e4884524860e542f584949b13219c88585cf276e523c3e8821b05a211943f984651c1252a42368e0b2d5237f23f9c64910ce46fc2e785f30dee0b4443792630fe60b5417f8dfd2912045409384b309e249423f9d5691c051b663a886f48923219c2e787d1108a0e5c32491bf0be6124436c86f707fa11941cc85430d22104ca5c886f24c621b48f6815d196e32ec70487e52ad212d425787f31c0603f42788367254a54540a6821d2df535fe8f381489afb08841204d278d8a1702641d447102b14bc98d857683c739fc0f18e8d0c9210061098a2c850b1924a3441e388023a340f1802b1d1e0f64a6b886710da21a442291ed11824624a8683990d22150c2e688452a1a442c8df8649044258649db81f52d8a1f442f9956b0482511c00486db067a1ac41fe94bf0fca030414241e38802057474680b3196632bc6fc8c830436535c432884f10da219c1ec86492e66078c40a4c839bf2535c432884f10da219c1ec864928de078c6f6440181663a3432484010436378c907802b10ce21a48c4910b2bbe4eda200c0b31d1a51bc049803b0c1210047418c318c922342200c649196632bc6f683d507d2173c43388650f5646fc885884f272643cc2f983a10746153c2a186d908011d1e015874729ad2346015889d0e8f509c43440b381661d1c6dd8d7d11a2224c6b648d19afa36ec14782a1008e497c10d973311a236da3a3c0b32dc6349c6a38747053e0a6c118925e91a3033c9704747a4be086c30486492d3e01643a388d1078e0f54b988d6891a319241f4886710da21948df910b108a47b4427911b1ad25534b814747a4be086c32480332d3e01643a382ed040e28b23a3c64907d2219c436886523da213c95291ed221646fc0ae954d21e64edc11f87470a7e053c0d48d89040e061a3fcc7390f45078e422911b237e08849c98746816702cc79880b30ff253640f18f1f1127446c0188c3083c74abc0f18047234e4b820f1d2af28ea234492f821b244600cc02381e32e365b0c2928423112611147af8f4f1eba13fc21884191905224e05780bb00da16f444a41e3824e00cc02381db25c202bc06782bf059a0b140f195310a4a35fc4498f5f1e9e3d749e2c4672bed35fe2e791e3222e07cc0fa814f05a2062429f8d7f0bea191c37b96c70f52423a957d25f04364aba468d25f04362344a3a92afae663d82468d25f04365c5446896f91e3d30c6957884a91a3164c9118133274e049c92f821b27761824019804703b64b8405f80cf057e0b341628f4f1a5e34cc78585cf186235fc3238f670e9a) (q (ReplayFast.packedGroup 6 0x1454a5791cb07aa032c0ae8f75078e164c7ab805328ea15fc61888bf09b6320c543567980ba59e4017948780fa1f144339486acf30174017807d0f8a219c7bd864f241d582e28a83d52395577e2e6862b224557463fb81ba90bf3d7ca0e8f0a86270d341898840813b027442f556ba1ee3c7a9b5c3db2cd921ce07f887326d555361c8815900455516b7b8f1eaa67191cb05552181fe3d7c0988f0a9cbb35ac6b68e5caa17046c25b45d38ba611c43d54b7f8b4a2dfaa6cc1a30b1d4dae07f936a91f323e43a2539387b24e4aa66c3d92d1952fe1ea9444a9771744a90549b85760a8a8d8c64123615236ad686db2ba152263289224a1d300d4874546780a60eb4a1dd46f0346527a24dc41909364fd2a10c84327e950761ef966ca81f187c2e053eb8b9a23c29c9c5cd0c254de6317972ca6e30f648e85365824e22fa957c5d528254aae29f85c0a53b141ca56862f07b2503a92dc21b2df1487611085d502a24972900c8672bcd45e63e888b89047173c2398823223517ae20c85072962219c2f594a8a28b0b1c2e0504da51e219a690c86929612626218898883c747741d740b3869e08c202ec0b303c6348402e8f309d5f0e64264d1450be9125e42795be840f1734add405d892e381c7b190111e3e032406682071e820d9c7af805d209a3d7202ec0cd040e3d047af8367019200ac02e87b90f6e1ef44229253072e104c7578f0b09020454a1d84b509e214ac3c7879d02962b9c2e784c909861eaa757c12b240101767a08f5f06ce032401592b90f62002401d805d1e16120408a8f4f071a3d041b38eaf1eca30c48ee937901e90176080805c840f0324ab48423040d171608085c5243a5b7a826c4f9209a043c8bc4eaf8c62391a02ec12b00ba050c00387df0faa4daa723d101249635f224bcf631c0e125c80880cd1e3e032492d84231d5e212492982071e820d9c94e8e46840f081c7ae84191561391e7238f5ca4b700dc9d98f0a892f381c24b8f62a40304040a151ef8b5a0eba24bd01123de125c78f51ef9d5e212488f94a71eb93abe9fa8f5c892f0324015847b2ad23d041b381011d5e0e341e985cb092e1ee43de91bf108a494c1cb8143029a104c09384f1095e235427586f70c3a17cc3188f64892f55a47a0810106ce032401592b90012125c4258849222e494c0a1812711aa200610d93b6892f0e64003800902020d9c16a948f10021f5c92d80dd0612049c2f6849711a93abe0158eaf109a1f048f3c7b11e9d3abe176802b224e0e5c1cc854f0a863d3c02087b10f721edc885884f291a0e8c35983fb1e82173cb6482d5291e11dca3c825b1d5d41762bd8620a07317341ee87aaa02300ac88d8551035e4faa7eac1031aef11b49ee4d25a3da35f2690c1e31d09202652f8a9b08f30d4c3ae43e3aa1611c4900428581a60b3453641e38166078c1f180cb050a35dc23c96cd29a111e61428d7707c611e4690886510123cec79993911e693486a5783e90c5e40fa404cd77050a0f8c700847910ce21948df88452a1a104c79d862f0b9a202408a848123de12d2404c5cd1e6a59b4782447988f238044048867108a4fd47994809916a0fa4317903688f33804a68956908f6123c25c802b10ce21a48858845231254341cc854f0a864abc1c683d30b964ae420a80090fa23cb46908d2503ee1b8416a847910bd158601594b887c70a146bb91e707c615847ea802b101259c42a88f18901340447ed4561850a35dc8f383e30ac2014c015880920720f5c818850f291230c281cc02b0a2a0f9c2e78867207252a47995039a3a240c2404c28507c620247eac3d71e692026ab491e7050a35dc1f1856100a6182461894d1085a00ac43388692216462443b8f350a0620222b0d7250c1240e4a68802b2972219c422911b0ac23f5281cd7250c120574a689725005652e42b08f2e94ff52bc81845618056219c422839910d24624432884f00824d92262c8990322031c82e43e3a3ce35dc142856126e2014c0158c31085a0f8c28a84c51096450c88b886907de19043228a7f0192209420c9033207215fc3a6862704365bda53fc02b14fe3f62262d11b2a1a10647ec43e3805611ec95588492286494c43494d1241e19141f18f3d2462147409380c9104a13140a25371a726446c8a1886926e253429c9c8d11fa915868f38d77050a15849c9524d821254ca2b0c053005630c421685610a2a032464388248ac310dc21e8053006e0e348fb96dd2d3e11ec92694210a2a0fbc3208645283a158479b541d9e6e3cf42bf826728395086ab4842d0056182443388692216462443b851510133cb46908d2501924ae40318461001200f401f93b7291e0adc1698808a727479c14292aea6e30f5479752af91a23cba943d287078a47428f3c2851c01469ea4d8848a023570488d4dd78de20bba6bcc12b08e6133a6bbc2851e7130c61d583af0afe0f0a468c51500560f54a1047478202171616a966689230f548e84285892230c435c828f053e198433686b52d3e1d1c14288d103ca15ac6b494672cf235dc1dd85c491a31244618969f0e8e19244688d7928ce47946cd4d79ad3e52ea468c49118625a7c3a386492d3e55a417691e707d11d1e35a866d0cc20a7c14786b91b461d1c0f2856b1af25c3c2e08dd68e8f00ac0ae874711a23714b14886710ca21a4b3c8845109e) (ReplayFast.packedGroup 6 0x5d2c46a802f00fa1f1c8c491e685b300bc03e87d30a7e164c1b1974b10be3d04093802f00fa1f2492987c723121f2c88b85cf2c1e43dc16c82331b6610d242fc1d50f8e46243e588c10f86164c119802f03f65c54ba096af030a097c7af8f6710be36a47b28f4f0afe36142e0485f9a6a3d7c2e7885f0c5a2064a78856f244d0d8e01787d30a7e01f43e391890262049c2c982332e9649f47a0810b005e01f43e492530f8e46243e5911721ee0324b13928125b2050c004803f055e0d8c0dd87f1100e088cb0c95351aba10d293ec1d503f649f4b57956123cd4b66017807d0f8e46243e591172e9149f60fd9715030a097c69a93849fe702acab54da9805e4d826d2c0ff005e01f43e492530f8e46243e59117186a0324b139281082a050c004803d007e0abc9bd443582160324b139281028600f401f82af06c643ba16cc10b24f904ce08b8bba815702ac099973b07aa3812099c0ab00a6238c0179446815700bc03e87c7231202ac21a822b1ad21f4c29f82330b2600bc03b807d26ea02ac3e288670c8a52bc87b8133086a08ac0ea83bb0b920b646c2c1fb030a09341be93269ad3578404b42d98d7a049c017807d0f92494c3e3887723121f2c88b80c90a2a589c9408461243e472c0a28009007600f401f86b30216361416c4435805e01f4119859300ee4dd46d48da5005e01f43e492530f8e46243e5911701921454b139281243e472c004803b086904ce017807d0f8e450c7f88feb2e963fcc3a686270b0204cc91892d88267359c6b4813502660a8c1bb86c72dda4b620d3c051034d5d16082974281571f4c29f969f00a602ac0ea974b2ac22354ba2974f8a2a30c606591ca815700bc03e87c510ce52bc029969f0f92494c3e3887700ee1f4c29f90f72e962354055857f1862189c21680bb06be13946b880c90a2a434c230974d8d7a1702055c127201a04c4064851501563e52ba5c02f00fa1f1c8c487cb222e086cba4d3b72e8f0024b1357458afe30c431385c101760d7c2729135026e1104363867d10315d0e16a948f00160372b66d0e72d9a025aba0c37d04995cfe1638384ae7b1d8c8bf573b8a2a472a322c64524491dd639e92ad0ede1dd454547f98cc219ac35b87f8ae73213ca9e5737a83a21923e6c5cd0a8e18ac3e65735891a0f4aa10d39128415cc616692c8a99b18bca66572d8ff65a02b92c3bf07e95c8e37b8d9aae43151c7b0571b88e604143e747f38dfe1fcab8ac1fb2cd55c46460886d2b8d125e24b93f4ae1f154475750158aa2151c80a48fb91f617c2b81c6750e615bee02a843d075d5bd620992dd0ffd207e40f8f6aade315442a38f24adc71adc31356d788ce1252b68c63f0c56406ab66c12701b945768ae95c6862f0c5c07c56c9a712401aaa2c21b2a895b1e88d8f1ead8710647a856a9a35238223f9c62d0fe559e62a8966d8c5a5bc2aa3c867237e17ca892c513243d439629f912491f700bc8724227844e23ea8a3c5cd0c56451aa99c0771e5117ce2e6862f0be554862e6862f0be152fe87b8dfea91b4c7407d51cfa39e0fa271fc5cf01c659b471f544780ee3842a22c3b52a8d46a60178419022246a29c1c5c90b8e14cc2b55375805e52fa9b0c3db2889125e24b884281c70b5408280e325e54a9614580d0a2b703fc09596d09b3700bc25784b3082603f48d44d2f8d5e1ac43084a878902045c25948018a420fc2360d69f1b350bb628d9374813358948e6967c80bb026479c805d01320bb401786c100a6320c03b88011e6a3cec02c8515019230c406689cd09b622fa400c02f251201dc79d8f3728ea3802360d60b1e5d17a6b9291ca80ef18bc03b42ed81323cc210ec53f0f59026654380991ec506360d780652ac5026602e802f150e026403e87c723121f2c88b8e070f624ae47a78009100251ba04cc05d01321f4a061c7ad2ac502665438f63150e02642a88f1e813301743e9805d150e0264b3c802f00fa1f2c88b91ed23c6150c2a78c35083210547b28d2f1a6618c4110915b254a030a04cc05d01321f4a055c0ff02890266b3c8547006a011c543821d1ec251d40ed85ed0bd2191c02e8c35083200bc03e87c722861f0c430884f0f9620d42a185470a7e182454380791e9e34bc6998f5d1ece0bb409380ab2a4202640c642ed8f86213c3e59117012a48c410d8f5f2dea4ce210ec05d0a8e00d40238a871ec251d40ed802f00fa1f1c8a18d331a5e3d3c61a87c924a61f0c42787cb23da478c2a185470c12456c10e8f4105da511c37d844d0d810876017807d0f8e450c6998d2f186a105420c87c310c2213c3e5911723da150c2a785470c120bcc061821b012e049c04c80ab2a41030e2e79533291a07d204cc02f00fa1f1c8a18d331a5e30d420a87c310c2213c3e591170a86153c2a3853f0c12049c04c8f5f01570f6cb884099824e34d46998d311a5e04c40998f0b27060a941388189029e4edc9b0821d269a010c04c80c3086602aab3cca871ec5511e0858367288e4a92aeec4f92bb906367a08367031a0c2a874c04721d1521e24396a8950f0174017948700ba00bc03e87c510ce1f1c8c48a872cf201e4a57851523960f5406596c3201641d4a3a94d51cd15b0e7ab805328ea30c445f84db042628a2641c3d709f6472a543c05d186a00bcb3c807d0f8e450c1cc86910f8a219ca6b87cb222e))))) (q (q (q (ReplayFast.packedGroup 6 0xe64178884d24b2020407e827d067136a61d7838d1b52162ab24c47b0a3a5de26d9c5fb0e2e1ca46d983d3050e47ca89cc8bf0e5e5dec6cd813707a20a3414a90a122725922bc0c20323895df605d83aeadcb1cbcb72485990b258a2bbbc10d1ed15dce05781368e7704b439d80f8a02719e42c54a23a4be5df4bbb9773270201dc01795b700ea5dd4511807d1416080c3e38a6b22860e642d1954b1482057caf09012aeef56dc03b93812ee6497c10d97772eca080c5115765805e5d92bbfd72d2c495df61228a22aeef42747fc972d2eed5dee3978a86aef31c8c6cd57779ff2589484b577380ee56dcbb982252e625dd2bb2cb4b21d73c7c8758f64ae6307842e3804700e2005403a95b7012202bcbb280cf29ca5cc2bbad74f1ec55dce0f08d6f00e9557626d8440a1d7020487596808e371c6caae577181f603d4188831904a942a628790a8aedf03fc784576d821a3d72bb5cb6516f61da45be51618cd64582bb4c7332ecf19942f25765815e033c16282cd04aa17242fc83d30816138422057638902046a6b7c047012e094c63cc0af21b12ec60868d6e81c32ec463e8c790b3e2eca06ec0dd01c2002c1e481f6aec304347b6575f88323db2baec10b1e910c5e0c29323062d5d6e0e881c50545414e085810d20a55d6620c8f6aaeaf214c3ff5755873214fc3035753821a5d048d5575183fe5acaba6c3d507cd5d2e0039338834351fc0d082a2ae93042cba2c10d1e855d0620c8f5cad6707542af96b32a055c869c48f5caddb176497e56e58c0e5a94b63d4bf09655aa6a7483beacd7181c300910d04aa093c2ee959f2cb72f4c2e0560f878a0f1c45655e187b25ceaab5c2030c0e1cac9a044f78e0213daab0c519239554ce25a89dd0bf60f4aa78c2031a9953361e884b4a0cb14fc83254bf81fa5632961c51b2585526e07f8fc4a8a3068c2e05447a87a51429bdd65b073149f6388867ea1431cbc30247f38cde108203bc02f015601dcadb87f30a8e1f341cc884d24b20204540c10b1e951fce05590fd24be086c91195b7214200bc93e810b01021f2c3e391e3222e450c1cc8397223614fc3f9803503a623ac0578a808fe7404c80087f320b6405293ed0a100ee3d1a87ed0a100ee00bc9b08f41021602043e391432e420e62850c0ab03c2428401a927d076e43f403a804926f659742e4537b859a033a9bacd73049e09541a7837729c549f605590a1006a078403b802f2b6e011c4759445017e4d845a58f4101021f0c3e3884f228621dc1cc853f1eca3d3c93e83dd1e1659847af84ff08620e7c230856f2e994d8605595b72e9d49f601780810f86439c3e5911701c644f4ba1522786a618928d0c35701e9428601790a1015601dc91391a107ea3c7c913c0ab2b6e00bc87b9532a34300bc1db96c723422d2e0858f4080ef1f4c055807703f623ac29f927c80ef1f4cb7880ab2b6e00bc03b9227270207ec1db8b4b26c214fc7b2966d1ecd4d86055922703f623ac93ec0472cd6033c0578090a44f01dc05582f3005e49f41cc884d24b2020407f960d244e3c7a93ec0ab03c214fc9b09223076e49f29b0c55100ee3c7a6aec11701f20c6cafe40778156078401790f70fa601dc96c81fb1ab94b66adb8f28a4fb172403a82cd2379489e1cc884b222e1fb4913442b8d7e10aa913d6f90b9e05440b08eaf02c6523c34782a904da1b6c1a2882905b9171e35c86b50b8d47161be82549fdb0bc41994e3f85420a3c0674d7384be098c0c14b4b86fa486242cd1c5293902ae94480aa8dc311ec176914f07225b92055c85f1c1a2d2c42f802f05b202043e39143073214fc055922685b3042c70140ab90be02ac7f6961107ee146c2478b4b05b2381442c821b04561b84708485983aa02540498253001e00640288837809e0d446b946e1805e02043e39143072e1f0c81c83fd0f96445cb0c83dd0732150c2a7884f0b9e07d49db8e3f0dc200241d086b3106e4ce442c4b4b90be383493e8fed03f6217c01781d504aa479c5a5527d90be3834055905b1fda07ec01781d504aa093c115927d169702043e39143073214fcb598b4b030949f67f6885f005e0b647088e130a7e59b2913d6a91c05479e0868e08a013042c0868e3c96970c7c5a542d981fa042c07f8dfd1c0607ec16c4ff381f2028c33f4fed90be52fa7c9d0d3049d3c460da81609ae7506c6b94db39b4a17045e983911b5314dc1e94da5a1fe1b3434d84b49b0b004400a93769aeb0de412946458c8a589a6b9c4350311357629f8a2d2d6617b45184d3f821a3c8242fc02f00fa1f1c8c487cb222e4ae4322c00900764df49db443584be526a16cc48103aa061499180f9061a0952055d28905b202ac7b042d981560b649448e0c85b302ac119802f299a4a2403e87cb0f861f243e29375222e439c88f886705b25d2c32294af10be34fc0fd8435024e357221ac8d520fe41cc8259231021610d48354d3f805e01f43e28867295e0b643e391890f86439c3e591170466533494493750fa614fcb578097024e34fc6aecf471ee65d140988f109a7f5c5469e8d3f1eaa3dcc113938490bf53349448f7c844f014c0e28226886b143c1b1c7052b990b66017807d0f8a219c11994cd25124dd43e985430a9e43dc8098d751ae63fb4a5790090b9e08ac46a8127026236947c940ab8156381c7f980ab05b2) (q (ReplayFast.packedGroup 6 0x8a403683f7015e20949d493a72df200c49c64c338a9a42aa412c11f0a3604da23ac15d08ea446c42591172346551492f447588ea08747b1821d1ef6026628a809888eb05740f084752236212c88b91a32a8a44e401980471ade01b223ac21d24be086c1148f63227200cc02381e100da164c10e882527a6598406782a5059a14540a885d51e2635146a083d92d02313c92e91170aa61514236847708ea21b43da8f6d07da2374a4b8f830d5a3d245d2851d05aa30ca412c3d9227200cc02381e100da02fca228031043a3dd47ab851508621754b8b88251e2654c4baf538d9eea3db4baf93b0a70356dc0e58e8ea6f308740e58e8ca34700c49bc5139843a072c92f821b2df23a32829c5d528393df69c88842989f00c49d5968091e35dc409280f4843b52640e595b7043a497cb06821b189e3a3c4788e7c989f313c91148f1ae5a3df210ed05304391fee23288f0843b072ca4c821d2b6e497c10d8e7d00621fec894c3972193106474350a984365a0210ec21d20a75d440ff9381077251bc1128229227242a210ed4990396087473e4db3839639f210ecdb3090252640e580472b6e497c048821b026204b410e90529efb5894745421dab6e072ca4c925f1d1e086c01896811efa1ffc29f91432932072c1cb841319b2497c1129731076a0784b35941b008e56dc10e921b0bfe12bc2ee852b17a651a26d9d499039639f4adb81cb2932497c10d804701224324829847b24be086c89481e1044a52640e595b72e620ed46d9512980625a0cb4785cb0a7e4fc26d9c21b02363df429f966b283644a42ff87231b6544a601885cb0bf64a84b7a84b4a19308a410d9499039656dc09b80af219244a28c0c3d907ae3bca894d5b70396526410d9052a193078403a83b50fce39ec0a88e8f0baa49742398e88a0a73a2c2a68f7d80620e643fdc7fb1ef940060808ec69efb5a047474d858c06181c2ee85689a5713fc9c64b83821a526a40fd3c10fbd1cee19d81ddac7a04720e5c73b03ba072cb06925f0436488c03b95b7234636148298f0d11d607ec09697868e77488c62781cb2c1a56dc92f822507ea0ecc2c783f703ba08a410d9223005e01e440f93a724ca137408e8f0d01021f1c8a183990e76080c5a28b47169a16543058f7c8e7700bc78680810f8e450c1cb839900f2047410d8d2b0e765b248008633168e2e0c12285991671207e293881f0e760df4bc094f10e4a2e9cb259206903f00bc69f80810f86213cb5d473b8e765a047b791a91e951cee01787ff222e450c3e59625103e0202370c8eb03a61cea0eec1dd0396416cb069223024e497c114821b00ee56dc6c288eb006a074c05f80af019e0afc86481fb2e2a55b40ac914f29961b84afe8136a193086c03b802f2eba02043e587c70f92445c8a19253073214fc7a48189029e0fdc0f984f10baa051c1b590c89b0b3c9c7c0977f1ef5077691181dd189f23ac0e981ff0e7702bc86c825483bb072cb06802f03ba080c397968f2d065a9429f85dd073215a442686a524b244a20eec1cb07ea0ecc933960d20b6488c92f8229043600bcadb81dd00d602bcb108bbf04aa033c2228137051e0a1c240821d225644b442796b31e963e147be8f591eee0dac35f8431189d087638b87290bf657620eec1cb24ce0fdc82d925f0452086c911802f008e56dc10e873b1a5612040ee80fd0956020489587c7225a450c1cc853f0bfe172c9508f289a5700bcad48f4a8e77011c0e5925f244608a482d83f724ce08741fa83b32c1a086c01795b7230212040ee84ab225644b4b6641dda4be08a4023873b03ba3614036473bacca488c096925f04520894023881904ee458439d82e9002201b412282f71a554606017918101021f2c3e191172d9b213cb59d6812d75087601783850492091c146806d026e004400a848126ee03f42558081043a181a8d1c02f01025d7c8d1400b8016086cb6687c2a323199c8c84bd98cfa19c45ec5643894a1812ad4c0e31e2954ce36382cf04fe198c3519206a6eb1d0454741cb839601dcadb9774a47b03fc7895139ad66074c01a8d732f0a23aa854c1d32d6600d4475822526e9288e01788452ea9072e0e581d3006a497c4758a2303fe5acc6b98229044a0ee4bc19778839742a40238091026248f492f8a232b6e0ee40e595a9043600bc03c918102365d9404087cb186a4d3c4ed9117082654cc4f785a3200243ae95083c72e7542a6b218203247a497c11482250436288cadb83b903965e04295913921d642a45145643a4be086cadb974f2ec948f602381e12dca0244098923d2b53080cb2180791e1a04744ee523dadca011c048813127a6288c1da81e124be08a411295b7174a086c03c82332eca460408d8c3513c24d3c4ee84130a7e091ca0d89e32a665a4c15195a90a5a48f2ad4c53f13b61d8436385c113e21644ad4866511ce09fc8b9885d13bd54ce483847b2a655b9651183b503c2497c10d95b70fce5e2c10197812e7614acb7290eb805e5db4875578bab6e497c10d8a23076a1f9cb9d9764af1303a408d57878fc2033abc2c3b92f075a7c45f80af0fc20a8a89cc3b90a5644e2bbcc1ff26eb0ee4b4f88bf015e4dd2b21c047012204c492f8229044a288cadb847b0e5e366c26d977907720e341d7964307a55de63978203005e0ed4b3582552d0614fc2ae83790bbe) (ReplayFast.packedGroup 6 0x2d6a9acc11725b14d1e143829501a54d0634795aca65f145452c530984c2097c4f089df05ea278a046c20d01194b662409664a5a74d0439486068b07014c1c694e5075a47742c19548a57b07ec3979502a577157499a50ef8f865272697d39d00c50716029969f038a07446974463821e118a697d3850121229e093927a90bf0de4366485b8882184633a94148ba704744db45798a6e162a23bc6a70cfd036623b92bb01b20f64015885f29723a2a06cc0d908ef072c03b8de281b34aec03080d910be3a0a06cc62f07b21734015885f23460fa443388450732153c2a18cd700560f641f48867108a0e6443688c11a5e5434437926310d221dc8c4886500a6164c11985150192589c20a8063007e00f43d590ef0af23a24b308e7b01b211dc0a5885b055e57422bcc7ab1a5e174c42d88a70fee15e40dd8611056e130423050ef829a0514157834121dd4aee0e592bb00ee37ba95dc85f1d094aae3e695df00025bf445552618a7e530a92ec55d296d465e2af85dd030e055c2c89196a3f34e14b5082a2a1db4abc45a47ffa84e1ffa6d9c7c72312589a6a2c1d50abe59aa69ac53f29e12f9607a80f906ae4b4a055c1cb1bfd01868fc8be521da018405581cb1a6a383c7048dff040a1754044808b001e3514709945310ce4ccca54846d1c1659846fe4d4582a2072c7048db31a8a047cb308e0aa4b7177c17851f98396018487691f887cb18bc28787052a8e0f928fcc8d12273468c6ff4be5815643b403081cb1a6a37fca4b8e030062468c7078205011604546fe82d508ea1ffc8a183990a7e181c5d584ab0a2a2f9269ac8d100c343b469a80611e3d448e1bb8254a1db1d24055c0ab21da3a12883c131012d43b605581cb1c0e35be0138041257a01f22f5d117276d02ae05590ec89d3121c09884e88157072c05591071c1a18d42f540ab839602ac6b783dd220e21647078e0903fe540c39195611c25441e01783dd2845127637b849c9adf35bc78f81cb220e23446f3510787ba072c6ff9103805e508a6b7cd6f1a6a01826b7cd6f21db072c81cc8d11bc536cea7897810a7e06a48894d6f87ba5cea565c7230c0d2b0e56585ed1585351e16581ea9a67072c6f14891aec612da04ec3dd086256fc3a088551122132a030c061013a34cc6a38f63040a022c0448011001e35bc0898f0b00620f746988f5d0baa11b43e887ab10a2210cb3d8399072e10b429f8413288e199cab54d6f823e0544b308f5d1a8a3d7a699d4971e8200c47b18205011604547858d330732212c88b8d409a673d0429f82d50c0e2eac50f451189f20ffe09584ce813b0274b908e8485af3d9c37b8510814f121c09880f4813b01846a38f63013a080c742872f008200c451192ba813b3a147a0815100822d2cb1993092a2254d49a791ab07fe1f2c3e185530a8a34cc88b884f08ea59ec16b80a70139351e0e58e069a8b119c2ea83dd26fa4972581c0291605214e09388529a830b5423a4b03836a440a4a8d3cd2b7d24be129805106ed23be1008113011514d615b81ba88c71c1424e406180ee072c06685e7073a23bc29a89511bfe03240158b031e42108c9fa84190a16210c424884d15d224bc427903910f21f041df846508c60f4c35e80609607173482d949727523cac78d8f030c5a0dac37f82d5020249824a8c1cb12a22c0c10080891a43003c92d80929607446c421884f1096478c2a885cd160654f488d884b23c615449ac96f89607380c8838e0892a3072c82d92672236210c4278551006259b470995bf1ef114d66f18e7d0192446c421884f2b7e3a249338e87084610642858afd15ee18b428f8e9080c32bf430480412a7a01842b7860b03522c0c2e086eb0a6a1792477c1cb1e3e381c2a8911b1096210cb7c91e3109e4d64a9e48eba72221fcaee48bb8d4609fa44bc0012671223e92c889690a70f743a084fd08621342412c56702b64cbc1d746e18c6a4d1c4298d208bd70f64b458001113a501447744cd92a2057c4a9447582a2587a10ec2032c69037e218812b099a11cc080888d111e1f54429974b01bd072e10e86e103964e0210ec47525b2072e23a821d008e17ac92f92232c1a08a40e58749006604a48278245040201b41fb80af104a4e9ca988f270b9a3c9478d8f231e4218ac8fc41cb8bd6497c10d960d043a072c47590ed1d1a17347458e830a8e18ac1ee85710c2622e445d884510a60e6400088ee91d711d46d945eb88ea23ac2f586e11e3d17ae47584750bd635042e6862f0dc23c9428a967d10ce46fc89146e1a44607f43704d4191d611d410e87491e4d17ae1ec8475008e35046a2862f0a2a0f9443388650faa442c2f58f232cc2488c7818127295a3c84a4b8f1b02025d0a2f5c62f0b9a17aca0e8f212a623c0a6a2cd4108ea08747934d4183c200cc023806d244602bc86c81fd04a923ae0e58e8526f2072c1ec862f1a82351428a83e510ce46fc47595df1d1523ae10d862f07b20f9443688c1272615bc434887710ca213c4338845237e072c66e8cd908ea39f447580bf03a651147418d471d1259a416685c10a7e54826a3c4312672118400086bd25560e626a2c475039639f40e98d6f11d5350623a81cb006a39f2627cd471a860a8a23ac47524b6497a23ac475043a56dc7c04475a27200cc10e804708ea04a4827925f2446091410080fd0436))) (q (ReplayFast.packedGroup 6 0x33ec9ac813117621f1443394b123ca36fa666cccd149a08cc14882870712098412f82fb0e5e0cd407e8d511b0e01fc3e2886701864892666cccd01862ec43e288670bb60f1452686230afe340468b91e51b91345e3e288670a32548a666cd8701862ec43e2886719820f543e49253078a29346d68ccd1b2d34066c38bb10f92494c1e28a4d1bb63704666c51906de0434922809499830facaaa85191b91030e6c383c505f629341198291050e194431e864f01860e246f08ddb0bb648146d683d519823724a168bb09983098412f8d00818729341e282fb198233342ed848f0c9e194495a9205018533ee1488295012a18943a68136999b0bec6609359149a18f46c38d6101fe01fc3e2886719993306526863d1b0e2ec43e4911f1982371c086802f250d3306526864f078a176c66083d707aa18943a68dcd240a3672660cbb10f8a219c45a8cc099c7238447b4cc18bb62ec43e28867078a0f9c281920d1b7d2ec66c382fb176229321e2ccc119b2293410d83c52e26203c3e282fb19f61cbc5d8c23300fe558c07e8bb104124fc21e2c2fb19f61cbc39286f719c6330468b8dc90a1e0434a4e87c90f8a447c4338499078a555267dcd8705f6098412f8cfb00fe558c07e80ff067208245d892d91aad33ee67d8ce305260bec5268233052208c42ed821b0cf619a4130825f0f9647b412083611b1e0cca67dc293149a08cc14882310bb6356467d8d671b16030a6b3c29305f6293411982910462176c6ac8cfb0bfe14fcabe820919c6086c143826104be0e2419a80fd1ace01fc3e591ed2e2608fc6bd81af2c62334ca3a8dac9acf338c526821b1982345c28c971324220fba6accce31982227c66c4cfb8526293411982910462176c671821b198233ec017807d0f9647b4b898dc91b1650046cb4ce39ab22934328829305f608cc14882310bb63304143826104be338c1c48d171b92340639785ff297e0cd2671c2fb0526293411982910462176c328864f1ab24ad46608d8b0186365cb058cfa81870bec39285db1982293411982872afa17fc104853f01860f546778ce3006259c4680874d246214746dd8c250f4933be017934f00fa03f4a5140c3998233bc6b3802f01854ad633d86691bb63704392957d1b1f17fc10485689ab333046ac88b510ce1f14a4e8cd89ab3143c2478a4d0c9e19441198293052208c466083e107aa356469e8293052208c42ed8d8b271233ba6c5c67d052a363a6acc287052a376c6d6947501a614b46698cdf81922732666d4af2c92374217dca4d04660a441438381198234a41b38ccd19be0a4414383810526098412f8a3f1492527c45f82fb26be5e249844cdf949a0d9c660826119de042c03f87c510ce2924a5782d51b3a43d46ac4ccd949a34a466082331b16083c148828707024ad45268d2906ce33041198d8b041e057414882870702098412f891526c228fc52485fd0bf6296c52f869305f60b5452686510dee0f546608ccd19be345c88487231a0233ecaee92771169333603f87c30f8e1f14427918910ce2934327863d0bce52bc6668fbf263657fa666ccbf2212333295aca4d06ce2454b5c4d8b9b1634a26c7c57f277a2fba6c5ca4d04660a44143838106ce28826c3ccc119b135961e294909a9708242af92b499833304526823307c2352c019828704c2097c02391f7209e022448989112446309448a82f500ba452cafd8d649a9733046a58033149a08cc14882870cfa0a54130825f275600c402391f72bf6244c4888381122a0bd46c3836f07aa3d34915851523a2246c48e8d8b086214746c7539d806657ea881c367122933065268cc1220608349ce510399720a1c1498a4d04664f040f28d1f035e2802660cd29149a0d9c52693c1198208cc148828707020a4c0f293cd141133061198291050e0e0414981e50cf619a412f8cc119860d9c510910326c2296c2fe856aa7e30a44143826104be0cc419c872507114f360d78d1ea783452c9d5ca4d273b08cc9c9c3e100b94df606489baa6c3098412f91c7947e292417e8a62a20728240af8a3e98430c0c17c8c20a1fb0a4c1488287052a313a6a5c033252133463928332999f1f1490a4cc587aa440a526ca4d238e348c0e58cd11a5a23446668cb100ee33146674cd199a233640e5838d04c60994029802300724d846a181ff197234dc287810d293a50bc9a787c9078a14fc88f86070dee1262668cd3b07c233446a190fd19b1334623d935f19b257846a54cc583960f846688cc52cea0f54ab08cd2949b471c69181cb04c24df411588e328de003c52690f5199a23446ce4a4da74619ec334829305220a1c14a82611a5a346c62785cf272634dca4b8d290e920b542b58a4d1a3d4e4e1ea94132c5129362a88a4ca6fb09849be90f51a754df60e58287052a034c68d8d4b26fa098465c8d370192525c4e182d51a514df61ec90eca38f348c1f08291052a12e48e3813726f94e36947885099a3072c668806119894df646b88bf1a96018469651c787ae348c0e591c71a6e579c43388650f8a4df466c938d2746003c47193911a954e36233829305220a1c14a928f189d4e0611595f8a6fb50ac65c51c783964b6407e81150a060f5c65c8cd9238e23a2948c26304ca0e349485379822a4b628b4c12b08e64baa87ac48721e92dae15382f522d221725adcb6b05fa) (q (ReplayFast.packedGroup 6 0x120425749f993f2043c7a449f99e9204047e244bd93f612f44ff84bb13f112f625e84bf150956461a8813684f70afc13d500182ae061a650c69d2c365612642d5910e0d29f69458f4093f72a3c53e84c713f52e2e5c590011d3d2e2e07f810b1f4d2e2635a86b70f412dee5c48b7b0efa1d945be4b7b97161e0c5bd4bd197a23e9c081905097a3043c0808fc2970b433c2c54b37970a2f4459b859b16712f462d38c84970b2cec5c3859d17092f2e29f8bd11795327e03b8f4884f709ec33380a497a316942d089489797252c4d685a3133d2f265e48bd119422f2c64f4d8d9b1a33f40878cea9b1b04340858d8cabef0d3417455df80a202420ccc3a7245506560cc8194a67757b499d9338abbb00dc0434cab8c661afc65551df8bf61cda30ec3d109de477c30e835d0a3e1d62aecc5e307a5574628795b7821a3592ad4c21b02622352ad1c02b250555d68c794628f5b00ac3d69214a1c3176c458822b270231d404a862521c217faab6c6c9226e1a5c2ff5561808e22c403780711af602c4aba501582de4052aacc6a50ad106560ca8022aa9f129c21155498d0a168435655478dd61d5a6b2c4191aca4742a5fc8bf297e02429d2c2c71b491a2634488f724fb4e9446f45578aae4d0c38e855d0c0d155e30086030aba155c93e5247a48e40cc0d78e60a48f06c40da8e388aeb0b543a38151248e523a2b9c5730aea368206fc3db01bd5516bab95beaa7b0e341df4f118b4652b2459c6790ce612322fac0291e2107de2e781510bea22cc0fb4da9a8de0894b5b88bf0456136c26b8da8aa5700c4b8755218b5a189aa8dc6630ce615aaa80c79f0a4d14ee010815b0cf219cc29d9734993b19e4a804bcf815e137409b4ba98b3a16545d44bcb8b3a2f325e4cbc9193a2f2c2cb8bce993b16942cf8c9c98f731ec3564bc98b4e166c2d08bc8a9df0914b2d4c8f991e1ab2480c60b1201530e3048bd2a97f02f422249018e8a195c4648900a96f016406954ad82be3c92a51c297051207923edc7db111152860da9688a937189431081a30b1948063e2920096e71c145b95495a9be5dcaa34c12b01fe45f4a735453804e4a0a646c041191951163509154a86b08bc04b52b78812101c07c50c5845a2062452c8a5118d31ee6478656907f1dfc17c8371107e4ada16ec6db0e1231ec16e5015857a09e2387d01521891c36386865b0e1d50be12f82bd054550b62d692fea3371a248cd88f6a30f0dc48c388f69a5f03246975341a682508e0d781b91e494d0672081b11c4d072617e9340834f07240d347e183f61f82a0ac1a32d5922de13188b69b2f156c6cb42ab8d2a0aaa660c035198129361be8a4ca1d30edc8745413801e4ecaa06c1ff2a054dfe15b95a2989702ec62540b7816e4dfa6dcc0c31b714d3612c934ca80b0f7ca955401ae56546a9fdc6eb07a54fc663b959701294c6e1ed931aa7a345f447453cd8a3e3d129e0c0e907a54ed68a58a4aa65b5c2cac452bb805252828a8c5572575365e0ac85851b2d3e4e471804f04565ad47c94dc191c6014c9964da791c622c4a1a4c8d87aa5032645c20b0c010f1631b83c4991318848c7926a989b0dbc06494ee9897136c97b4c499892312c626877f1919312e3b28773189531266448c490ed2322a656c73d099532061ae875898fb0aa46e04c439af608c2620cc43190231f43b98c409887310c63fc76f0f0a31fa621cc430ed630fa550caa1276a45446568da6a76b1dac3b9876518c132b63c2876f0ef632b29d5c2950cfa1102606cbed181a1da46074aeb95d6151c2a68eb0a6c3186c0d18578a63710c42799131292a580a974d33925d257da984d6a509654b7e31e92e0a56b08345da52a5851615e2943c1131005492e3ed8862a48b598409890f500a25b8404a52318d361b3a912c13109d54846241848507a21d34a3286010c421c749e84db78a1e1924aaa8867248646fc6db5205804a47426f0c20d1bb71c94a324dd189ae0fda6e6c1132a9d14e60cf85390b19372616386990f3e1b326e3c77b2e5d37061359441037d0aae155826e8fe719843f94dbf8cfa19a42104b8997122e1c3b68b76816302bc05880909b4f1d8c5314d9d8eea2a3a6cbc5dd0a79363e14e92a49b1702d407292de9b0f01041ea93fb2b1135ee049835b012135c67b5810d1d15135626a83d29acf1c8ca324a03881a02dc05248ad8d361b32402ca13141208e450147db8fb620144564d6186a60d3437a48ab91560014896948e9ab3014c1d64d57800a44026a8c1ff03aa157c0c24d17835e282a680c1b12d112fbe14a8bee84c7098c1328cfb871a5562668c5db28c13336218891a9983098c12f855f27692ec60f3806c9497072c02e4a439496290c17e8a8c949b098412f820319a10f16880822105f7492c11f40c3949a08cc9c98bb10f8a219c66680c3149a0f1417d80cb07d614641108de085f729341198291050e0e245d887c510ce1f2c88b91ed199a030c17d826104be5c4c6f083d92d0233046bd872f04120cca1e2c3c51763361c17d8a4d046601fcab18bb101fa03fc9ac93f10412355a1e2cccd01860f1452687c510ce28e467d8d012aaa0f641ea946f1b4d34061108dc699f7293417d83c501861f2c66691170f8a219ca588cfb0a3a030cb734cfb9ba20884b408bd7041235c2666c0c3078a0bec2ed8ccd012a) (ReplayFast.packedGroup 6 0x542fb95ea99b3169c5364cc3894212ac9aa4be18a7e1a7c2fe85f70abe00d45f0800f0ab65aa4b8087fd0d72591265fc7230abe17dcab64a1b945a280411b8a1a97c31c8c3978261050e0a44bd580d1046633641c18cc319a632fc1b48be0af571204b544b378a7e2cdc8acc03519b232e259bc6e30d6e06040bc8037002a003c2ad855f0bee17f434f853f2a5a5f1459b83d309124564935835f2869456639287230f22048c86e82f70f764d3c7404ec784aa43c47964b378dc61adc01b801122b2462ca2a875f26021c943918791291a5eac09187bb05ee2cdc76387230e4a1b8c35b803700225154980948d0f764d3abe3c0c319ee1eb466451598f1a46541449158af8b1adcb5683d299b3452c3d68cd8ae031aec37397008b1f16342c785370eaa1892bdbc56903fe1592bd5c2970e9e162aba2c2c92f555ca637186970f1a1cca156c2ad2a91455e1b0823b1009116e8ab845708b6300ab02d7452f6e3b1204fd72903850126024809ea44b121c91254418d4a127cb02435186a20d3c04a42b5856a06fca2082aaaef30924bbc57c388ae30d25e1c26b17864352be0c77f04760dc2aaec0bb2ab94cc699884ceab37566c0e448818bfa220280ac32b2029346e18c8d1aaf7f05bca97424b8586092c1c157bd8586092c1c055ab867e0dc2452c2bb063a0e02306c60d2b56229432b57bba332181a9b3c47b0965015602a83ae95ab4d9c04b4ad395aa113c56957b98c42068c31257b7821e3a02bdac5390b1a0e4401157b38bb61882723c3691c8d05860188160af63497c0cb95f4af1f00c4bc757af8bb6309c8f987fd22295eb6bcf9114af4f12d4a6683cd2f4d221620c8884af57065c69b4c938412181a648cc9119261dec62857a980fa1f1443394aeaf4f5e7c2ff57a58d761ae41d45059a4824162bd1cc9919361dec62b52cf8cea198c37992ceaf4317dc1e956cd8e5e5b32bcfc47d22a15e76244952caf37054411d9112af270f3c10697930c055e66015961caf2f1a8421057958e221c748f957938e321cac8f953ed80564fb2968d4a325a148be372922eaf230a5c14481eca1cb00bc39790e50bfd5e3e2a68160a7ef173c9fb550789c2541a29ac18f046e14d2bc6c5db2ad9513e92187d1289e1262a12c029284953b627a846729d920deb088836af1701341da8072af13193c3208f2d29323d22bc3d65329ad5e1620584df09195e0e3ca8758aef30b0c0cb81e4aeeb21a4278974caedb045ca0f5765886e0ebabaec48307a55c06205952c875b35ec09b405780ae161c1d651a78e0a4fd420c91a6a1d343a402e5605880e1092aa5c53f26190bee17d9564a98b531406751fb8b9e47eaa77c37d0f4552d62ed9682a78304dc1af86270c4a14dc2c650e187ee0fd4115946f21c14c862478f0d24e5355e6ab807ca5af0f0ca724d458bb61494906852c906f07fc6a240198456069c0ea88e3012a094c0078019106d43f6049804f049e5ad4bad50f193b627bc11d89e28683095c1a090f1194136a63c694628d970b1c3654d5186a649aa6a1c3852b160d3407b4d3b86b64b5a69bc35b2e013286347830304d50b061608ca09a5b0cb48ba4d23863a552a68fc69d2641346e07382e697b31a74160827c817b02f4a5a4bcda98a43625e1c88b10392a9eaa3918b0c0513f610681190e5e4c22131c1192a2d027627e809c81a3098c66c8bc3052a5d7414380d32e1e034469182911a8603241028bcd2d264de49338d1b026e34ec0958aa6979b2f0c06486690cfa109c14a975d050e034c4e44bc3aeba32e2131c263271234da131c0792eba2f34691825f1786354401c970f005e098c9338cb91a764a0c6964bc3ae1e0fdc5e183f4979b034487e4bc3aeba348c1df8da917b12ef6253842090c717541ee88628333168453640d1aeba32e4bae82931a4658143a4828701a207acb78867b0cd2179c2b5867d084e34f433482870d9e347c14a867d175e2f240cc81b5179a2ef42258bc281a35d7465c970f1a46581433d86690bce1d242b5975d050e19f414a80d1084e03242f386770cd24f0493292670e625a4cbb253c1ac22179c33d866905220a1c14a93c104025db49bc905b026e1b3404a88d729dd5db62f386770cd25a4c39c976595f22bf42f68b00a78319ec33b8291052a022c044800f002a024447181370bca4f02bb1c76b160d5816691807719b1058e0a885510b9e446ca95816310960bf4b02575d8396348ababc5cf0ade0f643178612a9e70984132848729e511461e08450aea3119c9744bd9852a014c4718bd8ae971afc06489d4ae6b166c49157318b6a0fd2b28c0532ca15cbe0748136ae5b009c8fe572b846202523e6c02f0f995c5e17a917ea3370ab48cd570f818634c2528d3ab075d291e52382f514a15bf626f926aadeb1bd48f94d859b0a0352b73c3b701a928663b18a18adcb180c2b556cda99a55f2b64c3530eb55aee1a9879507115ace78696a31d0d5ab63769110aceb00d4b3a56a3820639eab44c351069e587ab3dc3cd004559d60e39000a2e345c4b3a810d1d3d59d60819170acdb0a7cb514de99bd23af40da8ea4acd73dc40838e90acd30d1c16e5665acae13aab2dc923121e08dc485563188aa249251ac237146958865ba868716f1587e0238096ac07157c2e043498c1e0d22afcc5b72b0d27fe2d395a693f7)))) (q (q (ReplayFast.packedGroup 6 0x1d944c540c590b203144d089af12ce25344d482a902be182c44c88a322ce09ba062c73d079e188435787650daa258c4ce8949134a095c154815f0a5e064406294e113260fec3da8817113609ac37f8554818b258c15482570d5e24d415582b51e52205c3a180c510410d061a087650ece265a1a0c9af0ee226620ddc0a910b225ec3b2897681532164054873d136902a61b08859220602a40dd89850b6e25f20ddc0a910b226844d7813b131a1a444c2897d178a164c2d8894d264e26a4157823b0322259c297815f037650dcbeb87f082770e3cbe840a990b25f7c054849312fe04ec1a088590efe0e441c689b51316267426c8ca70d1a260c4c989a5178a1acc1fd968b0a5e2524993896304ae057c1538817103a1ed444586f90aa90d0642c877f0d3257c44da898b126a1364be740a992fe21640548341136a21643bf8c77130625f42d895c286835f7c42c40a990b202a4bef413b871e1a6c5e7893b084102a64bf88590efe26d44ac893f09b2264c35980a90682267434c95f1027624d21a0c8590efe260c5e28949264e0abc0c7896302be0d025e7c38f09525f524c0c31911a525febdb8858925b0d7c5e7449390b20d8488180fd10b21dfc01080152fc2108c993892d12fe16dc2de899d0312262c4b1894902be124c790497faf922162496c0fd2fc2108c496897da36a54f2496c8590f0226044be8987177e1364496844d12fd5f861e6838f2fa212d2befd7df135e1e244cc57df8efe1e044cb57dd8d420e3c21057dba206216226cc38f071a1362becc6a70ad55f5e450862d11315f5634d8420afa70e4434c856a927b0e442b2856b0b72593a49dc859079a0e3c49e84b50ef624ecbe8c69b084d5f3e2268992a44f0f3c5e5c34f244d254e2f6895292e32f2c4b841838722008400a80d50aca09d40c157cd802a006c1c69685ad0a5a9a692cd2510d9070e02c83ba837b070c14081bcaf931dfc4c14bbd93161a845de57c5879e16e42ff57b78ef624928a0c28b2281136626c843eaf57269c2d0899aab375f14acd89acad1716542cc894899431adc37191f2854f0a9c65056458ec62492adec6990ad1566e2cf89489ac30f3c1e682c71ac20e12881d103135e26b43bd8976936b566c3b9877f1369566e4d88769135d45663b98928a207440c4bd877712f1440e3c2877f136535764928777124d24e616a80dc90b32434bd58e9110b20f3400f8939186a104c6ae9159186924e678b94bd0f8e450cade80ff10b224e4179890712320cbc19483230632249c488891512261a34153959a92735eac247811d22b224e24a5d19d0bfd236e31e968a90b3216449191032f960e44be4838d17a609144a583f70036024463b88db1cee431a46dd7b722065f2c0178f4d021602043e3914311b60e6429f83912f920e345e9824504660344bd583cf004200542e0941b264e062410b931922b1252e2c983911296251c2d185a7133659144d357cb8036024abe4c01b012608ac881494b8722166c2ce8595129659144a257c58b3616744a557b7af56440c49188590722006c1c680930122238c1fb8bd318ee39dc78056458d325eda881c3871e7a440c7a655cd8336164273bc9210c1624a242ccf672f8a3d3408588592c8a3cf242cc1cb00fe1f1c8a1802f073201dc29f807f0f8a219c3e4911f079e0e3473b850f10b2573498290829cef030cbe488d119aa39dabe4c3cf07220e346d79083263241c273bc3cf072239dc98c8e66af8b3a44bd5d7ab2f8a245400a8089010e4e8cab857c5af565f14102820d2f955f1600a8088af575eacbe2801501125f2404357ab8e925eaabe4d57112295f16be297c92aa63d32be4c7492f915f2e7a697c986ce3cf2be2d7ab1e7a3cac4498f82af57005404482011e563d340b18f82af3b1aa413f496b92ba0bf44b54971933a25142d3899e925725e4495845312e15c0600a80890646021ab22c387220558c648882f51225576648a892706062442ab9c71b096940662a69018813f0adc04f53a1871a0eec48b51b5802a006cab9515988323dc2686d6312af505ee24295d882d305a40bd802297eb0a348da4be1a742117a5adcb5b16c70bd41818b62966f12049af46e7a28621a4ba644f78846104206fc4ff01bd0fc608784f6830300acb16417987e22fd429f85fd0bee2cdc8ac8be10e4a06040bc8037001e53a4b8083af1d8e049435c8d0d0dce2eaa1f8c55f07e200d41df4bf597c21e745fa56058abe3a2a5f0cbe117eb0fdc5fa46e78dce5e7294bc64b1e792f8659b8be10a4d342666c858897eb0fc401a855f07852f861f88035002a003c2af85f70a7e456494b83d3077e134c1d743f182f22fd41f88d090f322f82763d6050216043c7434d0d85ee3b1a684c5f70abe2fd40bc8a6b1416169cab68a6c99b35ee48b5862097eb0fc459b8037002a00942af85f70dee2fd4b2297ab1a12343466c57ab89e20f4c6b8846529f1591659b855f1ed52fd61f88b37006e00942af86f71ed63a2c2788f7308ce35c4a7c4bf38f361b2a1f8cb370bfa108c5fa83f12e822fca5fac5fd0a2a2fd294bc6b9002a17dc66cc3d30dca120ca964cbf890a54b25f0ca0b19b229aa59bc17917c232fc59b80e10d72156c34f853f006e00d4b2283f12f8e1ff42fb9296966f32fcb228be10e462cdc2af8f7f14ce29c43b68a6cac8b) (q (ReplayFast.packedGroup 6 0x5b0419a4961921a5f2c0cb81e1111607940f38937031636e446480150036084c043811912c216f403791e905320ab24b0c927015221ec0c597cb032e006c3d48091270a14924adc01512a70c644a7c087042524de44581e104222432480c95b12d52326be5819703c2222c16181e70b265de449380a90ec20f3c00a801b119217fc30197c50b7624940378d2312222404179830f0d121b6c4894901869e005400d806f129e083a464c2c3069e2324b8083809193084c486488b8ca605cc486487b8d6a1adc3d14653879e17fc0c581e100b90d1e73b8922855b0f3c00d809124aa309cba2418b924e02a4be5801b071a0fd44b4818b077e16f43d186b7055a4d1cba28090855b248c49397cb032e0fd41a38969071a062c1df85930b7616f432988c902ba24340b789010d1602a43b0888b12ea25e44ae90d510f60ab2445c68b2196222c4d3896506062f0a445c68b01521d843568dc711ca258444590d491930574306816f12a617b4480465392460fd41c6818b077e16f449297cb032e07840c581e5054a249c1fa80a9071a0efc2de83cf0b7617fc4b389690f460d742c9905b07ee147c1f087610d5a2394464893710161d7c30488e70ca524debe5819703c2062c0f282bd050e249c1fa80a9071a0efc2de85bb12d21e8c1ae86b707220e3c355867f0e9608c20c5c969071a0e3c1fb89270152147c21f97cb032e0fd41a383e10ec207841db806b0316079c14482a505960af43d18955126e5b9cb2585e70ebe182426689251266323c32949338b3626442298932899b26b42668992926f5f2c0cb81e107ea0edc0c581e705960d1c1fb89270152147c1e785ff126e1cee4bd873b135924de49b897d923e17b44914931933e24c4229898e926f0e341c7843f20f6333485b473b92f626942cb899c83170fd41db89692f96065c1a389270152416c1fb851f03c20f3c00d95f5184e18843a580910f26049c49b955312fa062c0bb873a83170e440108015071e062cb58951892fb05741c6816f02e608244a9897b120217b483d90ab1dee4c6c85b493783ae05741fa83b712d25f2c0cb8347124e02a482d81e1079e006c3d186b706ba49540488127126e05bc0b985ff12a625ec48085ed1baa42ac86293c31f9924de46989270152416c00a8089024a0f3400f80f90f7624da4a9c9a512ee26b44ce895312c525eebd585950b36267a4b4c3f7124e02a4be5819707ea0d1c0f083cf069e1e5c3108230868f0e441c68968827704ec1a388f98dbe20fe47c88f68b7316e441f496f87220e34ae649698b6a16324afc28d053a07b24acc38f071a02ec223495780b20efa4aac68f0d0625924a9c5971b8d253eb808fb4920b008400a801b003e2454abd81411209110e1c7838d088524064d08973133e371c4af483f879e0e444a6869902e6180c2b2460d92ae254c4aa41e1907e249c48081e12742164c05489230ec208cc1f083f50b7616f42da891f124a24842f6860d0cb2243c463824911c22454159954892030e340e597252d4d239e2f6891e907f08cc4858927107e0a0e4928923071a4dfc2d388dd236e0a0c4ac805927420fd447383be850702a43b08391071a0a0c0c7819112d2243c490892917a61824a3648e7a6fe239c8b988e51192169c34182b701521d841f083f707ea31ec32c851f0c1217b448f85ad1cee1e5c9808915129e244a41fc0a90ec208cc4b78593124606f49d083e107ee0fd43cf87930b6224544948901124106f62c9890b002a006c02c80710b6e16c448f89210d1617b40de815f121a244441f815d2b0920fe18e8315122a244c157833d107d06f6a1c81bc92df005400d838d2d0a561c488890b0042005400d838d12460fd41df806d0ada1a6448f81891e2125a61c8838d031e06444878ca71241259e1c886810d161a0c2b5899e92b30adc4ac495b86060be44ad49598382460c9bf494f855e0cf417c97c092031b541a18900929b0e44ade40c5818a566c2d389a492870f44a2447f1852a1fc20ddc353037524f634c893c92830c045b1469583965ec2136c69504d924fe1c7975c9277072c87445358b4e14d249ac2032b05228e35b96ac84f7072c701422d805e0e62056c0ad04f5069e11681a691371a5c5f948998816541a054c6f7015120861449532903b18bc93a4817a1ce49323fcc02f22551fc614696fa8ecf076c72e45c78b8e4b2237cc6b50ff115561e896aa84df249c054c85904de02a2266c453126903161c8838d0b26566c2c689a6815302a442c8d5d135902a605482c70d6a03141c8838d099a35841c28291052e0d4c1a6922723e64c9c4b4896d0b221a0434c82fd130e2f141fd44cd81520b1c06283cf05e6245c4be8bc50b6216dc99386cd0d02198c1fd83532d7645dcbc14493899a25021fdc9b1129e26ac4d189690bda0aa41a0c15f178502a6bed80a906822574347885912ee25bc4be8bc50b6e164c2d8894312e625d4154815f032217b429794370c7620521a0d3272fb50ad60628928855702a448a426f8eee248a0c9c193121d095e26d8136818b0314493964510b106ee1e783cd05360d34b7a413b8ed61d944d940c590b2008400a81bb068204ec12b932704de259c34a88751b92164c062898484df21641a0813b04ae1a343b281bb0042005443a8dc90b26260c062cbc50b6206240624257931a) (ReplayFast.packedGroup 6 0x60c05495870276031405c8927124606f49d04183818a070209dc0a9030604ec2f3826f031705f423b413b83c2031409d82ab07ee147c82d838d071e10fc0c5901f199a40c20c5c1e10152031409d82ab07ee147c1c6838f087e0f3c0c586a70d5217fc812903d083226220c5c13b05560e3c82d8421083224620c1c13b0556416c1fb851f07ea21ec06280a904be02e40f083cf079a0e4400a838f0112180c0c187a30d3a57e433f82c10c1a1bd4171818a830704ec15583f7018a02e43c9818283173afc81e9035005e2e0c9f3413b815204ec18e890c827702a415d825f017207841c8838d07020a6414b81bb244e4364353869d0b22170416e40c5815202e415681e12cb60d3c452890c81530a0c49380a90ec2062c4aa80b9055a03142c983cd003e242c49289112b4e237c486887d02765c04191830f120e03e448996b3091e072209dc0b91216062c49282b70506249c4aa8911018a164c05487612b4e237c8b382b504d60574491890d055a07841a089130db61a24318864902763d04494879707ed0d06054876111a624a410886d50bce1a2215ac90d1222249c00d83fb05fa244c68d80908507062c0e0c0b90307242c1418926818b062c05c80c512e2008400a818903823c92062c18b01720e441c6892701520d1c062834101720ab400a801b056a01b416281e103060e041a7965a83070c8c0c143418172005400d82b500e20e341dc8015010e02e40628761055a062c1e78391071a0fdc3cb8cd91a12249c4918925122224a41fd8e7722fe1b5477c90f70d11031629f818b002a031404387d303c23af449189250172169c48540c581720d040c181e101a214fc0c58391071a03f419182ab10f60314bc9934f1d7a0d1e1a3858d11621622062c18b068202e40c1832305561ea43d1831901fa14fc0f083cd0722006c00f838d01aa1594aa98663092603ec26e9455012622c465380c5269e3af2249c18b05560b743d487a3003624b40484183879e180c0c1434186820b721fdc92712220c1c483434183c23cb40c580b907220e341a083470b1a0a5c7da95d8868f566c4a389a50b4e269a1a0c1e11e5a0e34aec8fb5052e489c821916b1f6a0d4c1a342dd8172005400d806d056b54f41fa96a6818b0314acd8946831702e40c582b50d32005400d807100da16dc2b642b583160ad41fa85b72a790ad6b5385b7122d062e0c580b9004200540c483cf0bfe07840e0826f1fb9070605c82a8831702e4010801503120f3c2ff818b05e6078415682c723860ad43cf890d042a021c61281c10553242c488815f123d07061e785ff038209be4be892683830f34275801b0042005400f900b125255ec0c8c4bf1211062e05c81e1079e062c301964f127a064430683f709263f74156879f04dd062e49383cf031606441fa82dd0bfe0fdc27886b5017207841c8838f071a02a43c9879f055a034479682a9068219fc34086c32a7a0164221858907f607044a289472d1617b482041c1899a25d44ae8ba90381133636a80a90ec20abc1a197c1107220ec8db887d28da1c2430585ed1335110e1e780150036007c1c697b92f6a18821a0c1e1079e0f3400a89530de90b762db894c855302a43b0894912c626c44bb82a90d1e1b541a18371107a20ec40d887d04d61c240af85e72fa62672156c90b124608ec48a41918172005400d838d2742016403883b90b2616dc49385b10322242c488891f12fa2484154868f068106464a4899d12c626940af868b032231f20e0c2ad0d1e0aa4054899b132a06443c9879f03820fec4b987f5068620f4be042ad82be17b47ee418b8172008400a81890d32006c0c597cd07ea54f42b6806c831702e401080150312006c2db807107ea4e8205cc9270172062c486817312f9062e0c580b90bce0784156821912190ab60c580b90bce078400a82110111062e05c85e7124e0e440c586690ad625f20c5c18b2f965de40cb81e10586079c1a780150036194c2dd82ad00dd062e05c8927031616e44be418b8172179c0c5892701525f2c0cb81e107220e343d187a9194e0d7416e8295050e19a40f381e50ad616fc03584d901861d9c2a8893085bb110c14684cd05ba0cccbe5892701521e8c1ae87a90172179c00d809109ba2592266c0b90bce07844ad890c88875f2c49380a90f460d7443d819703c2079c0f282a3124e02e400a801b01224a1405884430b76239c26642dd81720b74bdf83290bce05bc0f08015129d11de1c897d885bb0f3c1c8860d02ee1a9cb7240b9879e24dc2ff860301720b7415e93be85bb0f3c49b8927015223242ff85b90f4602e44698901031602e47a081e11e5a249c1e789370bfe16e446482dd2f9602a43d1835d0c0614fc43d888b071e006c107809124aa0ab4221874b233a3914266892b2f125e6c79242dd84be098406189011e8102e6be58927015223241e789370bfe16e43d1835d071a0e4465387a90c0621ec445818b0ec2065c0f0801b05e6024492a84430e9602e416e833504c20ab42668925122224cc8cd42dd87220e3c12f847681731374106853f035200541c7898105ba079c0f285bb233a02e4061876723aa33da16ec32912aa0bcc0548761051a0b2409b80d71256244c19e82dc926f232444589270152006c49b8961051a0a2416582bd0f461ea404884dd121a25960f0895b0426))) (q (ReplayFast.packedGroup 6 0x1e4e00a92d48e8b005469d41a1802a068239dc015179902f600a80bc8e4f0054a624195802a065238fc01522291c5e00a935689ab005426a4713802a334237ac01522a105b600a816c8dd30054b5c46e5802a4cd236fc0152b5d1b4e00a951e8d8700548fb46a7802a1b92351c01528c11a7e00a947e8d3b00549bb468b802a443a343c01522111a1600a90da87a700541e94171802a05c2011c01500451a060619385012919762f393928cb70824a8146538f8a442c6ab46498436038a306c2210baa4c421a4c015222a5e7c1a445b9812a013c1af81368b4b0f54b8e45898fd6523a2bbd1432ee9159643391bf23f514d600a95312776011c01992231162452c6688137051a0a8405882fb1761136626c84eb802a488c88a80e9209d136608f904e85df1bcc17744cd88ce13d424c44bf8832141ca4844bb90ce442cab244b1af0e5592249c40f2a5911de0ef8d7485f700542ed911519a20becbcf857b0bfe4c34aba97b28887042440b884310fe0e6424c853f260910a635c96e288434b9c47143fb999e21421e7c5db2702309c2bd82fa879b1c8cbaa43918ac6156c38b97ae871f13c4171438d8e9a33621c1d38515a90dc60fe822b21f9075601b820525de0754a8e91968693083ca1e434782a2173c48196f686875894920935285f700542ed97ad2631097611081af05f5096e2ea822122f231aa006c25b04ba003213cc32b04f10d060cb824503c90c060cd85af22d50b8e3918d9b19de0f44aa542dd881610349af8b8485831a9494a42b788da205c9e542ada8060fb20d2c2d51f21067e00a819f034a008a155c01524d64fec3ad42a99522169454b40e1975e45ac07042a788ce48ea137c5471c5d09ae73881b11c61078607f91b88393014ca37821b2eae0eba0e0c64123c906f6a11903b037206d47ed41bb8c8644ca04fc5a7013d064e15d82768317065c3114183851a49c209dc1011e1d03167828f2d02123cca05cc0c31ad502a634782a70f661c22046c8331e810086089808c803f08e4ad5401b8d060acc93e86ac802b005442c80c501522454491801b0f0a249434b8ca1050e55e200dc01510b2031448a91591245005600a80c501520f3c1c8838f0ec21e643c781c1003615bc310801f056602e412f86a30042060c49189291cee0d0c09d837105e6064cbca867f0da61d1447f88e1121a06f40c54193851e36046ec827903aa48640be85c0830715bc1c885932b361cec0bb8568827720e48db883d11c207041a1801f0566006c05480150ec21ab432d86870e8a182c1354021817202a4062802081730054054878f1252007c00d856f03820054054878f0ec20d0c05c890d05561b7c49189111cee166c41f40b9803e006c3b080b9122204ec47f88e12e6a23da09dc1c10686007c00d856f002a02a43c78761124639dc489859b0e8a23dc32e88dd114224342bb95b5032502e60e08343003e006c2b7801501521e643b0891105660e4417a885d230e20f42c9873b10361a7c2b4815d2b41007e00a80a90f32249200dc01501521e6449289230036248435c801f0172070400a80a90f1e1d841c8838f12522444485834311ee50cc47296310fee243413086e92b6a19fc487869f055214d205cc01f01721ae400a80a90f1e0f3c1c8838f12de18940688715121a070405495b5048a58c479640b983820054054878f0ec20314156890d12de0aac49489110c120cf447c4021855a4054486401f802a02a43c781c10d721a8c1c8838f04be19fc374826f0da61d841c6801f11ba46dc49483490e8a530c487401f81521ae43518391071e097c33f871303820acc3b086ad0d0e202c48c401b802a02a43c785930376248200ac0c5122a04ec0548021002a006c00f957b03062164391813b01520784256891907220e3c42c871f0e260adc48880b905ea244c130867f0d761ad40e4891a817302a409d87130e3e1c9c05c41e1827602a41e6890709621a840f088590e4e1c4c39182b712220c0405cc0b91e9203441fb89230c923d0215bc0a902761c4c38f872707220e3c12f867f051e595215ac6e30d2e4bea0c5c18b123d0aae0548913124656d411c890e85070b547cd426f86860cf44b641e18306247209dc0c5027624120e0c0c5122906f634285970d59060e06289150f12248a05cc021003e005400d957b01520f341c8838f194219fc494920901723d1209dc0a90042005400d801f2af65384bee891b08922462062c0a90306246435081c1120e04ec00a8087037a0e441c7838703c2064433f828701890646147829b070104ee00a81c1010e060c05483cf079a0e44010838f0036007c11981910f221e741be80d1123255ec494890712461a8405c81e10cfe1ae46139209027507861e6801f0dd21c4c07c87ba832308cc05480d103c21a84650819084d70e3c5de41e1830624620e0c0a903060e3c48c86a1095a10a20ddc391071a110c2c4418381520e440108015071e006c00f818310b206ec35b86e306a60784abd892303821e0c33f86971249078605481bb229a246c1a981830dc61adc1c8838f038219fc34b81c9889624920e0c0a9050e03441198383037b0c9448641bb8306064642c80a91252248c3b5959f1249060e0548021002a006c00f879d0f36343209dce771ba502e605c8190818b0a441c040b9897212ec4ac891a8153) (q (ReplayFast.packedGroup 6 0x219c921850f2726176c38f820b2696119407e944d09312376a8e9393112f07f4210457787c2225c10581290aed225e8558dc500ba07f47c94577aa3a23721c9d14b1ed90756491834903aa0e4c74483d52c522194427889723a113161048d4c872713142bb85e707c20e4c41f83d507c22474233928f2c5524769da8e6a91bf0f8448f805c8aef23441f08576903b00acb384577a29615da262c81d0bce0f8441f815d07c2429c28193b500ba5d34732823310ce21942628868903b0f848a588de85bf47b49fc41d5924624741a481d51d1e0f5440e83e101b239fc73d8db7026243d474080952bbe0b7a262c845109e4624262492386920754743491d91a20d240ea8e8707c215dcb028e8b07c23a3c0308e8f2c5221b48f688670186247473f863d27f1247688583d51bc6337473f8e81006a011c0ed8d4b04124004991827104ea061caa685d504424e140a793fd03f239ec168948c83ab0754468865d07c201840e58e108727179c0ae83e100ba58a4434918910ca213c43388450a1e0f841198061098907561f093b503aa234470641d587c24ed428a88d129a615dc433886d03aa157c92191ed123a0e4c6e68e011c2218f449148df91be0172491ce1112434fe4701491da69603f41e485cb2b9e1bdc24c85d51cc90e4e1ea8dfd27fa38221a4c393079a0d2425d48a1824e1cf4268481b8bb60f3c38f8c2710350d26a698867108a4f2474588d101860f8449088a10a7e0d2448e492187c23ac46728de70e3e49741a4491f846613121a4ca4b0396176c6138348923b37dc65a85db079e0d262ff872f0691246e3898a4a922b1c4c6fb481b8692497440d44bb879a39f41f08e8f00c239fc25d94d2922714642818ef4922320fc77e43cd872622941e640dd8faa442c06e48a59222229479296f111412296b7f80c31226072c452491387c2246a488c91311a2244448a8f7a9223244c46883e112220172489c0c307c2234448d883b1225246e17d805c9233176c986491387c2244a48bd41311c52456a4c8e0c9227292c7074911818614d470642fb8bb6309c17d43cd879a24441f085e7107d2446b7f8f28879b0f341c9490d87c21d6606680c90776271a1e6c3cd0eb250941f08576907f018402e4759879a3c9a2bbca4b11ca01721e6c7590aee0f3410287230062234445094d30a7e219c42283970826352441f930d299a0454486483fa21620fc70848a18062584ca6943cd8062534c43388450799222e4508f3d06d63cb22bbc8d10aee0814106838707c2222c488852b12263cf4796851906d62962489c8a1265d2446102890f806624169dc804724be08c492a828b033a1c9c036488b841a08140a889048aef23441f0857711165264485c0611c2115de1f0872f023215dc29593089117222c0048129120b38047088e031c2618f4723457791fe15dc483488b825200c41ea83e1019a0eeca69886710ca211442783970742113455747598eb223444458205041a24144859531121b488c92f93bb2bad242e1028723018611ec28e8d491b762e24019804727724f4c91f80931b1608c4484c28b034124167188e271c4a534c1b3863d1a49222e565853f29a6219c4228399004a02220c8c19110f51d664688905040a08341c38759111654c46ff4759920a3ca423d83d30bbe17ec79586391bfe4ee452f8a990eb21da454d4905825237fa481d6892f79222e480974d10ce21b4432886f108a47b4931890711163f7c7ed90531f0d222e4808903120a222c7cb49058ca20dbc48249078e5e083495a80252ea9241648296df26d617547f249059afa3e52481d00d201e0884b8949018a32140c80748ff8e5e04649b3488ba0364b7c7a643938726222a440d51b1101222e44583e114950036006834691f35bc406a83bd14d123de115842891cf1c14916488b911658a4433884511a237fc88d8e0e91cb018473a48c98bb21f42262c04100563234aff805f098a0e62445c88b1192534a46fc06121612326433884511a2446c73143938726072c46488df1e4a509470648df87aa0f84b1483bb11be5c746ff48df90d24624020802b2656237a464c3930396232246fc86710ca2114427839920ca0e8a46ec8d11cc123264688e08907b1a9c43e483b840a108241cc3e100c23dba26cc21b29650e4e1ea883909b2237428783e1072637849ce852d08460eec20c8c64872758a4432884f10ce2114921850f0bb60f548e88419000200c41ca96d526720e4c0878f450e2e3e2226cc8391d0e1364106910d0a7e1454ba68867108a0e640188f2089b3234426c8e0890730f5441d8839107a4e7446e483da73a20f241cc83b119220e246ed71d1cf923261ea971d2c52219442788672486143c1ea91d108320004b6a93391e064e9c791483d9d563bac2588eb890733ccca69886710da442c8f688392aca3dba41cd005107a20e241dc3d510765c74452c8d11bfd20ee44594d310d2462441d8e0891430d9c965488b91a238aa43ecc2722220f4a42ec4bb07d51276019904f09d657ec08f43938a7e0e4c24e85fe90b3043c0818e16907f5594700483da00a18f47ec483ba20a3cca41cd3f91fc520ce327968c90371cbc2ff47f783f647123fac2030e3251920b4c37d06f20e0c8b24015802a05a2024c015009105ee00a817a8fd70054bd047b3802a48ba3cdc0152bd5) (ReplayFast.packedGroup 6 0x581498a89190bb6167c1c3888b01861c7c389879b090212941c887d50a062d923eac7d50bb658142cf8101171633ac98f47d58e3e120474f8ce1263d0e46682931f1ddd0a160ea80c306860a1498a839117f90a1613782850c9e39fa142c3d507d2219c3ea826f0686075438985db01863a2438f847f08fa1204142874719ba3a04a96859f84124282142c26f1cf507561378e8711920e740ea83d5116a219442794f50b260f8402c83c110d2462428789150a4a4f4c0648063138e167c142492780c2255248ac3c114cd23261378d33073a0754137859307c20ee42118e7f2192193c63346e789ea5b5a325c63d1cfd18d600894ce8ab3177c2ac44bb8baa0884999861508ca1cf427743498baa5b621a1c343129212ea0cfc19f2f690d0e1a483430c6911ae23588c88c6b0d24493863506922524137894f1be2179c32589151be613ec37396248c9718d41a4894904de02646fc4635929e072c4a483490b2609bc1ea839d12ba18d4327864b1d723b0479e85db12321c7c3518cd908ca3aec5f3873d09f6132c8cf974c92bb5c341a4495baaca3baa4acc6350c9e3b024aac1cb1bf1253e4a7826f12923a324a7c3490c8256e42a496f2929333144a480ab129d254e0e58e30929f253c4a48f18929f0d241ea8832929b14fc1164949a68a0d224a3c47f07a5251631c8a88927b00449aa493b839638b20e6c1cd03be0e0a1a4c39d2c160d2249bc867108a44a2498d1d11dd524b61378e9091b700bc46d49298e221e8a491c26f1d1d2476061881a91cb1c742ff48a5885a32b22d2c26f1d1512ee1378e7c85bf378c137c5a504de0b7c01b84ba85bf09bc1f0891d209e229449182df2692239216fc923073a01e41a482df0b4a0f54a2d9677295e504cb308f7692470b7c13789170b4924762d2811505bd229603c83d5073a413c1a486410ac24ebc6ff483da59e0ba225dc1fd2ace0b7a137c83d04de169416f811500f20e749c9934b125a12ea41ec5a505be120438f939284df169416f95310b4a0b7c08a95dd04de01e41ce84bb0b2624a241cc11509025dec25985fb23d64d52137c5a505be0454137934b272509be2d282df2a62169416f848107c20e7438f826f11491a062948a668b4b16943a4891d0b49197646980f68b4b20f40e5883d0cba164c34085a507c20e741de8923107620e2491c59301aa1534534483d8b4a20f2340cf210b4b1694491807907aa0e740ea88b503961a02491c65d1246249e1ea970b1169248e16f83d507c2248c52588b510ce442c2758f2928b200248808f1892470f5445a8681acee37fa32ec079073a07521e6c1631f510b7e1e6874905bd0f3616f8923292e0f3432e8f0302c63c1a1e6c9310cba249c1e6804128b23c521e6c65d1e260f3416f89310cba248c38993150a7e207478743cd873a24c432e8079079a1a047818b031e291a0632e8f13073a01e41e682df12621974102910d0a7e1a0478142df8cba0b7c7824931926224dca4c865d1e2524de32e8dfc92630b7c32e80c31f4638548a582df124619741ce8079079a14d47d2890f0dc23e7a32ec931126e19743a4807907aa0e742b083cc8cbb19744984937926e24c43a481cb073a01e41e695b910ce46fc3208dff0a9243ca49bc93105be248c1ea8e01008e413c07e81191e5a14541f3886701221f5488581272e8524ce0b18dfe926324cc4988927124624dc0e58e0e926f0f843a480611e4e525c7c093531e92235c3dc810105aa049c06e49339262526449383e110761d240308f2906863842498c2df1e72452c16f8923124e24b678c80310132153479d96710e263cd2493c927073a01e43a48348924f0e7403c891d069109be2c980d504660ef40f4826e85bf249c16f805907c20e7403c83cd0b260ef40dc823300b2164c992492b8232413a16fc92305be249e119891c85bf01e41ea839d079a249c827811902520e7403c83cd0c9e030c11983d5042214d4ac48d0110da3ca416f8f1a925307a41f0839d077a0f548f88927a65a37fa492d03522963f62491c079073a07544918925124e0f540e58e09229615847b64927924a248c03c839d03aa0f847998d87276a3822492c3e112464ed403c839d03aa0f5445a967710ce490ca538dfc924701e41ce81d507aa248c4928f2100620264a5c8f6f10763db2492c923107b01e41ce81d50b260f5441e491f8066247a41ec83d1e65248e03c839d03aa0f541f088b510ce59dc42296251bfe00cc525891fabf648ca48ed14b2725225e1de8a0a907b3c849968f6a8fd31c4c81d4681808244643dc87e90be915ee16a950e84df29a41378a0a8aef05ec41e87350af64ef22acc48507a5124671881631c8510e6802816320a9075648e8897069207542bb8e8b07aa22d40e5893b2c0a10e40ed850f07c212441048d4b0cb650f46a6832d062e14a4b518b428923143c1f081251d8e108c29290c916e910e60ed941b0ab2030c0d384910412352c32d943d264609d413887190cfe1a049c3843909ed1246432884f03b6143c1ea83e1024a3b1c48f856f07460004248491f8b825ecc8e1874d0a5a222c5b2491d869207542bb9038912f0d240ea8e870aef225c2bb48dd87c24ed244bc8970cb915de061857707c223749da850f0c1205741ea88b510ce21944348845109e462448e883b11be39ba48ec3d5116a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116453a497d820a4d3a4b4c64f252d244644c83ae902f083c303473daac6054416a96148dcf00b4bd4465d90ce490c3734623820a0ad2288c9691be90fee35f8af0879f176c31193f30a721d3c3c990de8097012c0508022856b15349a741e7832a079a116c2092c990736353917482d3181ca1e9406817302e441d89110172176c1e79683056a080c11980d1045a52f43e3914304564e040e5842927e616040e694870eaa05a20e6d13107f505a60b481cd049908b605c85db079e5a0c15a8203046603441159381039610a49f985810a2202e42ed9683045a0fea288c755039a44741c1422d8e7a080c06d802f28521f0c3e388612312450c2888fbf035208b4126853f06a658ec30345119f72386c2888e5687f7036c72a83fb12f90f3e06d8e85102e036c7a0810b079e02e40e5865d297a1f0c427927312f9197611581310cb925f605c80db210e39541ed804126064e0232ec4870cba4fca4bbc5052d79205e1e7876789021c7a1e7c0db1e160f3c3dd8123017208ac9f990dd01b63d0416a89e0879f036c7a0928b01720e7408d83cf0456072c9f990dd1e820ef416a8b5c879f02e411980d1079d02e63b3914b017224423b3c767102d25ce0bd919d221923463c18b688ecf036c798839d01b61d9c4684949877a2e7a468c8d11a620bea3b3c0b90a6a1d9a2e2c4ff0b8914d601980470d8614d23b3c0db1d5233dc40d894888930834abe443f9aa218921d2d6c70bfd02e61ce80b9077225cc1d2881700f2036c38f891b08fa120421f87670dd225dc4bd8a7d11160e1c29591ab1876112461e47679fee34ac7c640b992e60e9440b807901b602e43b3931f103525ee38f847f123225e62ad85632f5d25de2ed89758e5e08243014973902e558c3e39143005e0e6429f815d00f2176c4b8d10d21ca083a1d2c0db1e62036c703931301b60e94703484792be47821d2c0db074a4b1c7b043a58082179c304859307491d9e35c82a105361ad46b687672c0502e666080b8874b52f442387ad186a1f0c3e381ad0d22213c8c48815074a58022ebc5d72dd9205e06d8f5d2712205a48ac17b10f9205e06d8f5d12e225cc48a89110bb6036c7988e071e16036c78f81af0082441444e87b70a7e180410688171e81245606d85db1d0a00cc1e995fb122925ce4b8897301b63c7c70380290e2e4a0c7af497381b613ac7424971856a036ca8e8e84856b036c15a8f5c8cbb049432e42b58bce0ad406d975292df0434a4e87cb0f9247b4929896d86de090489e814892d7592c459848d0cce15a24b4c8c90362379a3a8c7510e96149a4b3c8b307a5259626a82aa92c71b8c3c7873492bb1e3ca314959902649aa288c3db0a210ad615a89591d1a25744b0c39d2e4925761ce895d01aa108c793975f14ee15347bd495d8066413c09480472446554c08f812d01ca05c400a802300da05ac06782cd05ae3dea4acc0db1ec5253e9a08f2c9293340476e47d580564ec216bc1890a722f2215ac2b505ae08146e042d7a1c2244215ac39d056a1c7c16b87d5122a5c92496ccd92c96204c3ad47d58bb608343ea910c924f2ce459a85a11675248e5098a110b42285216bc2d70e3e036c1ce914b122a23461de93250c97234472c864b1c6d2456911904f01d2047a41fc40f01490b5e06d839d041a04a41de82d703d22e4c468883f1cb2192e6808e2885af378438f84650bb6036c16b864a856b0ad448849138e2e1d6c0979435002e03ca15ac2b510e33a2c73f8d011cf90ad61ce82b5041204947638301884643244f342b58bb64434a32960519b221c415a81251d8e2d245a3859b0b4e2d141808b2a9223036c74248dfa7863a82468d423205606d47eb48c9a84637a2451c287052607b46b9489d80564f5c1cc4871a21a176c3eac7d510270a5c8b5918e85af3d7406d8f31269603f406d802b1ec2204c43887b90a7e490c16b95ce90e300ac9468812907f38dc0948eb68fab44342ed83f719b2519426a963a8c97036c70393b51d091696a578e6889db309c87e44bb914613b20d0c1a115a90f5671c86511ccd0d0e9a183d285bf310c0494285821a3dba06dd60b01b509be3e294bc83ab321c8e940db81b607542f382850686057413783d507c220fc02e8ef3124e140ca57856111910756142826f01b6252416f828507c209bc48884bb03aa1f5218fc001072d07561a188710abe0c7c1048d4d03a90c7e44e886d23da09bc73f93f91d01075649683e10a5609bc489834310e2157c0ea82850e5e08246a5859f2cae4c9caa384b3063e5e8c3a08e8889770a1413784bb12b23be431e8ebc8977227443688c1050a09bc1ea88df1d1512d63978c9281b7036c2f3828504de0f844a4805c81b71694142826f1292036c16fc26f0c9621c206dc3d507d221bc931886d118247b4433910b0686164c46881d508f60a141f0826f12220f4c2e5960501860b7c01a81db10e2145466e8e7f04424ccc9fc8e810e5e08246a58d4d030e59d4991827504e224b40a7938506de07e425d82d122aa03ec25a8e7b01fa036c0a44871850a248a2d2c5a5050a09bc4a48959122a21c444e494987c223444934915850a09bc1ea88df9d1e5c6473f48c990ce21944348845109e462446f4285850a072c3eac26f207112966f987471bc90e463b0852a850b4e4c2ed81d5068609bc14296050bfe) (q (ReplayFast.packedGroup 6 0x1c7c38b8465203e3e6408484be861707a472681b1140d09a605c84e10e3e11940f085db099a09a47248e4b1c76386427a8031088509a605c84e11ea2176c05c83d509c21c7c41d84cd1e5e3cfc232850f021e0d9c0d7802927da524429f85530a8a105c2ff86f70932221c441911f106a4624435830b06124aeca578269007a00fc7d78d9f2699133605c84e10e3e11940f084cd1c9238ec0878982899b13841ea871f0912122c05c80c3107611942ed86d3184e46742ff86f71e7e13340d783670fd241a42819213295e1944436907123da1c7411e84d926391fa61b3810f0a1e1264443888923da498c11e923724a1133680f9021021e52bc93b84cc8da713841ea80b9107607840f483bd1a2e408c2a686d289c307843f4935f0e2e014c40d83c329ca138445f48c991a6564c17447e98fd24d7c029881b03c20f0ca728899117d1fa61ea80c303c22324009d35f0912122cb4f85db265215fc8ce822f287a17fcbd982e90fd2004c48948c98a2a14941e18a6680274d7c3f485db0bfa1c7400948a59a023d1a40dc57f2f660ebc37697848a7b508c79b4013984e4c742c2853d0026021a3f4c0e9117d1b4e01493ed2ce206f2271c22b09c623549f9851386be518a1eac51307aa3c7a125d4a30495144e1ea80b90a263d3a2ecd3f524824aea289c51307aa1b4c67a8cf903c237bc2bf93290436014cb1b881b075e3adc76c842d035e4fd420c81511096210c426911323da445c3e085530a8a4a840f883c90bb206bc95d823d00c6001c01e803f05620cf42018da08da7176c36990e50fd11b4e28985db0afe463cbd987e92c6e083c6b386d2903715fc029881b0e262942438d31d26bd1b9e3738a1c8fd30f54b9046e7943e0bd451046238786282a29ac8e52639144e1ea81e10a263b74a508dee8a27078429a83d50a26188c32587e91cb1188e72c854d166e386ca5a897d1e8114d6a0583d51ec1144e1ea8e850a2607841ea93451cb1144e1ea940b2112115e972921487ab02e41ea8f1d07aa144c73e43d587aa030c40d81e10172115c29a8ded07aa39343118e352ac6193c3e288670e2652c4725462383c2115c05c85351bda0f54a5a8e3b1c9a1d9c3118e188a6b115c29a851387aa55042ed87d30a7e25c222bc5130172115c741451387aa030c40d845703c255044648e8b0a9a4fb222bc3d5123a115c01497a888af115c1ea449d8bb6309c1e986d324ba246222bc71328163dca1eac3d51e420f549c48e7c87ab078424e88a51236115c9a283d51906397a1eace610afe5ecc3a68e670a2658dc1ea921e88af2294373899b03c21274452891b131621c44ce84f1114a246c24e81e128de086c90a8c350f9647b44d085131e7a115c0c649a1805a1d34bd992250afe3f0c923903301c608f482883610e4a1e924ced0312f8606324c5d40b1315138e115871f11aa138c9f9498b845658dc46a93f31316428a4cdd40b1149266654487771515265e27283ae90e321c4a37491b914a1274283946f043600b403e87cb222e4a841e391c890e3086c0168151242a472443887ca914b3a1c4cb846709ea0f5c48d849d00a6579c43288611d1615fc45297b2932f141c24e891b0a6a07844cb88bf024e014c4cc81af1d7659849e18e929333078445f88b100a626645058a0f078614942bf84dd2f6526660f081e903ca0b242bf97b3075e13942928cde932f176c11596370c4a2354777898b89ca4b5a452c8a5075d261e21684ca9237141c24e8535036a5504a37821b1cfe193ca91886d23da08fa438c3c725b514d60f08de2893b127405c8f50893b4e244cb41e183961274438853503c23c7ca3a93451ec121c60f08e848fd305444c3453581723d3c0f0c1cb093a07843f488710a6920ce1eb883290e351d4792864f1cfa145490f47e98172078478e453583963a9429a8f870fd21c4c7ed80ff294a52ba3f4c1cb005e3e1c4cc8fd88a6b072c3b389951fb107860e581e1093b14d424e41e190e2246c4c5802d28ea072c0f095630f961f1c3e291172286219c97887e90e2645c44cd920f2e7619441e389a3215d266e016899e8fd352bc90793890fa61944851853f123242ea0f0c02d03c215347d080ff29ce14543e28d6510ce40cca5787e883c34d3cb3881e101fe1c4c7cf43ad875a02424ccc46d020e12fa4c5c91b28ea262c6808e8a9317072c73f491b90e202e44d089991236266c4ce85152ac61f2c88b898b078e487c328907113475414b39499d806257444d0499b839600c480f81e1133d26664d08031018602e4ab187c722864bc44cc899d1036266a4d0c03110e202e474b89a11236264476649a183963ad401880c31d9e0f5c9968ed110364744766499d990641ca4cbc0b91d0521c60e580b9132e04c404a821b134251d44ce88709343086c741899daac61f2c88b90ea932f1d9c4cb9475133a26848518c831dcd2686018850f2b6e51d401896591ddd267e2878d64933b00c42a692f1109a450c92c8869133a193c9a2967123ca3b924cec1cb14fe50a40e596e8932f1d9c4cb80b91332266e83483d71315266628780312b6d265e3b380b900623b3cb2c8ecc932b00bcae84993a7320eba4c8c50f020635924c7d57113dd263628c850320f1262eb9d8ecc93130a2c1c049878a9a438a4c2cf311a023d824c1c031097d260634c86ce92ff) (ReplayFast.packedGroup 6 0x7c2172c8c90dde0b94bdc916083e30e1c76381251116278a054c0a903e2013431182c900d656cc1d5462383c2188c054464ba1e214f479646239d8e049431190f103064362311c4230b57321c4f341f183c202a4763812513da1e2c42389ef13b643c42d18f368153176c0548711002607c401a804d00da075cb2a88c90e3a01bca4181e11d8e04942d587910c960e022d5c76102ba27b44f789e313e2277c4f085a12e2d0666535819914d107c605487110ec20784009815d0bb63b1c092970f13da27bc0f8979103160b2c15e82c313e2277c4f185a122fe0bd446489e083e327bc4f6871d1b2e176c4ed85a31e6e43c4190818326c616ac48a83ac8153004c6518607021200d4026806d015201ba0e3cc2f18460bf462e40a9802605bc0b280352522071c0eb85db1d8e04940f886232906198c46480a92f7a1e54325c34f0c4902a63b0801302ba179c05446238f521e843a797bc83e3176c6138d450a4a1d143a681f08c0b2d9c5b082f516ad16ae2ed8c270e3a1c4498e88c91fe516163c1878918c115de19c95808abb15745b38b39046a2d422aec55d047208dc597455d965a08ec5a7455391a6564c5d2454d9922153464b878518a915363bf877d0eee314a2a2c7650efa315a29ecb5b16a62d6417c8b5489c3285c50c8a1489bf0d7c15544d9890a1b62266ca6f14da1d8c538449d8d765a1a212c4251e811266494930f0f45110e52f8a610ed62992154c9230552169c2d18a92884b3d147a6850114cd0f566108c2905ea30da1d4d1c7148e0be41818a3c86b71ea43a5930e8317257c0c581ec8153277c4f089f313c62d6c36d80a886730d7c1ad86248317437c0c541e1824a078207ad31d01e9078676381e08617249c18585a716fd0c2e5c385a31701090e20c8f4283e318841d384ee83034d3c77a8eed030237ea0f0c01303fe2772084cec7024a0f0c4f24013821202e40098f4e80af1e743cb8cd91945004e2ed935f00261c4c23e80570afe5ecc8c78bef0939015e1ea801326be11fc2ed961700ae083408c872f2142069417881bd834a0a241a6915f0675069619c83370576457a02bc1091e3e0f54009810903c2069432581e900ae359c44583871721015e1ea935f0bb6004cb0b82ef02123d040f081a50c9607a402b86690cf636d46ad85690a9a0b545d0405787aa4d7c2ed80132c2e0bbc0848f4103c2069432581e9037a0f5400985db2c2e04240f081a50c9607a41e1805300ae5494a728b3102b6280c0418022837b0f0cb4f85db2a4a2e7c96682ff176d069611980d10751004e1ea935f03c2176c0d2857f2f66463c009820d1bc2443418596fd12ca15742218483253210949a385b71129004e1ea81a526be004c029881a80274d7c243848917de004a0d2c1091e3e04244c2883b07a90426061810905f606920dac48107a5069605c81a51e3a0f5408485db089206940f080b91c0a0f5441d81bd07ae090c0da932d0e3e04243b382ef03c207a40d280b91e5a07c47cc424387aa1c7c084876705de078405c81a5107607a48258fb120460b540d78948837b1c7c084876705de07840f481a50e2602e47a28faf037a07c616a8948834b042438980c30bb64d7c23e81a50616309c37a8918834b0f5406181090752176c38981f11e4a06941068de1176a4284012853f12d224049bd41a583e207846ff81f11e4a0f549af85db0212585c17781e101860ea40f487131e32508c0d283d701860ea478c864f00565624b0e886d0a7e47b448c95151e9a0dbc12141a59e8a069450341f183c20f5408481f101860ea47008d011c1907c61ea810904c60f5408481e101860ea40f481f1036a188a0f8c49907aa176c084961703c2030c1d481e90e2607c40d7862283e33cb479e8fa120760f5c280815105aa0f9c433910b2db607c224cc3d50212246429f8499036a4fb224cc9190a7e030c1d4853d27d90ea69af87130bb60814a328c271ace4b342c28c88821302e40848f1d07aa0ea46f0820d01864d7c24c84430615126608481e11bfe042479083d50212030c41d83a91e4a37844b4969f26be08340f085db0a1e0fbc24c886d02f6120c3d796511e3215bc2c294230b5619fc29f84bf8e56181224cc3d5075237842948109107607840f48f192846143c50743a9821202e42708f1c84d31bcc1744013a6be014c009881a82130ea41ea80c30212083413484430bb6078405c910d19b20ef426a8f510a1e299a1d4c0c3021209a41ea820d0752110e2ed83d30906309c4b943a987aa176c13483d302f6042410680c303c25194395887d0b0a188426f83c3075109a60f080b9088609a4702444384d20f5408480b9041a443429f881d1ea509a61ea826902110c2e2ed857f191109a69af8de1041a176c886946519121cac2bf85850ad1092e32e95e682130f5438f82690e2e0bbc241817b01721384061883b03c2176c0848e35198e38ec70c82d5049646742ff85770e3a394c1b48651070e30ba125c30b1c6904261ea871f04d21c5c17780b909c2030c41d81e10bb63cfc08481af08863eb49f68d0105aa14fc835910d0bfe15dc38e907106d21944509824b185d110e08481af01720f5427080c3107609a479f871f090605ec23281e10bb6110c613919d0bfe1bdc08783670a1e4b12221c1e9112d042605c83d509c220ec1348f3f0052))) (q (ReplayFast.packedGroup 6 0x17fa0ecd0671dae41fc83c88331e79074e8a58012839f004c02481cf0172158c2ad853f0e3e1ff467987ad198d073e02483c1039d060676785011d9503d6830850d20d502f68258f411d863d144198f2c81432ff40094073817a111a02acf411d86411c7a2802f2c590126009804900e65c3c2bf97b30dc6176c8c78c270abe365c02a87f10e9a099c2e093270d2e4d8cbb2867e80ab176c2bf918f2f66309c2af93291b2e518c4ae8da90f22503c1ad81d904ce10ec02a40738092176c009855f0bfd012600980730dd20122026d58f095d01260098073009a127402485db1b2e4b34a74809f88fe11f4a9685fe80e7012438980490026176c039809f01420a1c148897507010286009804912f6004c0248073013e176c4ba8386813f176c0ff94b5262a309c5e58d670ac602841c2407380922cdc07a8073052a0a1c1488293018603446648db11ab604dc0f68db5037204ac4fa40738092004c6cb807312321c8c43d809e80e701240098d970bb601cc966801300922cdc0c080731b2e176c0e995cf26be1ff4177852b078610941d486a92a15074e00980731b2e027e2b1809e830301240098d970bb6167c2b1969f013d03d602480131b2e176c1198bfd01a2309c96640a19b2e0a1c04fc7fd26bd01ce2ed8c268093004c2ed8049030200d4026849d00e6131405080f50e9e09d40e9809e84eb08242ed818526460c8418684232cae13649b7940081eb004c262852d006a0824b58804d093a365c07a875505c209d433f84372ab509d610482750e560ccc1ab966481eb004c262852d01ea075c01a82092d6259d4026849d1b2e0a8c303872b0e3219fc241876e81eb004c01a82092d6201346cb822d030a09d403680cf237a10f425d87648143004c0248073098a142429481810c52028414c80f515160cb403595cb08821014249432d8026012403984c5039f142434040f581420a2414c8181009a004c01a81ce8143004c0248073030200d410496b1009a12746cb80f52e0a0cb4303872b0e3219fc050943d09ed0cb602680bb012103d6009804900e613142848529030200d410496b12cea013424e8d97045a061499182a304ea4e7403680af0c0e0cb407a840e8c53004c024820900e613143a542e18bb61c6417084d889272a2c4bf89cc85bb29645458785151105b66008ab480e7060403980130ac6365c2ed82dd122901ce0098181009208246ed85db02da01cc0e981d7013f2f2c1c44073802601241048ddb0ac605b43658181006a176c04f829905120d4c1a78629009a108c0678073074e1e0a04fc013009208240c080351ae6376c2b1816d0d9614a4026849d013e2fd41c482c526be124ca96840b080e2252249c67510162cfa04fc013009208246ed8181006a14242b1816d0d9614a46cb864b00b2057411994990fea2ff4b64832708465acc5998b772c422df45bc876b013d05b6024818102da004c0b38493002608240b381770ee60cca16ec035252105b600980490412376c2948d970302158c01a864b009a12742ed8d73226e1dc40b682990f121c64a96918f26be0b74203877c8f13004c3ba80488f0714a43bec0cf112905b60098d970ac600d43258771041235cc026849d0bb61df438c963b2a5a5ee415180a105e204a40b696408efb1dd4009477184120a2413887710e320bc4198914b02391dd6104946489271c642494773a6be1bcc249477184120ccc17886f326bd1dbe21e80a109ed1d9621e8c068303004c02482090bb618040c0970f00260f0cbd2876526bd07c60f8876f0efe1e1454e476f94c21ddc5314765890632fa3a7c2c304591d2e467913f030916163c4878314c1138e3be8584897f00ac0178de28303004c02484e3097e06041048ddb00a62fd41d6440fad6627aa0c0c013009208246ed85230026012410485db0c0201240098181006e57ea0c0c0130092082425f840f1bb614fc0c044bf802601241048d970bb64d7cb4f848909165c3c98e952d097d103e00980490412176c20786008ddf4ab43ba8d9d0f0e2a7a207c4e30026012410485db0dde1c640bc88a3184e54b4207935e8ddf0f0c5378a670f02294a36cc6ef0db1138e00980490412376c2718bfc8ddf1bbc5c3878716cd1bbe3c488d08db32de45bb878516c91b4eac387a283030604b358f168b572a5c54d8763153115b652c8a890ee62a3a0f0c7830ee22a7a0bfc99915190126009914b009102a65f48bdd05ea2f8a024c01302fe01340f085db00922f2c36940498152004c2b1817f006a01242b6804d174e01b2024c01302fe00d405481e11d8e049402485ab03ae059c39345ab884643c42d54049824a3b1c0268013006a01b4211970f0d0a012450194da8093059c026849d0ac6365c2ed931d0091124e026849d006a4a44011849326bd1b4e01a83811f6a597a325c04d093a4a4443846239462287417e8a1e82ff04940bf455394be293c17c8a98830306047b3440f88164b5a0bfc0132e1e05fc2ed8c270152158c6cb88710f762772172d7910586062a0bfc5db184e004c05485630a7e07846cb817302d605f40bf85fd2f8e21c42a987bb26be192c67d840f03060292024c1d7006a0124b8282e5067203da221c4430c461e143b98a9e8cbb26f451784591449188e54b876f15350eae55083a91e9907c654c8a970ef6297a054c0a903c2) (q (ReplayFast.packedGroup 6 0x81455382632746022c007811502ae12ac303809129d609548cc8aa082af4e8c0078761040a2a9c3b081570ada0b1cac5938f070907660098e8e839b1d8429481cd039d074e1c3888b18a1073e2808a88839b1d8429481c7002618e479d8639039a14041eb876107ce219c92181cf040a2a9c0ab96b52e7e15b20e7ceeb07e23b220e6c1cb1c22080c1eb85010ec200ac40e853f0c0e462c4989517064e15b20c0c0530e820f5c280886503025014430821b0ade2354a5583ae838f0f5c28091ca833714acbbd4199ad023ab20c5c93b1fb505f68c58289038e4efc2ff4179846608840bc9597033102e631d83df0e821d840098221031602e40be847304123e320cccc5f228208cc11080b31839062e31d83df04b5061e7dc84731f6d060602986390a020f7c3a0886d10ca501446088610ade31ac1d783c9130d05f65538c0e82f7004c79d4179983a11e460940b98baa02e4ab24177992a11e4628415fa26e30ac5ea815f194905be0098f64817354ec30a404b809602e40b7902a82db116c0b641758bba16420b7c63b2131059e25f91ce80ab20140b3915700a9059e52f82351471027e1e8809e817318cc326902e809719444b486392085012613483d28027012405c830d0096004c17d951d03b1055e0ab81e1152e1db454d4157951e2a2c3b58a8882470f4421f4109a84609aa00dc77b003501ce008807281eb44dc3a540e18efe151205ec6bb0581028614980a08153120c9b740a1853a59b202ac237146d012e05c8049017a0c3405087230096226c3ce83b900aa066453390610a0e41aa02ac0b9009202f418680a10246012e00980b900920c3405e85db01421c9402580550e22232464580e10e460ee41ad8bf702de3cfc0928ec70151038602a80b900920c3405080bd0e3a2c22054cb6f0c0a16845b84055809602a402a8013017a176c05c8049061a02843928c8b0e3a1c8c1ad8047006a4bb416b40a9809602e4024830d014202f439280130bb61e3402a80350c4214e468f818880ab02e4024804b02120cb2025c0132296176c02480bd071a02e418680a10bfa004c08487110e4a01540bb92bf184e210402583bd0151015602483b90172012418680a10dee02f439180130bb60e3429f872500aa03d40bc85fd01c202e4024830d01421bdc05e87230bb60e34084853f0e4a015407a85fd02ae0a5c8b58bfb172616745fc41578bfa347c42080a88213074c00981ff0172012418680a1017a1c7439281090f220dfc0ab93f30492586a0abc0bd021202e4024830d0142048e3c882668213004c0ff80b900920c3405080bd0e221c9439185db1192309c95f822b270209540cd81d115aa0f3c40c817502460bdc79f40f5a0c241cc768906b08ce00bc27a811129f102f6009914b009202e418680f50e26103c00980bd02ce05ea070c0e10516042207ac0bd01720124186801302ce05f40ab818b002602e4024830d014205f40ab80f482fb004c05c8049061a02f40b3840f02f7176c5e5817c81eb02f40b3889b0bb60ef407a82e5175d059e2ed81ff045613b20abc5db0ab6158c48a410982ae4cf205ec013229602f438980bd084a02e4024830d0142004c0c081cf006a011c0bd82750212061c02396d30bb6309c0b3418797920b5c29c818704120732116c6650ce61cd20ecce832d8630d20e7c181084a02e4024830d039e028207ad0611c9a41fc8118ed101ea19441f7802727fd05ee8ca91630d2e08b40bd8734839f0ef4529832d22c629b453581990781060605e85db184e004c0ff80b900920c34115938104aa066c2c781d1070502f6009914b084a004c18b93150172012418680a10e5e060421e81d9017a073c2788320839f07640b7916305ba1bbc1709165039e2cf221ec42522190c8619081cf06d2297a21dcc7118fe30f218bc1810172012418680a10a46458c7ad850905b9060621d84250172012418680a10026176c645843d062e076424997b90c42163433286730e6a1d9c3cd811b1b3a1b64bb781808927518c1af844786ba025218bcc8b0412167c38c943d030a09d42948d2d062e5acc36c443d802602e4024830d0142233c8ca869726c60a3411686a70e6a1d9c1d6443ba82e004a212c0b900920c3400985db0ab6158c48a8424815302a405e404b809654b2212c049081f176c38f895919b10f063c2907e861b030c6c8418b808e5b4c0bec3870e9e0e220b3d3d32e090286050944282133b44811906b01ea073c4b740a18026158c2ad80a10bb62452050c0490772004c05085db184e00d4ab040a18026519410481ff0416028402480b90bb60424bc8816f05ca062c05e82cb02ce1e8a084c01328ca082410580a102fa2464084417d80260124a32820903fe082c05c853f02fa02f41de8a0b14de2904183934f061a20c4768435b9da24e24835432d877a29a45298a0b14d6168c11d902282cf234c1d4404b806a075c0b3804b2e090c369a78eb4814302842ed80130bfe1c7c23f897885c340742809020839f193432890608143004c8a580a100260b8410483870172012405081d9039e1424294854d002600d402486b506190c8680e85e91d690b863038013039e00d402482e10d6e0c361dc956085c3012413341c786d2071a13ad06720fe3cf4327906720e2227c76b4073881a01ca133c5db19b1073e2ed81d3039e) (ReplayFast.packedGroup 6 0x15bc1e3884b26f6478c3d784f10a3217bc2d48eed0dee1af484a440d8d96103436c46e185aa583a36cd5e11edd1b4e0a892f929791b2e36586a91d1d1b2e77583d9005624dca6846a987b2574a345c0770d163a3a0e0d127239a0702345c3e101b11a0606689cc89f713ec79a42db85b6576a026d6510786159c02694e48c97158cb4746499216381231ac47325d10bd65638ae105ea2b5a314d11721ce24e224ec49d1bf1181627d8e5e8bd3003c47145c99fd21fbc83545578152155a2dfc3d91a82594ca68459f95e60bf4567402980523c82205c515004e102c474458fa47a15b6064851527a10136029847b086e15641e985dd26c24d0c86b88d50e5204c426d8505009a1a2c6c580bd0236550c01c82030309158e02986f5086e156e8f794e48a8b0cdc3d24523ab7e10c45f04511853a5c1a286c5152391141623d843709b61b9439484ae83935c440e4434783660d1a19bd3012b621c9419b450186aa012227ec053117e51bca4f8d7b025a039448444f5878e0fc6081846d07e113b61f686390301136644c84c5a8760eba25dcdeb1bca5bbc6fb449d81b237da249c46d1bf911e624791e688eb37dc3208df488b70f840098e10887f080c39286d306750e9637883a4887b21bc931927a80930ba43788048884b014ca3788bf044a04b4412440f8baa48d4950440da8561f1443380cb1169102e3e387c92312494c06492b9219a05121f8c3f111cd0ffe102811f01150f961ec83e487e30b543ed43cf88ea5a0417c8d7e878315fc4cb8626874b1bcc1e941c7808e240c0e3806c87234e9c48f438da79e4bca1adc0352e0a01b2196d11721ce583a056c0ad0c690c86011867902b50c5e2b796c4861b151c9bd42ad806a0ab2172cf351e763cdc3708f2e85c3036c7ac42dd8e4a196a16bc00126750b063208c6e855b076cbc5428387b6254213ac7a906a61e82134c40b081a03e20f1c053293e50ec0f190ce83c31a3cad241d981b63a0a0e9d395297d073ea118510838f5a247da41bd87a606969b083ae832b06540f241878b7e57342e4417d8bda275a039c01d00e505e60668b0c82ef00cc1da88b681c300b4a7c40b981723d7c06e80e10ec214640bb81790c7207820bcc0e10ec203740bb80b90a32004c81f865103c105de05c8761002614a47bb86390a322a2206ec0e10172004c06e90931db640a40b7c63b02af0dbc09dc2210ca6493a06ec0e10ec214640ab863901ba14ac0e940dd827605dc06e4157827602e407080dd0ec2004c81f865106de05dc960413b802602e4070813b07da219c3e294bd1d1104ee06d8519207e3bcc7e590770ca203fca7387cb0f9247b4929805312d9038605c8f5f02ae038410280b9002605e43b0816f1e8a0dac09d817d0a32036c1f6886f24c6052409388bf1ea505f6102874901b64e8c83b800f039d05be102872f2d065a3cab48119034a06f492d415781723d7c07080b90ec2055c0cd8f45256602e40098f7702fa3a220abc0b9002614640ab8f4506d605bc0c3810b02023a720c3c3d91e8a0dac28c817d039637cc1f3886f24c641120bec02f055905be7798fcb005e539c06d87c920ee494cb5f81270c9223520abc01301720384b47853f1eee072c31c83d9097e5872070c0b90ec2004c28485291ebe25147bb40dd81723a2405c801301ba00bcbbb82ac81bb3bcc4ca90a681731d840098157030e038405c816f1e820e1c44580dd02f23d943a0817d1e6105e608a808a81bb1d844458f410a0a004c0bc8f650e820f7c0be8f9b050604040958d7901ba22320bcc76100262a9c7b2874104ea317a0b7c76103b102e607081870a0a055c3b0801302de1d0405c81771e820e1c445817902fa071c75b417d8ec218ec62f875d2602551c0be41c78ec2222c1c384810722004c16041798ec2004c5538bf082ef0e44bbd40b982ae03840b787410a0a1d8400980b9070e222c0bc8eb71d3218ec0958177038e317a0bcc15701c205bc05c8a7d0ec2222c1ef87410a0a004c01780810f8621846bc8f9b0c7605e205cc5d507be1d04282826901723e6a160cc572a8e462c1d2426ba2b645eca7340e1830e055c3b0801301c209ac1028f6500c21d249d1808b001e04540e78f4e84d7055c0c380e11e820dac28280131eca0184742802f021602043e492532d7e049c45f8f4e81c31d84009850502de1d0429580e084d311cc095933081c31d841018aa70e5e5a94b47826b095e326c352877701c2217c64c41878a0a055c3b080130a52061c7a0836b04d2074c1c382c10e0231548c58c570e823d92160d08d0c76409a134c1570ec214a413482050ec2004c553850526ea05ba133c7c924a641220c3c7610a5214140ab8013030e05bc3a08267041a2a9c13a8c9484cf055c3b08529030e004c0b787410a0a0b040bb836f204e099c75b42c182de09d631d8f3084d71d840bb8c9506c2462cacb854d2f7609320c3c2030a0a055c134816f0e820f7ca8b80fd0226061c7ae944f1e1622341ff426982ae05bc0e582691db250846f742699eba099e9c890ee84b700bca7d41e18a5613f40e941cdaa8e1d5c37683d282af055c32881cc83b314ac27e41cf839651bc45f83ad044a53ac14680bb21a20954a7285b503d5055e0ab81cd8ec214ac0e741c798ee2e3a0abc1cd038e004c31c8f3b0c7214043b0801303b2)))) (q (q (ReplayFast.packedGroup 6 0x533407e88a7117d069e1ec83d72181031e17184f12395021604283e10183004cba7408581b63a0c1f080132d3e01342b180852d1e5d3c1f0801308f60f4c2e58e811d1e39f4af7886722160304ad492a08183442c6a08e7a810b5a7c2b1847b07a615640ff81c5281a2b2c9699323086e02a42538942801b034400680db010a3d5c06d802b07c201dc06c8ecf19e633c46768ed507ae2074a57822b0ac214fc2a8854f0a86219c7688ea722164a3c0d3846f08e611c432f8e972862002401d803f007a025c40c82a52e2a209c76182d3291d021600680851d1a320c7ba408580ee030404283d70ac23a2a060c07700a63a241eb94af0a062194430868b045636242bf88d5085a2284313408580ee3a2202dd45f0baa5042006c0db001a3d5c06d80771d050036006805f01a2016c06395e102aa03041f083c301920334b4f923d010a2a9408d81fb0381031e02d8e8c810b3f3c86194e701fe14543e387c5269e462443392810b460fba02dc3e101a200340e2969f00ee0364747822b044e0f04b6e838311aa12e41f0851501920f0ca7284db09ca2bb45d68c1518e60b34454818f087607ba006c0db00b600347ab405b80b63a3404280c1018e08ac46a81270262163a063d0172816430a060c3c11f01021601583d90a19003606d802b07c201dc06c8ea719e233b4006405b87c20344029969f00ee036402d822b07825b4c46a965115d60354093858707060a940158399109a1f04424925307c21454064962707860b040a5803f007a305c6858d072a6d016e0158d131d663444006c151223602146b1884b10860304063805b0356445c00641c180a608ac11383c12da623541c1965102625c54138837922de14cca6586631fd9060647f890709e25302042c55122365be4a63884b27da063c01e9117068d017e01583e101b6017c04280132a8241b40c0965920e9060646b812701b655041f0801302624f0c7d9408580be07040688181010a0f84292851508465baa0c0c0db1ea23dbc1c9808507c20604100852527b10606a3782250436014c6bd88bf010a036c36083e1030204b440c81c9040a022c07483d305c215e4b2842e187c257a41bf85090a5228a20e4d0a5200652bc2ea886722164a820c0c3ff1ed9021606d80850302072418683ff21025c7c8768fb28393036c94382e1019643b47844181a8de0894029969f27aa0f84042818104020de40e483c72ca24bfca4086792ad63e021e3c0531af65a7c9e995e883931aa4042418180a6598401583ff13f2267a042d3d301b61b04042906d20de08149d1914b0116003c7f48d7b27aa598408f809906f257a48354085917e049c04292e3229603f485883d90a2a10f4a684085810a3dbc0bfc0db0d82014c9ea8379040251bc112821b1af64f4c1f083d91eda57a4b2885d50ade4bfc2bc94f107a65a5c3fd408580a659841ff90b11f8a400c2df8f4880bf070406880850e920604aa083e10a1e0f1c471804f0076235c458822b0bce036c0e484210852017c097881921a6094c6d39527058e14a40bf8f5a80bf036c01581372b220ce412985cb0352017c44e87b90aa252a47f54181878e550446b80db20d206042e7812f1f5a59bca5743c791c6013c46b954101b604d409881810a1e0b047aa88b1045610a415184770a1e036c7848f3f05a3173c1f841c98bce23e20c0c8e3009e22c411595410d820a8c1b88fe90b92058c23b9046810b070401583cd0302072410083c70c82044c042800f0126086c35486d8839307041e6818100560f1c0e083cd0302072437480db20ee3fc42a8881c83fb014c45f83ad0176264c3c941c9a34618bcae385651e35060606896990302080436592e302263dbc06d86c10056173431795c72f322194434853f23125c54b57921b012202ec0e49069283a3eb20c0d69903024b8c0fe80fd05a23dbc97181fd006e00ac2e6862f2b8e5e6443388690a7e442c8c496af0126024410d80e50046053c0f942d1ad32036c20685a91f8e3eb402988bf039207d605d83ac8303036c36080d10872102c8d185cd0c5e571c78d8fe91ffe219ca3788bf030246fc88585f30436089409690070dee07d41bb82d10aa50f360e0802b0bde0f3494383c70c83190417086e9a8de086c36cd6f91e51190694e91a31e050f36015830d078e0f32186c02b061a200a1e6c6410db20f347ca46d980562642320d29d23460f947c445ef81b6070406886c10bde08043658f6f00560f6431795c72f3221a429f91892e2a1902365cf6f23463c822f7c6cb0bde047c97146cb81b604c445f8f508c835abc9ea45ef81b610e48d185cd2b8e3c6c7f4886700a651bc8859661043607d416a8f8e8b5311cc8ae87cf20a910367e090691e8a0b5445f82e7143d102e21c91a30b9a571c7c797371ffd0f1e971830d81fa267a160c02b0619070620681c1058208ac086840a858301dc1f0801301b6550483641c1881a07041e382c0861b190418643c7aa82036c1f080131d9e0f5c23395e710ce4a3c76942c181b6550476641c181b608ac1f08013078e070476988d5024e04c446f41c1878e16a406d82c103823b42160c3c70b5208ac46a813107c200ac1e194e509b6141c4cf82c122e116a60ec83c18456014c1e088d4878f036c11583e1002600ac7748ecd00a623541e08ee72ca2158489386410a8e) (q (ReplayFast.packedGroup 6 0x360ca1d85dd03de0eb2125c8bf024e00ac1f0801304963d14085856c849751bc10d80532c9259847a680e31fa5089e112811182220f840098f6e822300ac1f0801302210896006802b2abd07260e494bb0fa2185430986dd0a5e4bf20e4c6af0d62185a026c00b018e003402681c91bc60b046f1872f04060f840098a2310ce52bc73583d907da0f9c1c78e6c8393013400580c7001a07241128df11be6143c1134225801a031c005804d039226541c941c987c214940e48df1083237cc1f080131bf2080c276824b29da37ec37b80fd06fa15120e4c02f07c2004c0e48e5f1cca13b411241c9805e515c08683d90391089672f8e671a6a59c2026c00b018e00340688225009a378c160c0771c1d01361f080132d3e192c0264225801a089470484791bc5089625f899f1c110216283860480bf00e4011400b80160214063805f001a09ec08a92e3058202a608a8481040a47ac5f2408581b6031c00683e10152004c1b183e10152004c02f80c7001a0214029822b220e378c1f080130216522c3e2886700ee1692054c0db001a02a4b4a973b1bd902a6169800d044a378c054948b0f8a219caf094af1cd508960aa805e8153042c6f1405f81a20034063800b00be036c05495411c0902a606d80a91c0a1d2413d805328de22fc1d6822505ce0a3405d827729ca0ebca1682e3040a2b2ca7586e68153036c702874907c202a4171405f81b6031c00683e100be004c1a382e11c3237b47258e3b2d225c6c72742e187c2004c04283e100260b846f284a51be637dc23987d70b9e0f5c1e542e18456235409383e100260b821a3c3e10026036c1a383639bda01dc727434784560f8400988d50782049c04282e11bca37d46fb847505aa173c2a391b1115617c2170d69b291601dc3e587c30c523882042cc9f1bd5017e0068de32bc23842005c00d1c120034063800b01b6017c1f0801304f6550446b8e4f0262173cb48939b1c95017e005805f001a031c068827b010a38441f28e0e810b036c10293a302ce022c0078e0507c25a7c45f946f2cc635ec09680e905c202141e9405f818e00341f0805f1be20d1c0098382868f37c4af08e6480bf002c063800d00be036c11583471bd638eca4e80532402441c7a2434784560f8400980db0a1e0d1c6f68053220e37cc113c3d7044d0d1e087850f04560f84009949d0f921f1488f8867068e0f8400980db026223541b18e4e80bf031c00683e1078e017c72180d91e91017e1f080c7001a017c24e43c7801a0f1c6f5802f2012267a1e3c0db0016031c006850f021e0f1c8d48955230237b46f985d511d6119c9c894770dee016c3ee91171bea0f3ca068de6878f043c06d927302aa37b2196c3772bd1017e017805e8017031c006800b065a036c7248e1d1c7a0b54aa083ff117e399473182e70c5e293a196c00b001a031c06d830d04f60ffc19695410a1e393c1688e18865b0cb471183e51c410cb6287832d05a239d2196c46d07b20b542ea924a8017031c00683e10016004c19683939be20e0e03b8e62865b0034063800b07c2004c186832d1bca01dc710432d8a1e0cb46f584bb09ea37da196c02f291601dca2b87cb0f863d2488b90e70dc1002e18680db065a38f470e8df11c923994017948b00a60b54a9a800b01c50cb61968de51c4600bc1ec9456865b143c1c18df91c8600bca4582d528ae1f2c19687c287070f6495783e6868f01dca458e63240239a2186c8591c7a040470e42e39c1e44e424842d3818e003413d42c19266383a138d29d1bf9089e2338df7209a0f9a0e4cdf9005e267c73241678ab204c494390f527160252063ce01001b00341f0805d001a0f840b380c701723cf2063c00d0392059c06380db1e5e0f8400981a701a20374209950d228621a427d83e681bb1c8c113811501b9089e391802b299a12dc98684f124c10376b4f802b041614fc1cc914310d20f9c27884af2d4a027c06e420b8c0e082c06ec08303f9031e006816703920f8406380dd1e7906066c183ac818f0f8400981a7018e39fa0b3c00d07c2004c79d81c902ce0f640c0800d019203341138f3d070e222c31c8ae0844f352420995c12a19059e1f08013039200340b38ec12c923cf428c83e1002630c20b3c00d01b63cbc00681c907c211ec1e985dd07b2004c068969f117e014ca1d949f075e363c06484e50a0a27444ec84130c16059a0f7c505075d072600683e100ba0034799800d00560f8400993711e75069e1ec83d7207d044606591d080bf04444cf400d87c2034402f800d034e1d620e0c481022a4ecc49e84b2834f525c1f0954100a651bc45f8d7b275208940d38205011602a409b80bb21a25394a168acb29d606ac9b0964307a506ae2da825481534e8c0088205011651bc35180852d3e158c9698607095a02a20d3d497275255043a480cd034e1ba47c041a780a635ec5d281a71e9203244e182d51e25069e31780c913a502169b09650801b017c01583e101a20034009808501b6069c3f381ab131a0f9c43387c5108a0e6429f81c12916042cb478f3e8383036c1f080dd1dad06ae1f080130fce036c0638e82834f02140d581c1034d0716540948a834f0f8406e83e10026069cb9d41c1818e0f8400980ca835702141f080dd1d220f84009918100561c8c28a83e710ce21bc4229263072e0e64209853f261a) (ReplayFast.packedGroup 6 0x36f21f4c00b0cad0f9e005865487cb002c32c43e18016425a1ecc00b1cb50f5e0058ff8879f002c83143cd801642421e5c00b213d0f1e0058f628783002c81643b98016422a1dac00b211d0e5600590868727002c7af438f80163d921c1c00b1ecd0d8e00590928693002c785434780163eea18bc00b1f790b960058f8c85c7002c7db42e18016386a138c00b1f550906005902a83f3002c84d41ef8016417a0ecc00b1e9d07560058fe68393002c76541c58016364a0d5c00b20cd069e0058ff68317002c7fe417b80163fd20bbc00b1e3d037e0058ffa81bb002c76e40db8016381a060c00b1eb902660058f3080b73a14005c00b07c203040f7400b81320f840f780130016016c06d81771d1d036e04c80dc818717547ec86d3297a223c0614099abc20262061c21b0c1e59fc46a409987c207bc005809901860e4406d863d2e4d036e0f7800b03960f841c885250a2a108c6438a7481330f8400581cb07b2016c0f78013018600cc9da8177256a54c448780df0c7a036c28a885d0131037e79680df1e5d030e00583d900b61454171863d07d621b446081d9076a090202dc3e103de004c02d80c302f63be4017818b2ba242b20c5c3e103de004c02d80c30016072c28a817b1df2410c61a8c83243e104c85c86511a92431a0bdc05b01860f840f780130016036c83e93b5209e3c9407e817b0062267c85640c380b6030c0c583e103de004c00581cb005e14540d59389206d062e061800b039600bc0c58515034e06ae9ff9522834f0f840f78013034e5cea0c5c00b0396016c1f081ef0026030c0c5802f2c9214544b4937b07de14fc43384b50f8a07120c5c18b268a0f840f78013190640320c5c00b039607bcb24851512d2487a061c05b03de0f84009800b0186062c13840c39a020f8400581cb0185062e9da8e8e82f70f8400581cb03de004c0199531121e07f2061c17b03dd02667f092e11f15016e1ec809911b60f6404c863d0316030c00583e1276a1454a6b8867248621b446091ed108a442c8648e8b239e0e5466d8cd71d0e00142a0854b0baa08841a493f900b611acb6a81f908d220b4a3940c3831602641f0800b046607bc0618013039200cc1c8904f0a4a145453383b92d3e13f40fe418b813206ac00583e1276a08cc06d818b1d0506ae1f0800b013208cc0f78013008e0724019890f2a6207f41dc90fb053a47a20c5c00b006a0f840f78013120a078a04cc3d903560b8428a81d500160f8404c93b505c502660d582e10a2a07bc00580990722413c07e818b1e4a40cc9f4903a831707bc2f3800b00b259f44339243108a589449295ed03150b861ec82e12e760b8a170c2e111ba002a171c1ab1cfd0b861ec82e12e760262170c00b03de06ac1f080130066243ca9881fd05c902660d58ebd01323a92169c6bf0e822a7a160c4191edd09c60f783e100263ca206ec0db07c203740f7420b8902082a125c2012389090618b8d58844f106422f42258cc219b42b5941a8417045425941ef83564e4a0e4ce8b013239f20d5c1cb001505fe3ce825481bf3cd406f8f048223031c7f440cba6c20f4a063c1b102a20f12042c9f108a626da010c1af1e4d0036119942303d2284a005c02107c2021400680db1c0a002c00680c72a823842026c11509024922005c3e1001608cc010805c8017002c02680c70196044408992e3001a44e2088c04d018e002ca4b80cb001a09c470440cb801a0084707404d80420f8404280db001a00841f080c7009a0364727400d80420f84006808584660172010c0cb01b638141f0801301963844088802104c6002c31e80210222032c0428481022a0f4c9a5883909e255dc43691ed044212c412083671c4d0216005863d01960884042880d1c0502160658dfc8043032c7048111010a05fc31e83d90a0e555443392430196474420c80252daa00846fe417f810a032c70480cb0a0e18f4abb886d23da2482042c0cb02fe02141f085250222002c06383d907ce21bc931820100a622fc6bd951714ce049c07e81130786052409b8361017606ac868417f8222002c06383d90bce030c1f08013274648140bf416181fe37f2088c1110196116a088c1110196378a088d6070099032e065890c81bb004c7ac40cb8222030c06581ef2ad20464106872f0892181cb6685dd0d4a089c2b440cb83de452c06e81c9001a0f840098f291e96032c1f4886d23da06bca8a40dd83de452c1f08013019600340e4865107c2004c7c2800d046604440f7864f0056030c1f08013044a082c29f839910961fb406e822728460584792422780a65a7c37a84050ab5082e39180c3261a0f4406e84132a1a450c43483e709e220e410584b2844b1c8cb4f86a31b7635242ee82250c0e158caac422580a65a7c041946f117e527c6bd93d31b160a2c34f41ef87c2004c0e481ef1d1d044608881c9801a00ac2f383d90c7a535cbcc91cf10ce21b48f688c12216559434885d503920ff43e841c9a2160884b0c96c5047e16640e441ef844e07bc00692150f8a219c015955f01b60f8400994af20ee5924a44908483df003490a87c510ce30d4209822500a6089c11983e1002651bc0f783ef09e2092c39796091b36360c23d83ac849707bcb4683d7224a092a0f7c8bf28de48543e28867186a104c029969f0466030c1f080130ca252bc125960921ca))) (q (ReplayFast.packedGroup 6 0xe3c525939d080a18fc019869527661aa41a496cb07251aa60e5890e8d2b002c31fc01314950f061e08ab3180a11645ff43c187822ac42298c02878311342258ab8864302dc190922a84831bccaca404b8096004c1e083e10c8e09021e0c64d0c7e0f02346c05b01fe0d2232cc65914f6114c4e44659889a112c4ea465586ce046c4f14599891e1aba18bc31700c209c22b8d42b0f92494c32c4533878e0d8e0ec801300c20e3a06cc0d906c5105e20b841f0f6912c6458822b28ba55046d38095241a14dc129938503be1632200c01300150d6e9ee80da84f3195406041fb821646aa056c0ad1e66072c70441d181422064096852703a2448a0d1c0531af622fc05083b129ca02ec220963f06ee434c33386750d8e09543d1938303f61ce2088cd3f1d5502b670480ad008e044401a82330c121ac2088c35b04f214cc1ad8279008e08cc304925f1af608c40d19539255604421adc6310bce08cc30486af076e1a54934840084f3230c79240ad9c121b6405690ab04f2031c8014279815a0ee485586a9006a544c1d9906d0ae212c2056c6090016011c35482330c12497c34a8d7b1b0608c40568a2d046618240238d7b24461aa41ad83d304f2592c2fe83f715321b2c26b9441041e1d7c4b58a7905e62a6c06b80f10d1a149c52787612cd109e6304823306b6497c0238d7b0462068c1458695152a284c2ff8a9104f21664a568a4486b7497c0238d7b0462068c10d86950b9617e454a8a1315221b2c2cc8ee70da63c92056d25f033a0a4c14f80471af6488c01a914b06b6008c51682090dba0f4c2fc80ad0e76039476390f08dbb03bc41f46d98d5e583470446cb808e00cc358d25f0d2a35ec036970904611aa631b86a90d5f182400546a9ac1a3daa352c3b128cd1a7e01b93b28aaf20e40da452f8e460e1a296d52f04ee0aec12a4485890a1bac1e9440b8c760972168c5cd05a10f3e353976884cb0994051931d06850b463168c6a8497202454d8361231652140f8400b801603020a2c40b00c20f3a005c52f028a092c0e5842300161aa2125c1cb0a1611bc066824b02aa1494352424b83960334237850b00a635ecb4f823301a20b44211800b0d4a1014296869f0a4a4f4c869824a85a322fc09385570396043c28582d127860d1a2abc1cb0846002c2ab86a9877603342378ae88aaf4e8c00584230022081411980d103965a7c285846f019a1a9434f852d0aae1492324c3f101b20ff20a2c52f0c92016c0e580db039611bc086850b00a650ac3e492532baa0512352c42300162bda324c6490d4a07261fe8061039119260e586488d4b009ca1587c7284e07620f7c36300c207ba1cac0c907291966285927a820f041c1a4452f8cb20302296c52f0a5a2bda32cc05d27121964352939d00b51a960058423019a11bc558820d00b51a7e1e18ae8831b03240c6465980ba026432c84050a160d9c34f805b025200cc1c8904f038e1494211800b18891a7e20280db0d17554491093f48cb346a420243c5835e05da11fc3df243900160dc823f000a0f1211fc2210c6e06e411f83c5102200248e0465786de0d9c384465582060d2230ad60d2296185425f4651870e222c51042e39bce34046fa41cf839e37a20fbc2e302f6154416a81f68c9f5bbc172450f83fe143a325c1251d8e0e1c5b3456b8b9e15aa177cdd705de0f4a320c2d5069118f637f8705076918e633397028c5f049c08246298b9e47f22eccf6d0bb23c9a30bc5db184e467466c460f8c1e048230ac5db07a622cc4b5852729361e3c2ff46138bb6135c1e9460f8bb6443419785fe8beb176c2fa8775125918362ed83d3209e128c25f46058bb618842ff87a50f4216b416389808beb336440994628be717cc66c4407880e109a2f9c75b09ea0a5c8b544c9883213222f8c51b0f22169427345ef821a01fa2f6c233245117ae28b850b1ccd118e20c84628baf203c11f42d1a34e0b422e4c9c514ae113452a45bf93fa27d411d89f68813102420392b723421a722d4c64713a50e5629289cd09fe142c1ca45a5a586511421e45a38a3611ec93695568b1f494c92b4587a56e109a2b6c3c702c605da2b5c6ff1d5d15961e38177069215d41c943a188620e822a4c5490be9158e0648de28ac343244e442e18bda273a168c2d105c1156e704854b8a36382a03fd17d00fd15160648e1088c307ac5e443a18742215443c84608a83043473f4533818e05ea297c5170a160ed228cc10b0dfe47d228ad31d29d1143e244848b2a5a50f2286c4232ebe27221cdc4190735118e23185071106001496e450788c617ac4434505a33a55aa281d3cd1e99132697a929287371544264839a81870f7c06141c78646071a006c059001910fe1be843e89fb00c4b3c44fb87b64f82082c105127113d61e88c8881430a2c05044ed89124d72272d0e1002512fe1fb801289770fd400944b78b9e175a153c3db054d12c61ee860c894b18cc35f8741152e521454d449d95d629da248c74113b111d61b3823c88e30d3c4c4446f8192036a235d497275111a61698dfa88bf2a845ef8f4c88b730645ce823b182111260638df4887b146c9b3400b80165d02046c00b011910ee0058c7a8873002c5a5443780164a2a206c00b2545102e005909c880b002c7a043fd80163b821f8c00b1dbd0fbe0058ee287db002c7b043eb8016) (q (ReplayFast.packedGroup 6 0x1a9c8a585592c960fd41fb86030b6e16b410286210746149c02887a306a208b20fec7190bbe08343014191801a19cc33186770cea19ac372417f82ee09741c7400d801a05fc131840482ff003413193a920b605fc10281cb09ca4d241fb83f501424e8c93384ab001e181c04883ad285a53ac05d90d104aa16ecb92417f801a098c9d4817f0066011c3068905074505fe006826324ce3d14796905b1e9a4ea48a5838702fe58441fa83f703020e8c22e8051045a528c09585bf011e01520c0c5db0e3e22c427a879b068105fe006905b04c60e1c9338f2d1e9a452c0f4894f02fe176c38f84bf09ea20143cd861f2ada2a820bfd14b001a098c82d92672752253c0f48f2d070e05fc4458ba282ff5adc0c08804801b05fc2ed819103fa0a84006823f081608fc796914b07723f8c82a80c720a10ee68a5823f129e07a40b383b91c823e9c5e88d76877312e479683f714261934281423f82ce0ffa006c2a103fa452c0bf85db1e8a3d0c0068f2d1e3609ec7a396231efa3d2a006c4672296176c119840b0772003482b823f1e490ee6119846722960ee41ef921d1c4d102e2ed86ca87731b2c721400d801a34047f2400d8c6e0032150c1fd03220a840b38f452c2258348a583b91e7e125c70143b987723f8a150c19102fe0fdcb0681fd2296176c15084b924ca140c1ff8f2d08ba11c47f19055081638f2238c46d02060e1c796888b14be18ec9ef8fe488bb3cb41c38fa90c76111e4458a5e854305fc0fe82a0877338f49f1904686975154223875e8543047c2ed9349010e003c1d141fd832205fc2ee85db07a2545cafd81130022003c049809103fa0eb414a82a10176360c1fa9415075e0d2c27b850486974e741df41fd82fe0644afd800f0122024c2ee85db03fa5844a40830d875e136c1fb41fd82fe0644afd800f0122545c08980932b2a00449ce85db07a20c340fe823307ee0fd406884db08460efc2088d4f0a090c360c895fb001e024c0bf85dd0bb62f4c04881272a2e044caca8d7b00224e7410683d1061a0fdc1fa926509ba136c0668423077e1044119834b03be16ec1dc80d11a724f521dcc23307720344ab543b9a78634721a5c5930846179c10e8255064e51c430385b7069608cc064913b077211745908ac7163e1b54344445d87ca182c4638b1d19c62b121dcc5ab2276182c3b58b1c869708cc0688cbd27a90c36afd800f0bb607f616f829f052607f4afd800f0122004410683f70c0e136c395954f288d07f62ed95fb001e0b7c1458091041a452c2fb915f24ca464c199419182fe176c005417f8802452c1e9817f0cce19e449f848903220ffc7a18f2d07ee0ee41868569221a17fc8c889630f3a526c1a581fd03d2020c87881031e0d0c361e98489127e0c321a0cc750bfd0c368a58f452c1a58441fb84f11e5a0f4c232811f010e022c007809301220eb4093828d03060d04878830d25d63cfa1dcc3d302fe24fc244819107fe0e8c007923287470604049439180a61312116c2df009e04dcb954191841a0fdc30187250a4d05fe1e9817f08ba3d0a0bfc3d3077211741c88465229611c4b0883f709e205fc0c885ff0dee08b43b092650f32140c2468f4b07be0e8c09780e9010e003c04982df24aa51421d1c091012a577c00b803b2dc208c407994a301fa17042b7956f10a20e8c9ee8e3a845b0fdcb0883912296149c39a822d09ae1a5c04a95df17a608c4a5185c083230ee41e9845d099605fc1fa83f70bfa16dc0c88f4d070e149c26a8aa0832334a40c8919c899705fc1e9808b01121804301800f230a35ec049809124ca360cb97417f87ee0fd410286010c0616ec0bf918488e30f4c1dc839112c211c410293a307ea0284b92800f0c0250b448888be88e3452c22e8f2d08e2014c26c88be88e33f84680904a8723488c8279499008e497c1c880e903011176a8b95fb0226003c2468dd10121100e0568e6487730f4c25f83b92a2e57ec089800f091a184c04843b9897612fc27283d30772123425c92650c261354281838701221884b5b85b108850ee62728f2d184e452c2758d29077217fc8ce88a51e350ee606688bb0d0e22c425d84bf09ca309c1dc83bf0a4e1c743c7905d0cfd0ee6b0888bf03d2149c40c87990f3a0b3a1add423172d0d2e30694fd0c29089e82c9126808b1a9ca6440438cce2ee2003c43107b61064279846710862124427886110f2447c99c839f09f6132c22e8227092a001c021804506961b5434182b92b8a100c41385310cbd0b5e23382d72921000e0819279000652420fbc3b90c7a07da0a6c0db06b657940a6435b81b60764202835b001624ac02d435b8c7e036a173c453145d0ab6303852f17d907ee23880b283b3036c0fd8177276a07620e2d69f038907ee0fd869501b507ee06d814d03960764a98904f006612b404481c705e605740a6979d03f60ea213cc4ff072507ee173957f2c3d07660a6841303f6016a0b7c599069211b42478279071e004c525835a829b18fc0a6410581c644f4082414d839602641c7814d070605bc354414d9496002c35784810d521c8c6a49609095e101421c84f10d620d9c1c78393297a194c09d87cb0fbe214431b9117029a0fb488080bf00120ab499c81d88d6305dc985838e8d5f002c5258d490d520e3ca5e87c306921754a0e83928d53016c0e580990c7e) (ReplayFast.packedGroup 6 0x5adc1fa42e3a61639c2070c0e107ed09061718e730c6e39e2070c27b0006090428d8403047e380408680e106de0b8c4c78a5e85c718ec3268e7081c3090470080030a3608fc0418e731cf218dc070888b0c95090600182e31cf2380411f8e730c6e0904070844685c7000c11f8e0106de0c9c738864d05c50c9e700836f000608fc31d82e3839a297c43a8387064a16aa120ce01070e038610480c71c65000e11f85db01c217fc120800281c308fc04180030e2e176c07086a30c1e09062ed84bf0c26135445f8cd881c30b8c39786f7047e000c38b824102c2499438f84652b1a5e34886820903d20c2c7308f250bd60382171c0030e2e09040b0926511160e1c4f1424180061c5c6fe85db184e020c65883d30e2637c4285810305c6147c457874d2ce6484430282410bfa1c943078b5f1bd50b8e00187171bfa020c3898df1020608fc6fa85db1c025e346fd836f0c9a1afc62d8b87070e0c9cab8860280070d541e783550e3e176c613823f1c02020c6588df309fe000c29088011ace24643b3897b077e5adc7228dfd039e04ac5c68899292a31b45e08aa90ffa114c34c8bc6800713fc0418cb108ca176c6138df10832000c6f2848b09120b8c6f5810f27b60b5c0188ded1bce365ca96853485c7020c6ed820905c50f3e9c48e0907371484391840886ab08fcbc6871f0bb6380404184bb097e0efcb5b85270aee2cdc1d6879b08fe128c3ad8dfd12be2fd48788aa101fe37ea11fd611047d05d62ed8174856f020c15b8dec847f08fc13d42b7810637c420c84f11be6149c20582d70e4a043c6f5427b8106378a11fc23f049712e41fb93890ab508fe70081d3047e32e417d93891c1108fe705802f047e416c8f384c9080508fe0e6823f1ca639443a0863b049508fe2188e13099638420b3c71724890406024812f06aa0252071c02f0102038c3e587c30436445c873862f0129020e0b3808302023802041c08302de0f62080c23f0e92040400683f709ca4d2410293a305e6100c933905b022a14b400782ef071653ac048423f891e0404006934927460bcc07e8025047e4f9c70541019c1e020e0b38e0102ce1d24041827b04020224007809304365be46ff408381061d2415b84031c2202ac2e687050735020e06d8083001e021c82d8167292e09ec3a483f709460f4c2e581010dfe54ac055410182c638ca041c5e70e92059ca4b827b01b611ac6fe810105de028482d82b701220fdc93383ad29d60a3413b838b079214f404184a30f264e7c1e943c9879e1e6a1c5c08b09562f7a15bc1671c02059c15b827b0e92058c055427b84f63cb215bc1672aa60adc71288e304024b9a15bcd2102ce02241008e0082cf0adc0b3914b1bfd0ade1c58e0909060e2c15b95dd023e142c7078e03079251bc10d84628907059caa98dfe8793383c7048e031c0a0d042e795291c150e2e0a6905b056e5774aa981151bfa03f47078e031c26173c16a8e1e856f37fc0b3c1671126383a0b3c4f7046605bc0a88031001a0d9c15b816724ca382420c93db072e4ec41e4846527de1c7c1108e6a856f00340878e0882cf0034179838702a2059c2018ccb0e3e176c25f84bb08ca149c2ac87170c26120c26984d51192387445f86170c420b542bd83bf0bfe30b42d885b5105e1bdcbcb94dd0715059e2f5800d08320adc6fe81670846149c62244f7846605bc00682f320b64ea4177838706ce4ac46fe44eb844213aa27ac3f7014213ce02988bf09b6135c1d785792d5113ae32985d685735c8c8fe42b3a28e02b2158c2b118a60ae456e42b185620acc58741078d2e1cc2060c05b020e0302188c34d062201220dec49f189606f226cc10b1d21078e01b874903c513463cd809e899f0dbc709448587a2187424284ee84af014c45f94e51af602ec12b44cb8e822a12262c1611bc5126602988ca891b0a7402782de88e343d41ac922488bb04d4b50444f927e252a205c4190a1632cc657800705ae46cc08780311bd6196c6f34409a97a366c3e383d1228625342ff43c5956a2acc2278ab8834b133c2688465085a0694b5443b98e8218b454d4191840206421a0c13121ea4a1c2808094841711ec28d8d9a83b3001c89841938a42366a0b7d14b01520034179819302de0264102820b001a0764131c0590199082e1a482d505de2ab20c9c0c903b105be00681d906ce08cc05482f302de030410582632f7e064c1a04263801a02a4179816f018208cc1b3820b04c60ee45d587230bf6292435180b908190ee6006836703b202a4179816f0182098c119805907522e94a518341878a2822131c1d90466016400982f325a20e1c39183b9174a0e04131828b01660d021dcc1d900b20bcc11992d1069a0d3c13183418682281411b8a3284c70764119801304c50d061a082fd142e08dc51d4341946a281a105c2f30ca22884391819322da188a054c401001a0bcc054816704161c8c150c0b90705082e0b396cf04160034179811526964de4009946b0a5606d420485df0bba109c34d82a1272e515424c8361068204549cb8127041613c400681d90192052c3f19280868307641e280988543234cafb849884c705fc04c425d8b3a169c62c40578bb6015a0cecd83011e0eb416f80e5033a008a0fec35d05550646933811e801b00342ef86a70bfe00342ef819103fa10141e986ed0916))))) (q (q (q (ReplayFast.packedGroup 6 0x192413dc077078d09ae03b85328497029c08b8131090e040407d42358e5e196a0ecc11b2585073e1009232837f0fdc3099222834b1e6c2ff40838c62020a0c9c3b30005055e1ed938d2b7d054ea0e92f282774c0425e40db962a166c58c40ab85562a8204dc2351765020e2e682b88007000c707827b005e02ac700808327ee3832041c09b039e382c0418e0908ce09ec01782a71c220f7c1c6409b81b632dc0e78e0b1976020c704827b03b21264702408384f6036c0e780ab027618240ab8e011976382c65b85cf0106191c3218e131c1a148461a94f7297a38143e9841d082a1f2c3e183db0862150c88b884f0f560f8c1cf408384f600bc0ab85cf196e073c7058cbb01563804247808305a2153c2a194bd23fa1f0c87381531bfa131413588730b8a599c04d82da82a7055c13d802f0b9e036c8fe86f704961204afe81931c061464709413b8006383c70882b50276069431882d0827702ac700854f0aa209ec01782b70b26123c31884eb027652f431482af06ce0dbc3e59117220251e40a995ad11ea06fa168c8fb04f50ade13d8e110f9a383215ac5cd1c210ab63a08b0a854f11e4201424babca09ea078c35701e204da084c007021246ca120c6632ecd073e13d824b029906960558e008347499c0a6416185160b0c2e341578006383a055c0030156383a084c001054d038e1fc969f2a8222fca7281a32aba19d41a540e18e820f7c02988bf28de5844093821b034a22f416840ab80ee09ea018c3a505e100b62ef83d280070534055802d03fe000c93280e0800700c40a680ab005a07fc0018403271200c40a680ab005a07fc00184030412020c6fc8df31bd6175423383df021e4f92055c0ab005b00b46ff40ab84f602ac018814d00064e2420140ab806202ac0a6823305c60fdc1fa8403106e0344b5b83bf01225a7c09381d1278637f2055c14d05c60fd441b84f5077d00c60a6905b0062038c0ff802d0155038e01880e3005a02ac0a6968f296a0fd4050942d04664af43f080d12e4a5adcb4f88bf2efa486a071c14d006200b40718f4d1c4e0b8c1fb8e430a364fc441b8f4501ea0b4c72040e3829a00c40168083021237ec719883701c504260188109029a00b404182e307ee0fd428d93f12d6a055c6f389531c5a042c3a08c0f17e22d34319838529c612a4792828d058e0f041d8844482af053401883f70a360b8c9f88083106e03d40718df91be61d046558df481c7042c0a6803107ee08cc0689725269e038cb4f853f1bfa4b4c30380a3198504261b0810906d6055c01681ff0406389a0abc36102120dac0a6802d02ae389c17183f707ea0284397851b27e2095455085bd1a8d055e1b0941906c208cc06880f50212053417183f707ea146c9f883bf2d6e35ec12a8aa12d3e22fcbad8729094e1e6c25080bb016a512a084c14d005a38cc6698cd503fe0fd487e82552d6a5064bad83bf2d6e22fc05d80b5075e1a149b086008063380401884cf1c02020c0a6800302ae08fc6fa80311bf6090408480e101ea033435f8563163d057e5f68bd7069e46ec05941579c0205340018031047e0904084802f297a1f1c8a183990a7e038425a82ac821300b40418de71c66055c7184031829a0e6c13d402d81b604240b0840302be00c41fb83d309e2119401686871bfa040ca49402d82be0f4c232802d2c220fdc084816108064f1c15b416182be00b411f823301a20424b41905b07ee0fd435183d3039a1e6c251849f0bfe5e9c2db828f053633541c28aa082bf04240af8403005a058413d823f07ea584482d83d10b9600c40e782d901021f2c3e18e051c22384c88b886110a6103a0e7c2032d1e1cbc2dd87f9049e44b4a8241618212057c201854b07ed057e2e58031005a08fc11980d10212020cb0880a1271232cc65a8caf12aa37b48d983dd1086001c3d58df308da4f4c22e8de50546434c87a821d020104261718012805b0ad41aa815f01b605840018403005a380423c80810f961fb40ae930b1ce20424bc7416181b605840e7815d05c6380c0f5c0a10e4a080c49a837d03d65e021aac0db02c2073c0ae80831bea37ac1718725056a0d54101893506fa5e0405081ebad6a177c0f582cb240d0d5604182e306aa37e215ac0db24ca058613d80db056a0f3c70083f70142058430483f509e611740af8e0908f200b40e780810f96496488b83d9040638ec024886321ea124a1ecc15d215247fa1e7c15f02c2382423c930a856b036c0af81b18a4e0fda0b0c0db02be0b8c2018e71021a0ad20afc0db05c638440af8e010106112406d81b10a421c8c0af8e0102c20f4425980fd261505860da8161261506c60af8e0101b60b8c12080e102be05740f48e01173206c4706415f81b60b8c0e783f720b6146c9f883f5079e0f647208f4d1e8a1d043198cab119e2f140af43d9879e036c1fb851b20b60b8c9f880832d1e44dc1ec8df508d237ca1ecc0a102ba080c8ff821b0e5e5a941e79681225a1fe21e7c0db20b60b8c0e78e711c8639e4b4782030d7e44dc2a280cd15710d560638e00839f073c06d42e389ca000a0e7c2f302ba020c1718df506aa380400181e9039e37e431b820f17310d5617184e507ea020c6fc8df52d6e024c10d977e85c70b8c70084e52e4a558c085946f0f960ad410d91172d0239c2171c2330006042c15a82e2864f) (q (ReplayFast.packedGroup 6 0x3ac04780a10396216c05e4147828e1d2409680fb01d61d7404780a10396149c1fc83bf2d3e0a8c3f08737024a3b1c0ad852716f621d428b976a828f051c09681cb019a05a40ff83f52d6e06d4047820d04821b22106c46b036a023c07d809305b609141238217059e0cacafe41ff81d606c20b4c1cb056d051e09680eb0142072c97b814682b7072c0018f4d09b203241574147817a149c64e83f90b1607fc1df40bd836a5c942bc969c811f03ec05081cb09ca0fdc1fa808f01d605a4096802d028e056c29381b52d1e58249ac85dd0af202f4b9281ffad6e0eba0e8c0e901e20cc2016c48b0059066621882ac828f072c0b483f701d6066429380fb011e028427281b50af21204235812d024e0fd427880032e4a5adcb4f83af2756477434e8cc301fa017c0ff975b0c0e09541b0802b0a7e032440f814680bf072c212805e833305a409380eb01f6023c1fa83f709e2139405081cb20b60efcb5b969f28de07441e9846501d222640779349075e50b433885670c0217fc2878023048a1bdc3cc802503322214106810b05523b9a106c1cb00063f8ca50905083330c2c0cc41d187ea072c07d808f077e5a7cb5b905b0ec204040b4812d01d613942f380a107a217742bc83af2756477422092f72c7e0ddc34e8667054a07442b48125001a081413f82552906072c0668003043a072c001823301920bd455b820d07ca231c470954915fe2b2456c8ae308362daa10ec0c91ed6083617a8ab703d716542d08b1c83a305a407583f703fe07420ccc1cb0006066420c81c79dce032403f4199833246ac77341998ae21f54777416981f6023c193809082b713940e581eb149a5e04392837d10f65d6a07dc229025e0252047c0eb07ea0fdc07d808f038e16ecbc0852728d65822047c08f012204b40e580fb051e034c093809301d658440e983f709e2056c35a81cb033206d4a3583c1048a17e4a0d415b811e024409681cb01f60a3c06986b50126086c075961103a620dc272800302b61fcc1e0820502d1056e0478091025a072c07d828f01a61adc35a80eb2c22074c272800308d6416c6828d151a3251ac0648741227503eeb088837011e0244079812d0142072c15190d301f608340da85dd0bbe05d401c815b0046028c132919d1a4d083607d808f012204b40509611106e049c07982a321a60874049821b01d60fdc27884e50396000c0b4819980060324ba4807e82d308349fa884b222e05a40cc8ef282d300ac24b93e7021e3b0a07dc08f012204b405080f30546434c10e80eb07ee4ea4102832d0a4d03ce11980d0811f08cc04780d101e5023e00793a301d658440e983f507ee0a3c330866b057204040478169048e5ef41c280952836416c2fc87f31b1a0f4c07480fa82d30fdc1fa82b90d6a003c9d1801701d658440e981cb000605a42938cc301563de468c94531b5d05a600793a320b61fcc6c6812501f71ad4a6d408f802e03ec2dd860702d2330c39a808f0f3a094207dc01704aa093c1c2808f0f3a5a9407d42b9802e03ac10181c70b765e04293824f0902023cbb841c784065a3c6a6852681e7013c05082a321a6087408081c7001e4e8c01d801701d620dcb0883f709ca072c001852706ee094c10d808f01f603cc1e884650912122c07e919d0bfe1bdc24d820d1b6623a2106cee51d9a3aac77585d52a8a4a820e3c21d0202005c075961103a60fdc05081b50902507c0ba80fb0952023c27682530dea45120cad1af0f510646b788c33200504d638796f1203104a61158252818b055408e40298036011c0df94fd00664f4c0aa904f023e554c0e5890511620c84932891f02520cbc0e395132dce0edc2118047018a01b40148bc50cb229cc22c8a82818b033c16682c903e20aa47bf4029808e01b44e58bc50cb1006e0df8155000603340628091012a005c007803b0436021c044811f06320cbc19483230322083417995530192270c4eb89c50db600a40f481950b260b2c1fa89d50b76274c170801a805322fc01485d91e7100a6014813505a23c6209ac9c313ae27044e289bb0e061bf40d78b6a805300a47a88f210ffe5bda062c00301920ae40aa81bf026a0b64043800f0126022c1fb84d707a600c426e851f08464d6caee80cd27a612e48ef80c507fe091412388e313f20fd416d824104fe0b3c36485b715be0b8c2818f1b189213f416042e387aa250456140c5826a0e1c108861324aa0b4406242d982aa047c15cc0cd08460fdc4e481bf09ae0f4c26d82f3001a04d49e982b905b20804044800f11c658d416dc0a122c21794336867b24350b6626d851f0846033464382d123260b1c169c65913950b464e989c5047626ea15cc51f019a0ae44ea8bc507e90ae6066844b139506fe0aa811d2d6606fc18040658476019447442af83964d6a0dfc07908460abc00193a71e1a047415c80ad1ede06fc4f38f6d26a25d641db89e4857310644f342af80b203340aa80c900f23c342e9424b8192163a117c48707a604c427484ef090a147c1ac92a682ab029c05bc0eb2489029e12582af02aa08bc9d3848702620f4c24280b7014e03ec0248319056f03344de82b58192000a157c1310129092e38b805d01d703ac125800b0262235a125c0eb2cc2013c00b84870262482ca79845d0682092c86988f084970c9cb3040eba1ea200c075824a854f) (ReplayFast.packedGroup 6 0x28c08b976d274a476c12640d9a2ca144c953404d845603dc06c804d01d6007c012801501ce27ec4568289150e4c9c02480f281ef03ac00f8917002a00940e5800301c73de41f7945303550366075822b0852007c012823301a203640da85e32d92189c2c080f7069a0ba41bc80e281ef08ac01280eb01b2007c0da85e32d92189c2c0848104660054068842901de4a9c0978819086a0de416280f3880a00540e5846f0776167c55e40e7802a009429540d9802a009429580d38a9a138c06987810ef2316a069c4e318ba1e1c654401f81d6005400580d3003e005401285090a5208cc0688013045610a4077812301b2189c2c080e705120de415d8737080a012452140e7804a08cc06882a306e604946a140d9804a0d4c15540d3803e0094119801501a202a405e822b0852238c21088b101de0d4400782012a4e10d420285090a52021c1888a42817b0054005404d83960b3400a80450466034407780d2803f005401285090a52164c11980d10396002c3048013045610a407780bd264e013406c947d003d03660e582b4803f2c3455d8add1582007c588404d820e1b8c026401f867e0c0c3bf801e817b08cc00a80d1001608ac21480ef0026009428485290b26072c00180d90192039c05e82a501a60ac2073c1cb02f103662a686ef0c72518c371844129be1cc43508894817b0054005822b0026182401285090a52072c0018233076a3de41e583e908ce03244628807017a10ec381841b092a21fc42795bf2a8206aa05ec1cb04662c3c6298c1b23c20cfc5e3818f044501362f18624803f0fa446288cd100e45cc1118281003d0096119801501a20094005822b085203bc07585250396238caa088d7116224bc9ca812f01e6038a012c0150902009405e80d901ce0a9c08a93b3009a004409780f9198620f2073c0d9002a02f4a4b82a681b302f4075872301b2080c1be8117066e0cec21f94ef2a062f6206cc1cb002a101406c8003019205bc01284f100b6042c9b2807e81b300541b140bd802a245c02d8073802a004c13d402581e203ac00a81cb00e6045c0668405004a02f445f80e702d2072c066823301a202f4050969f06ee072c00180c9139a27144e184ff05f203644eb8723079902f60e5800303de032427f89cc804b08cc00a80d1002608ac4588169085202541bb812f004901ce0758233002a03440e58073025a04bc05e822b11c6550445881d3085224bc40c80f3a1a647841658450817b01cc096823301a2072c00180f32d3e02841bb80bd019226dc4e6813f138903ce00a80eb0396000c0f780c909fe1a02039c48101d6005445f8bbb01ee005c03988e3027607ba078d497038103be1468299025a2b52071c81915a9023e1eb94a107c101160e2806111ee0faa012c25304a25d6c10b4015808a03ac0b4808f041a03cc02980e3076200549d58671075d0056079808f02d203ac022820d01c60ec4a3788bf2d3e014c82d80fb01420ddc151815b075e50549b086650ce60d2c00a82cb285e09143d183d303a21ce200ac0f300a622fca37808f02d203ac022820d01c60ec40ad83af26c20284b4f8377282a19cc82d8c9d07a603c4332821b0396000c00a88ef0e92033439c827f004a0ea4b7c8f1a80bf14f4182830705fe307a012c0c92ebe3d2455f8ad105fa2c0200ac0f300a622fca37808f02d203ac022820d01c60ec40ad83af26c2049c050969f06ee5054339905b04aa0fdc1e980ef0ace59ec01280f101d2119427886650396000c02f87f7002a3b1c39c94930a7a41540e382b31e91077ebaf8c3482b705a4022969f011e03ac0718441074e199c33c815b0a29038e82d80a129ca35649d5844101c6404a079c1cb019a072c00180c901d6011482d81cb011e0fd41df81d302d203ec05080f3189e1b1c0ef422588625d7c57a41df88460b4a079c0eb008a416c07981cb011e0fd41df820d02d203ec050826511de1d240ef9161054619b411286f90bca0924bde83d3012a03a404541df86fe077c4104265884601dc2b0420d808a05a407d80a103965504115842901e60ddc46c9724808b08cc068804483ff145c132404581d601140ff81b1045605a4050842901f60a8c23b8f93012a023c23583f507ee085cae185ad003107feaa0814682b7014c42d83ae808b011405ec1cb0199011605e80fb01d61d740b4808f02b60a9410681ff08d60fd41fb9611088a093c15482ad0396000c06480771a063bcc67f862d16462c1c3a1873f085e10cc0228b1f264e16c42db8ac716362c5c3498572808b1af422585ab008a2bf2156c0771d9d0aa612783f709e2072c00183b90192099403b8ed484cb01041ed843107422c1c3b58b0a849f072c001802b043a0666064824f1da6066477e424f8192514c2489080843b41d485e80c913b21ec44e987b70c165ce2106c0eb017a3de40d8808f0396000c2359611041a3bfca299082841b01dc748415b811e03ac07d80f302d202840e5800305465a7c0ad8f791bbe36bc03b84971a3211ac6e5415b82b605a6027812d0121056e07d80f30142458415186b50d7603ec075875d011e072c00180c90a2e056c0b48dd31b9e18b403b8b0d1a0a11ac2934169ad3e1aec3a08dab00820f6c21897630741056e591913b164e2c4c3bb94c9165102f611980d1017a22fc0a3c1cb2e4902f60968147036a))) (q (ReplayFast.packedGroup 6 0x25409388e300761394aa084290032028400a8ea11a1e3b4c9c286351de1023e00f808d11c6003c1158095002a01349338061037d023606e801f01b201ec0468019002a072c00180c9019a0184211800f012602441d680bb07ea023c1d78f57044a3dd206ec01f01b2023400c8f810032036400f808d00f6525c7ba81cb019a000c064905b002a3e0c1778f49039a145c3a08b1315b60f24594836b05fa2b9c56683512241036600c8e8d003e036493381be81b3007c1fa83f7014200540e580d900e60efa06cc01f2c223a0c0e5800300823a24adf88570f82589a039c053117e51bc03981f5075d02363a4801507ee00349a493a3040a01ec179800f023e0bbc296809120b653ac1c54073a85a15e40d2808e80bf5be4755405b802a0ec412b94f68033006402d80728033016c00c805f002a072c0018ee51faa3a72045c0450b6a570a02dc019003e499c02f8e88808b0054022401980be007c0508015039612e400c80532a8222fc1d6804d0176539486883b10ade50b42bc858b0cca1b3c02d905b07ee5aa4278846501163be42158f008117007c1d8946f0436072c1ef80e11df618ac9f5405b802a12e400f8019117e014c1d680bb29ca5504868808f28dd006602f80e7003e022c06f812b01b2416c76b83f509fe11cc06e84b90b9e016c7538019011a0f7c07140198456548400c40e781be11cc0e581570005038e3a0933081bf017c00a8e7a81bb007c25c805f002a072c00180bd0456565c82d808d0b9a037474b84971d350376239812b050603669e18ecc817b00542dc8092811b13fc04640a98142005411588e3012a013c9e0408d802a072c0018ea322d23b52045c147003d01ce02f81bf003d017e00f80730e92179c050801503960fd41fb807b00be3c6ca4b820100c2003c04988e301220eb4047804d01764344045808d1e4a0354230408d87ea0fdc00a807b0e92017c78d94970402018400783ad012202ec04988e3011e4344045804d0396033400185930a4e1d841be808d01922ae48bf8aaa811b09f48c686630151022e0e59501077e16f412a407ba4ce00a202fc01505e60bbc0e583f507ee03343a485e7000601ec0468061023e003c045809311c602441228247009a09dc1df85270192023c05e85b70f32017c1718ae4817b1704a8d888101530d2c3d1408fa82a14dc4b3408d8bce0bcc0e583f7019a1d24001905b1e561bfc04684ab079217a4043408d86d603240468ae527e20aac3a996c8811b0bcc064836b16522c84572876b06a20e141638b2480f7179c00a82f305de0fdc1fa87490142014cb089541117e51bc1d68f2501aa5bc402680bb21a209dca0a857907a622cc250905b2da22c12039c01f00e6499c02d40738052016a030c015039e022202dc151002a5be46b1821b035201160498253012a013cac8401f803e016c0398749008a525c20280150ac901160229541001501163a4808d00e6011411980d1002a01840a2834707ae235c47188b102a2013402782a32d6a0ce410085cb080a0b543ec874680c30234039808f0fce0184411807a80c3037c03081d4811f023403980450466034400a81cb000608ac46b88e311620134007804f05465644b5a835f04a6080431391530b661014043856f0b6a023c1ed94f5188221441c188450f461e9c88d84ab0c9e05ea047c2710aea0752046c073008a08cc0688015079a02340f788d711c60dc4458804d009e069c15196b50402058c202408d8e9251bc10d96f9034d01ce039808d017a1012046c7490ad901ee00a831680e7550429980a1008a08cc068845d27a60a8c115837100e6101400a84b111ae049c471807b07061bfc007808d11b20d843208309105e439c896948f2e860544172408d81fa021a03dc0a1008a08cc068845d27a60a8c115837100e6101425880150396000c03d83cb081a062c0fc81510b12152203dd54103960ef405080450466034422e93d3054608ac1b88073080a12c400a800300f607dc046811f0e6e2dcc047407baa82072c1de80450466034411580a10962235c35185e10b1a570c0544073839611dc10091fe809b0a349b640258ebe1bac4a3401f82de016a00ac01500e601ec00f8013039222fc00a807b00e6007c01280e307dd007e0e58003002a01cc03d802b003e037401283ef009a10141f885470ad501ee00a804d080a00940e58003004e0364009810b00f61f2492980e7024e04c403b83cb12ee0f32073c015009a101406c810b0396000c013807b0f8e46241158d6881b30054135801500e60a9c45f80d9002a038e09880b881b30054012838281530334237950880e7005405483c70396000c00a802b009a009420280d90a8e15ac1c1404d809a01cc4718113040254fa039c073002a016a026c015009a02f6a4b800a80e701cc05e40d9803e00541f640bd80f2013600a82a7002a02f407580250335007e00a804d003e0094075852b01e20a84153404d804a08ac02680530afe23546c491350c4d0136119801501a208ac21480ef003e245c0098481004a072c00180eb009a0364313858101ce03cc9538819088a14ac07180cd06f21ecc44a40f381ce08ac012801f090203ac02680d9122e00540e580030626038e29586ef01c5039e1158025003e1204075804d01b218942f1862708520054009823301a21a5c2d992390e66) (q (ReplayFast.packedGroup 6 0x40417741078a061012037c04700dd01c6023807080db011c03640e7ac1a0662025c761009503360dc802c818f0b0c07a409d84821844213407f80b211ba039c18f021d010e04e810b02ad00b601683f7013100b604c80430036584403b80531af651bc45f807f020e146c0de80c700e600b4b0481cf05d206cc134955c80e7584445f851100e5031e04c80430036584408385db166e072a03fc0990086006cb08807f0a42041a03fc6d12f1a0a2c09d40438036014c04c8043119606aa021c0e70036014c04c946f117e07440ea861b075e02ec220804300b2033400d88bf0132014c1d780bb03a2110433392f70192079482d86c900fe031a0f2c14715fa2bec57c8595018d0756073801b29d2072c24081068397026400d83f703a2014c6bd88bf009a041c82d879b02a203d40e541d183a222fc6e894e883a351bc45f80530c360c320e7c0990a4212ac0a880f70155041e02c8423019203340a389c881cf006c04c88bf03662264a7486112aba0fda00dc0e70036043c04c805920b6054493380c9019a041c04681d303fd006e02c8099091e125c00d810683971b4405541a587a249740d283f683931c7c0cd415386a2054a0e3c351058e03e20e2c52128121c8c44841c1a3aa3c9200ac0150459067600a819c837f00541d141b3802a0e420d5c0150d49057e00a815e834f00540fd419b802a0b7a0ccc015047d059e00a8166831f00542a040c3802a030a059c0150165062e00a81e68307005440b404b802a012a0bdc015111505e600a818282ef005487c4163802a49520adc01517e9055e00a8f2c82a700547da4151802a3cf20a3c015190d051600a946680bb005402e413f802a360a09dc015293d04be00a9570825b0054674412b802a339a094c0152061048e00a9036822b005475c410f802a3cca083c0151e69026600a8098820b005411840ff802a3e7207dc0151d2503e600a838081ef00541c340f5802a0e22079c015042903c600a820e81df005410840eb802a0862073c0151e5d038e00a81ec81c300540f240df802a07a206ec0151fb1036e00a8eba81b3005475a40cba5063d42063c0151e6d02f61668d368153005424640a180a2065c049409d802a3ae40878f2c811f005414582970711023626f81fd0129022e27890b70a0e140a03fc07f16362c7c2cb8b1680ff07ac06d405b802a3aec7778ef3018e3ab2022c0151b0603ba00fc0150425006673f8015811a028402283f507ee139400a81cb003220dc04e4019803e072c0018019008a0234272801500b6416c933807f1f2a3e447cb9453094a3e2cb088f2480ff007c046805b24ce0fdc278808f1e45016e00c81cb000602341fb84f1002a03240458f8f01fe016c03f93651fd1007e04680a90b26584405e8015008a072c00180190196007c11480310436074c2f380270466032495c9281007600fc01e81b3012252548d689c313a6272c12382590d66271419e8827119a0f9c2ea86d28197032c00c40bd803202f4065c26f0f7102f60e58003011a00641fb8027257200ec04980910436135c1e985cb0da502a604680a1008a0fd41fb84e5002a072c04ec3bf09ea01ca046c0150692072c001804509ca02340058019013a02a42028203019a05dc06492bd2c920f0c1f680f507f60e0a054c01900f2005421b81cb0006009c04087cb0f861f1c88b90e72312041401d9626813b011427280190016023435185cb013a1cf4202409d803201e400a804509ca002c346958d2d1d02361c98015013a0d2203bd4e51ab251bc45f88990195016e0e580030032009c07f9372808b006403b80150466034404680a1008a357c02d8fb301523f249e991f8815300640e594530005016e0228015078e022c7e2905b1fa208cc068808d01523f3c6af80a10396000c029946f117e016c9ea95971a6e1d0406489d8808b0f1c046808b0466034402280532d3e4f5405e905b013a429205ec04500b6027627f808f8032072c047800280b702341e3823301a2016ca3780a900a635ec05088bf2c7e0ebca4086650d9e5a7c69b93d50396000c85f974b216d01161e380a1011a022c11980d1008a4f4c22e82a30cde1adc2d18dc4808b08cc068808d078e02a404581cb000601146e78da31bba3714239809d20b6377a022c23301a202341e380a90142022c02282290546013c04880bd17b6416c7b640bd878e028411980d1011a011411482a3009e024409380b103a602a40e580030032009c10e921708e60f1c04581cb000602f4975905b20d902f611980d1011a0f1c054801900f2072c001847325d606648414045878e02540e581270006006402281a907ee13c407f8d2e815302841159541012a10a49c280a9017a0114b988626811b0f1c0458019002a072c001808d01b23f145c194e70192145c03f87c7024e462445f960120d9036604687610512072c00c8079002a499c02682ab297e22fc04a822b019a093a046c019002a072c001808d20b6499c1fb8fd1217e13c4047c0c928d10236145828f051a072c001808b0466034400c80151f8a42cca7383770f961f1c88b91892502589c0d4800904a604a410d93692161022e00a93210031018607f8152803f00640e580030126011401d92028033006400f808d11c6003c11580952a82072c1fa83f700c201ec82d808b2e490066047808d0456) (ReplayFast.packedGroup 6 0xe0a03fc089080a05bc009808702ce0534131807f13a2274c0d28439033e26da0d2c09907fa182c1b380b50f2e27620cfc08902ce147425183d30bbe1c8c009834b0f46069ca3780930386011a0b3c723011205bc00982750f4200940b392a88113416c03482fb0762021c1fb851b03a6022439484ab0942129c3cd87eb0bf6170405081c9002e4d54a23829b0029022603482fb01ce146c07b93f115423de40e9810101ee2a847a684f10aa605ec52e8a6514ae182c26084c725d64212043c087033e01a41d882fb0111067e0438013033e0e9c0d9419f802602265e996470b21021e2d686b90cf6177498680870706177435186b90cf602e4043c1a507a500ce04980910066021c044819d015e1c7c07483ac831f02ec26f88cf0d921b4416582c72b921a64ace8289009a57f4079804917be06147a48f4d2de2302c5f58769181105f61a880f482a701a46bd963f0121031e1a880c6823f02b48564115815a3dba083c4191d120b5c74140ef8bce02ec7739733022903aebac8f69076256fcb6140d19dd23b4c24b8ef080d30fdc03486770cd20a4c1488287052a098412f851b0a421d6c36680f501a2011c07786c3075a00d424092d926b2072425580eb0355034603485210522146c33b875b00560a1c14a94b701ea19a436693ab01a203242218f79250636b4a7283b101960b42077c04700661b0a034c3f700d20a1c14a80cf1b7e5a4c0c540698cfa011c048955d02a6011c36180350cf619a4149828707ea06e403486cf0b1a15a45e48d3c8197028407040bb801e017205ac14d0043098c94d400f801e008401b802d016a404413180bb2aa603242d48f2a8177098c07b817b253502d6932905b004200dc01683f7001e404405a93f51096213488b87c10c8902d63b080372c2200ac01684f1019202d47ff90692bba554c3d880fd020e1ef41b3926e816b00ac0654053861e5db201bc1b907e900860108037008e00cc04880892766076a01bc021023e063c34f95dd00a651bc45f8d7b24ce04dc1fb80bb016a4d84b4e4021806e03bc0148021023f00b4a11806f0389022e13189ba806f003c045819f00520fd44ab96b701260244aee91492aa600dc08f816901d203941e9802326c2178c0b5969d0882199c39c82630192273c0be89d2833f022c01481e3031f255c1fa408ba29200dc0238091015e01dc10d8d7b00b2577407e9553031e1d8493283f7026e03940118171033e053c0b5806d237a0b345e497591ed613c404582d71ea9063eaa995dd031e047a077c0ef011200cc0ea802c8043011c01980911af6021c04480af2d81003e00780212752074401b914903b2011c038809103b735ec0579267026d076600780211e92098c06481d720b603da0ebc02d06ce27120e8c00f01de02240e8803283ab508c0378a0083a3098c8d640218042098c064850c8227072c036402180660224007808701de01c403b80470122047c07480e507a605c4011936100da05ac8de82cd17923dea007d553001e011c0198091010e046408980290a220eb429d8792801f00b4aa98021001e0716131937c801f554c050806f01be0a341478287038a104cbaf961102324b0c04381d3001e066c1d681b52bfa13b439641c5aaa6028406f82c3059601bcb0881c50846416c93380c907ee023427884a71542420c2918f78838b554c05080df0592062e06489c8820711b49e18103024e4f74023809082e70b34a5b416582e616bc037409b88b6059404d8c3e82cb08dc11c8ba2816b128ca7440af851a02d4057879300da05940c541bd8142066a0d1c16911620a8a07cc0f905d22f7a0cac0390b0505e694497608263011c0488ec7024a04c407380590846074c0bc81c729b505e61fa8047012204c4073805903a6108c763812513ce051c878806b13d211344db415383265392082c51b038a1c8c0d3819481f7055407d8105029903ee01481a3020a146c07d8263023603249b385a50d4e0754a1f82eb15a62b62082c099080a10dc03f811b06ce054a07dc10501f6026420284370ca903ee0de80fb02f207440eac47b0a36139c0eb972882f303ec28d8179034607440ea81d78d4611ec28d84e70dd61c7c391894283ab03cc06483c4837b03ec0de81d1823610f20dec0fb03b212b42d2417981f6098c0d14121973611545ca410581f6068c0bc81cf020a101421b807f023626da082c0fb023603dc28e847b0be24d9a07dc0fb02f204140e781210f7600a403f89b6820b00a40a640fb820a06f402381d1012203ec09393c31d2903ee0e8804702421eec16a80911d4603ec285836716ca184c2f641bd82421eec13181bd022a3b141b380c9154506f601687bb0379074674d82d51d89073e16294b682a726dc0a989e2837b1a2c9ee846d1d29041630480290015038e1458289020901c601a81bd037201c203bc0470125000e0389745000501660c980768073016401c40e180b2038a06fc05901c101be02c80de800701bc001407180e2000a036c06d000501d603a80028397075c001406b80d6000a0dec1db000501a6034800280cf019c00141b9876e000a019c033000500d601a8002808f011c0014181830212fa0d5c33308bd02ae3b080aa833357cc2e3418f868206c20b0c2c702c10016002802c8277089c01640bd8d6a02f2022c2950089043e06692808203)))) (q (q (ReplayFast.packedGroup 6 0x5ca018c0250ec20b1c0be402580260084028851701921d84397802502b6073c0188b11161a1ddc58740318ec2146c04689d913aa1d8c4eb40258ec2004c010872f01a62a8428d805327e1005601280490ec2004c010872f002a0fe41f9804b00a6073455080ab002f018402794e500421cbc025876100260fcc1fc8053039a2a8435a932700a201a4179800d046a005c45686cd00aa57f433382970a22029401c81a0802f539435a801307f201a4010872f05121b14071807f012e005c0998031066a12a42518411068501fe144801307e6008439781372c7a06d42fc80f880ab01543664061809e5394010872f00961d8400983f307f2014c0e68aa100a20a3414e86d10d9a08d402ac0df0331013e00983f907e6012c0298055088a4e54027813f012d0156009805100421cbc025876107e60fe402981cd15420bcc0068d5900aa08d42be819480ab55b495286d080a71d84009806900421cbc17d978d010d012e00983f30ec201a4010815b0096014c38f82fb0bea11f422094e480a7004c1fc804b1b921d841f980210e5e0734266404b80261d841f980210e5e17fc303944307a2551c09793a509990056012805100921d84009806900421cbc93383f7011a00542ed871f28ca510c17d978d0c42309c26881652846138200ac02500c2004c933805100921d84010872f0152012c0cd801700aa0d4406380b3002a014c50d405581521d84933808d154201545e280e3296e0324168406180261d84933808d00421cbc14595df011e144455088ad2c11012e00992670ec20084397804a80a31d8400980210e5e039c03b926707ea064c0288181011e02ca024c0250ec2004c010872f0812439428d85db009200b405480e70097012c047805080930fd4009402580260084397802502a214842044025802600840308049008e499c1fa8193030200940df40498092018403f80210e5e1eb4a05853f096a510c80d407f8092018401094bd0f8e462403f90c7046a535480d407f802601a4010872f0bb61c7ca2182fb184e027c29f94230381018682d80128093004c1cd801300421cbc0308f170092082c7bc4061804a0082024c049004e175403040498c12004c0108047012235ec93380a9026e0096af29608802700941c1801301320e3c0a6863b044205fc012801300421cbc10480b902be2f5c2ac836119023032012c0250042053400980c904c6012410489bc809302640a680b50192098c16889d3047226fc071819701bd009601082f3001a05341ba876100261cbc2f3848f0192098c4eb89d30e1a23cc47688e1236e0094bbd868d136e0c8c4de40258f3e1e5c4ea89d926fe47644dd8163137d00862f3848f0092008404c8405029a0d9c01280890ec2024c064826313ae274c05b879f0f2e01fc4ea89d90d061b5438388f311da23848db89ff23b226ec4df82c301c102de0a68263019209e44e64093804202642028367016902260108099080a0d9c07b80b4804b05bc00980b70d1a046c6dd80f713c500860248021004a146c389855907e610f4090807f02365adc1179107244a0414640402587ee03c4012817b01ee051402485e7091e1b440438f7907ea5adc04680931af602240c981d30302536406581631411032e52f825d14ae10c483f40898196298452f8a6514c62824341808926fd03c60a2828d05160fd4025d6b7075a12040e44025804201a4024852100961e8413a802528ca25ec078404b8092051401081670a422e24034897b013e0f4c0b085df0095059e0c180f10d3236120b0cb89013e48c4257414581ce01fc2c980210092179c1fa905b011a071c01685b70b6216f40bd93270306282452f8a65147e296c52e815d035a1a4c30588148043499c82d80f702f6051401080e6828b00341fa96b70066032413181d68243146c176843d235e13a408d405587ea16f402a40f985160b2c0ba85c281571b4489f809b81c6026a043c0ab15420d7c1ae93f10ea623542ed871f0be6510a028c3f5011a5adc55080932f1a038c368404b85120b1c98340498e4603dc028801300921c8c025807f21fe038c39180510092012c03f90ff0596015404c404b880a0e0c04c83690096145c628405187ee012604384a10e3e12ac394872307a61fac07b85fb00a21ad487f828b051201242aa8014810f12ac391851b0d4603dc0bd816f0bf603ec21c8b4080a31ca403f910d01f2048425584ad010e014407180e1030a475c0b6405181f201fc0288092824301fc07c80510e4644343008729028a024c0718120828b021c0a2852a8243586c070c19701c10146028804728f64a7c15e80e081f31c8c88681cd00fe03e40b086ef010e05441ad942302ce12b409041678e463d340b388bb05ed059e3918f4d02a22eac98b855709b215720b0c07f0e46443430087290a5612ac0a2c3f5020202a4b5b83ad03360a7c2aa40f980de011c0de408787ee053203fc07f07ea021a044c6d51909021e04480870e4610140b7801300fe03e430185ff0abe03c207cc5df0bba05141a581870f46157c99f85f902c20d4407c4089810e1c8c0b780130a3a4d9c05b811a810f004c03f82a10d4603dc0bd85dd028a28842fc818680ff0224009816f00fe05ec07b809914be021c1fe863b07dd021e0bd80f714be10e44f1811b010e2964238858509fe3de2043c4ab03e2) (q (ReplayFast.packedGroup 6 0x14009800b019205740c6815100360ec424c94f7115e539409184f1025210b4a3480ff008a030c57781cf14bd003e007800503bd003e05d800f000a002c7748ef109f2032406893f5117e212409392530295003e0028013001e3ba40aa81031d41006603480128017001400c84010176001400c814d001603241318051018a029c06089b680a3001400c814d04c60e52025c0471af6068c0304031800a086c6e18031023e053c4588744806300149db90aa805308246ed4021800a04ec7744019800a00a4002801904c6108c01580310b2600840258c35028e01f43e187c7109e4624064938901d64a0411d8aee8097001413190c9031500c600c80c9000a0064010802d04c6108c01889c913a6432403289bd1d8e35c41048178806300b403794230115008600c802d06ce012a00cc04700f6006402880ba8033001403d80470122049c029802101ce0fd41fb819309e2074c2118019219200c49a7853f083202b47b794430e4a1e6409294da806300148648ec71ae204f40868725268a018c3ba8110803300142118047012201dc0348019186a33740188301027a29e44e4823b2e8a2832018c005008e024403d802101ce0fd40c98c3500ee0474074871f07a606742e5803500b6335c7438cdb02123a0a00cc00500e646ac00c4021800a108c02a8047012201dc03480211c7e5d1400f8a25140200c40a34063800a43242f7811480430014010842300aa007c32e402180aa011c048807700a601a4031800517b2108c1b0801f144a051c1b389bd004204f43cc89dd03ba090a031d7090179017639086aa80ab0014211807b00e201540b4803500ee0184031805d00e635c409e8067139229e4067823b05922832033c00521924a24baf4063800a22c40298423008e02446bd806906c2049407480e500c628945168147047628040e581a32c7e46f435a83c080c722c401a8047012201dc034832f02e201b405e86df0f45017602e89dc80c3011c6bd819b02c65c24036405d800a108c4f3814700f6011c0488d7b00d20d848788171039647740d191bd13d21ad40424055800a00d40238091023a5acc1d680af13b9014e012805302a20d9c0258e9080a700140128053000a009402a8f71004a0544a4e8f830f961f0c10391e31f0a017489795c51efe12647ad405d804a173c7c14055804a00bc0a885e72c660174a4e84f908ce53fc6a987c304b6107c37b806100aa3e1436b85d1082e23b432b4061a88614fcb17405d804a00147b84055804a56ec7c2405380523de2028c0e70065013e0028ec68097003405d4049858e03d201cc0050a4d00de0be80c7058a01d2012c005002600a400280130ec206c2011c0050052004a00ec0052d65004e002840100b9001600e8005006e098c08c804b01fa004c0648023189a274c3ef86470091008e0028037023200e4748801d000a00dc08b804f009600e401580fd0046004ca4587c70f923e0c78b918924a649fc0128f79093211ec28d80831f09013e0278037803a00e40648036809f007400280fd0026046402780cd0192018c09d80490f71013e0028119003a012c01c80fd1d16522c3e4824b1efd012e016801c80931f14a458e8c806f00741318048804b0324b008f5a800b00741318025006e00740168023091e00e402482f30096273428d808d13b2013c4e2836f06ca0db402889d70daa014c99389d50d0623f438588f311c2001435640538072008c02589cd0a3602344ec805113ae1b5400e802d006e012402789c506da0dbc179848f03c22702028c051003a00b401180370072012402589cd0a3602344ec804f138a0dbc1798013065643fc4e089d51f0604ec8cd4051936e007401180370072012402589cd0a3602344ec804f138a04e44dc802d06da0bcc02680d700a20c6c19584a7138627044e49473105209b2028c0230096273428d89b7003a00dc01c8049011a276402789c5027226e402681b52bfa014418a82730b0d014601c80230096273428d808d13b2275c00e802d006e012402789c506ca0dbc1798013091e270434788fd0c120272027c2f3005a031c0be82c7063a0c944dd89d51382275c06681af2e79012e90b8022809303dc0bd89c48073416c0114037804a26f2018c23b14590096064801c8047004c02e401d829a00dc01280471af6024403b8069002602ec1fa926720b6064c033806b03a65dcc0fe8bbf02ee06d422193612e12066c2f08023003a416c5df83f70162004c05d8e3f019e0afc018810119860eaa018c48100d2045c01884ed2ae500c60098413229e2f248d2402382a21c9c0118e3f057e03b407280a321e213647a6871b066900960238d7b012201dc00980bb07ee146c290805903a600940b1806d006200d400f402587ee01dc28d852103fa01640238091002602ec01281b519b218841d6804d0a72056c3688793088600d409a801f145500961fb80590a36074c29080470122004c05d8031003e009401a80af075900c600989bd144e063c173402587a20fdc03b851b0a4207f40238d7b00d2004c05d80f3003e045c00a8da502fa068c2218d54804328a44de81411441005e02380d50d0a00d40364015806a044a009c01320b6005401082f3001a3a4400983f700620094028801301921d8428d80530072013c00b94e5227e1b4404d801a80732f1401682d10152) (ReplayFast.packedGroup 5 0x1c7c218805700f500a60148060803f007c03f4025804200240468023004a00e427f8083006e056c02490d901724eb2016c1270035009e10d800c8043002c6bd401b80160242006c00900ed002e02380098096009c004800d0bce002c00d80c90041002e0168009001a002c0578c34801300b4021800d004e00ec01592150f8e46243e5911700de01a42e78c352c4e4a043d68691082a002401e803f036e150c9db948f043e08dc1a2934d10561f94b9686fb2b3100ee00685e72b4602ec020802300ca36cc90a4027801a179c05d400f835200ea006c00f004e0034025c0c90a164fd4424884d24a61f040289627024e58e200cc019009500c600c803080270fdc009400b801606ea060c1530025000e00c8002800b001407740bd80260014098407180e2004a02cc059002502e60c98012816f06e4009405f800a017a05ac019017900960128f788167039c00940ad800a02b2058c00b0b9102be0029758815722bc00940a9800a4322053c0050ea10296002828481470014baf409f800a064204ec0191a6d026e0029170813349940094097800a051a04ac019270d024e00c8818811f006438a408d800a108a045c005023902260058148810f002c52a408580162982041c00b14b101fe0058a2080fb002c623407b8016295a03cc0051dd501ce0028ee880df00146cc4069800a3652033c0051a7101960028ee480c700147ff405b803219fa02ac00b1871014e0028f6c80a3002c0a54045800a3dba01dc00b047900ae0028ecc80370014773400d804a0064009800500760e7400d8041001a33f4776962700561ee4941910b1dca22bc2ac80fb12ae1c9416e844f1d56176c4ad400d804a0014009802b229600349418045200e49947ff40458026002c02096270f7a494c3df91ed01920e7400d81af08ea086c04a83f7024e13c40a5403b800a00ec064826308465b0c4e4403b80865b6c01d4043ac22004a01dc03b000a00b4066942322963b9a01dc00b005a4a043df91ed0479009e0078d6f08ae0014013826f0f72043c7b54027800a1b040228013000a00940138043007641c424c807d216a1f2c3e385d50442445c8c4974703e500ee002800b0b260324b19802700a236647f482dd00fa411c61a87ad0f961f1c3e4810b083a105488b918924a6050c25b9627024e002401d8fef012d014600980050016010c06483b1093253dc4578d5909e215bc02890051ffe1754329822107be1f7c45c8619266e130c0a5405180260ec4a72842d29ee13c4064855f242a1f1c8c488772bc64a02021c02500260014005807902a2006c06e83b105ba22bc0ab80430252099ca884045804a))) (q (ReplayFast.packedGroup 4 0x1d2008d2730009002e00080050016004420c809f0fa5004661a80048017001c002800d0012000400d802f0016004404d80810f96445c01a92730062008c0264011a5120012005c001000a48f405191aa800b008c00380051d11001e00080ba800b13fc004801b0152001c05c8005016e023466e800b18f2021a005c0090002002c0368011006a005c24e400b8036002400080a10126005416180d515d601f2002c005003a041a003c02500360024005808d00aa31943cf8c7918d201d457480a10586114c0608c62800b0004013800900e6017c03880048003002c01280090166004c04c80590066074c01c8001015a0194015803700f100060058025001202cc04c80330072040c0008e9d000e3ab401a8028800f002c0128009016600e404c803300023bbc68080068053002c012800d001202cc04c8033005202f2000c00b005a009400480b3013200cc01c841900b200041cb884310c24f14741400180160094016800901660264019803900b20004ba88e82800f002c0128009005a02cc04c80330072016406c812d0256036c20c8007063e5d4201cc02d002613c401c810d297a45ec0444039801202b40228009004a00b40598059002613c438f826f00ae1f7c0288025001202fc05980590132074c03d84530162021434d8406806f) (q (ReplayFast.packedGroup 3 0x2400c400180360034004800f006a0044b8480b5013a31e415f8061000a01fc00d80090046002c0038001001a00940078159011a00d400880030172074c276816b01e60174047805b0f46029c3d44005801a006c0048005001e00d40089709013a0afc001806b2cba0622008c0052712019a007c005002204340048011015a019c006800f000a001c0008025009e029404a837b003d0046000800529161f1c3e4914324a60044009911b00a5004e011802d00c613fc044400f82d2002e0048007001602dc00e808d0116003c04b8b6c801f008400d8025004e001c0048005001602dc055801d29161f2c8f69773001e) (ReplayFast.packedGroup 0 0x9001e00d400880030002044a001c00d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39752 : (runProg 6 (evenMask 217) (s39752,get4 s39752 0) p39752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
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
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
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
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h22 h34 h36 h38 h44 h71 h72 h74 h80 h85 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s39752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,Z7553,(R u1 Z3 1)⟩,⟨Z1135,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1135,Z1135⟩,⟨(R u57 Z2076 57),(R Z5474 u22 22),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6752 u10 10) u74 74),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3743,Z7794,(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u27 Z1364 27),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2311 101),(R Z5787 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2946,(R (R Z6906 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z674 16),Z3884,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1512,Z5027,Z1512,Z1512⟩,⟨Z2443,Z6082,Z2443,Z2443⟩,⟨Z3174,Z7036,Z3174,Z3174⟩⟩,⟨⟨Z929,(R Z4564 u36 36),Z929,Z929⟩,⟨(R Z1653 u80 80),Z5180,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2627,Z6488,Z2627,Z2627⟩,⟨Z3280,(R (R Z7290 u10 10) u74 74),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,Z7655,(R u65 Z33 65)⟩,⟨(R u21 Z1152 21),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5594 u120 120),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R (R Z2853 u103 103) u120 120),Z6776,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3784,Z7817,(R u65 Z447 65)⟩,⟨(R u91 Z1392 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2358,(R Z5857 u120 120),Z2358,Z2358⟩,⟨(R u121 Z2978 121),Z6929,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4032 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1539,(R Z5052 u120 120),Z1539,Z1539⟩,⟨Z2475,(R (R Z6185 u10 10) u74 74),Z2475,Z2475⟩,⟨Z3197,(R (R Z7209 u10 10) u74 74),Z3197,Z3197⟩⟩,⟨⟨(R u91 Z979 91),Z4688,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1787 u33 33) u36 36),Z5357,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2658,Z6590,Z2658,Z2658⟩,⟨(R Z3311 u120 120),Z7339,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z7682,(R u1 Z92 1)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R (R Z4828 u8 8) u36 36) u72 72),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2219 u108 108),(R Z5714 u36 36),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2871,Z6835,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z570 16),Z3824,Z7848,(R u16 Z570 16)⟩,⟨(R u91 Z1424 91),Z4984,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2394,Z5974,Z2394,Z2394⟩,⟨Z3074,Z6980,Z3074,Z3074⟩⟩,⟨⟨(R u16 Z796 16),(R Z4256 u22 22),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1559 27),(R Z5091 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u34 Z2544 34),(R (R Z6221 u10 10) u74 74),(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨Z3219,(R (R Z7240 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨Z1014,(R (R Z4738 u8 8) u72 72),Z1014,Z1014⟩,⟨(R Z1869 u108 108),Z5390,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2695 u120 120),Z6658,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3359,Z7383,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3668,Z7772,(R Z165 u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4856 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5750,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2930 121),Z6870,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z642 u5 5),Z3860,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1477,(R Z5008 u120 120),Z1477,Z1477⟩,⟨Z2421,Z6040,Z2421,Z2421⟩,⟨(R u57 Z3124 57),Z7014,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z906 u22 22),Z4452,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1606,(R Z5134 u120 120),Z1606,Z1606⟩,⟨Z2582,Z6286,Z2582,Z2582⟩,⟨Z3264,(R (R Z7268 u10 10) u74 74),Z3264,Z3264⟩⟩,⟨⟨Z1034,(R (R Z4756 u8 8) u72 72),Z1034,Z1034⟩,⟨Z2011,(R Z5443 u22 22),Z2011,Z2011⟩,⟨(R u101 Z2738 101),Z6710,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3471,Z7513,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3539,Z7557,(R u1 Z10 1)⟩,⟨Z1139,(R (R Z4788 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u121 Z2100 121),(R Z5497 u22 22),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2806,(R (R Z6758 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3749,Z7804,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1379 91),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),(R Z5812 u120 120),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2950 57),(R (R Z6912 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z681,(R (R Z3984 u8 8) u72 72),Z681,Z681⟩,⟨(R Z1524 u22 22),Z5033,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u44 Z2447 44),Z6086,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3180,(R (R Z7179 u10 10) u74 74),Z3180,Z3180⟩⟩,⟨⟨Z933,Z4592,Z933,Z933⟩,⟨(R Z1657 u80 80),(R Z5189 u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2641,Z6500,Z2641,Z2641⟩,⟨Z3284,Z7309,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,Z7662,(R u1 Z38 1)⟩,⟨(R u71 Z1182 71),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5648 u120 120),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R Z2858 u103 103),Z6798,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u27 Z531 27),Z3799,Z7836,(R u27 Z531 27)⟩,⟨(R u27 Z1396 27),Z4945,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2368,(R Z5869 u120 120),Z2368,Z2368⟩,⟨(R u121 Z2982 121),Z6951,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z725 16),(R (R Z4048 u8 8) u72 72),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1543,Z5056,Z1543,Z1543⟩,⟨(R Z2485 u80 80),(R (R Z6190 u10 10) u74 74),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3201,(R (R Z7213 u10 10) u74 74),Z3201,Z3201⟩⟩,⟨⟨Z989,Z4704,Z989,Z989⟩,⟨(R Z1812 u103 103),Z5367,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2668 u36 36),Z6595,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R Z3316 u120 120),Z7351,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,Z7700,(R u65 Z116 65)⟩,⟨Z1232,(R (R Z4838 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u44 Z2224 44),(R Z5721 u120 120),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2875,Z6850,Z2875,Z2875⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z3829,Z7852,(R u44 (R u16 Z583 16) 44)⟩,⟨(R u91 Z1428 91),Z4988,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2402,Z5998,Z2402,Z2402⟩,⟨(R Z3099 u108 108),Z6990,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4300 u120 120),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1571 27),(R Z5099 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2554,(R (R Z6225 u10 10) u74 74),Z2554,Z2554⟩,⟨Z3236,(R (R Z7245 u10 10) u74 74),Z3236,Z3236⟩⟩,⟨⟨Z1019,(R (R Z4742 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u37 Z1885 37),Z5403,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2699 u120 120),Z6670,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3376,Z7389,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z183,Z3691,Z7782,Z183⟩,⟨Z1318,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1318,Z1318⟩,⟨(R u37 Z2281 37),(R Z5758 u36 36),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2934 121),Z6875,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z648,Z3866,Z648,Z648⟩,⟨(R Z1495 u85 85),(R Z5012 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2430 u103 103),Z6055,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3138 121),Z7024,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z914,Z4468,Z914,Z914⟩,⟨Z1621,Z5145,Z1621,Z1621⟩,⟨(R Z2591 u98 98),Z6368,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3268,(R (R Z7278 u10 10) u74 74),Z3268,Z3268⟩⟩,⟨⟨Z1038,(R (R Z4760 u8 8) u72 72),Z1038,Z1038⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z5454 u22 22) u36 36),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2754,Z6719,Z2754,Z2754⟩,⟨Z3489,Z7533,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,Z7561,(R u65 Z21 65)⟩,⟨(R Z1143 u85 85),(R (R Z4793 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2112,(R Z5532 u36 36),Z2112,Z2112⟩,⟨Z2827,(R (R Z6762 u10 10) u74 74),Z2827,Z2827⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3754,Z7809,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u91 Z1383 91),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2335,(R Z5847 u120 120),Z2335,Z2335⟩,⟨(R u57 Z2954 57),(R (R Z6916 u10 10) u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z691,(R (R Z4000 u8 8) u72 72),Z691,Z691⟩,⟨Z1529,Z5040,Z1529,Z1529⟩,⟨(R u16 Z2451 16),Z6093,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3186,(R (R Z7184 u10 10) u74 74),Z3186,Z3186⟩⟩,⟨⟨(R u27 Z945 27),Z4632,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5316 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2646,Z6570,Z2646,Z2646⟩,⟨Z3294,Z7315,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3599,Z7673,(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1196 u85 85),(R (R (R Z4811 u8 8) u22 22) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2175 44),Z5660,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2863,Z6804,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z546 91),Z3814,Z7840,(R u91 Z546 91)⟩,⟨(R u27 Z1400 27),(R Z4957 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2377 u102 102),Z5954,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6956,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u71 Z765 71),Z4100,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1547,(R Z5078 u36 36),Z1547,Z1547⟩,⟨(R u57 Z2499 57),(R (R Z6202 u10 10) u74 74),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3205,(R (R Z7230 u10 10) u74 74),Z3205,Z3205⟩⟩,⟨⟨Z1002,(R Z4720 u120 120),Z1002,Z1002⟩,⟨Z1850,(R Z5377 u36 36),Z1850,Z1850⟩,⟨Z2681,Z6610,Z2681,Z2681⟩,⟨Z3328,Z7366,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3644,Z7719,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4847 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2230 44),(R Z5734 u120 120),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2879,Z6854,Z2879,Z2879⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3835,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1447,Z4993,Z1447,Z1447⟩,⟨Z2407,Z6022,Z2407,Z2407⟩,⟨(R Z3103 u108 108),Z7005,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4320 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1585 91),(R Z5111 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u34 Z2560 34),(R (R Z6230 u10 10) u74 74),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3251,(R (R Z7259 u10 10) u74 74),Z3251,Z3251⟩⟩,⟨⟨Z1026,(R (R Z4746 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1901 101),Z5409,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2712 37),Z6682,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3425,Z7396,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3697,Z7786,(R Z190 u72 72)⟩,⟨Z1344,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1344,Z1344⟩,⟨(R u37 Z2290 37),(R Z5771 u36 36),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2938 121),Z6879,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z660,Z3875,Z660,Z660⟩,⟨(R Z1499 u85 85),(R Z5018 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2435,Z6067,Z2435,Z2435⟩,⟨(R u121 Z3149 121),Z7028,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z921,Z4524,Z921,Z921⟩,⟨Z1628,(R Z5154 u36 36),Z1628,Z1628⟩,⟨Z2600,Z6382,Z2600,Z2600⟩,⟨Z3272,(R (R Z7282 u10 10) u74 74),Z3272,Z3272⟩⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z4765 u8 8) u72 72),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R Z5463 u22 22),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6725,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3508,Z7537,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,Z7565,(R u65 Z26 65)⟩,⟨Z1147,(R (R Z4798 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z5547 u36 36) u120 120),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨Z2832,Z6770,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z417 1),Z3763,Z7813,(R u1 Z417 1)⟩,⟨(R u91 Z1388 91),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),Z5851,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2974 121),Z6924,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z717,(R (R Z4016 u8 8) u72 72),Z717,Z717⟩,⟨Z1534,Z5044,Z1534,Z1534⟩,⟨(R u16 Z2455 16),Z6100,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3193,(R (R Z7203 u10 10) u74 74),Z3193,Z3193⟩⟩,⟨⟨(R u91 Z970 91),Z4668,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R Z5323 u22 22) u120 120),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2651,Z6579,Z2651,Z2651⟩,⟨Z3302,Z7334,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3614,Z7677,(R (R Z87 u74 74) u98 98)⟩,⟨Z1210,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1210,Z1210⟩,⟨Z2209,(R Z5708 u36 36),Z2209,Z2209⟩,⟨Z2867,Z6823,Z2867,Z2867⟩⟩,⟨⟨(R u91 Z555 91),Z3820,Z7844,(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),(R Z4963 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2382,(R (R Z5962 u10 10) u74 74),Z2382,Z2382⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6976,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4156,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1551,(R Z5084 u120 120),Z1551,Z1551⟩,⟨(R u121 Z2529 121),(R (R Z6212 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3209,(R (R Z7235 u10 10) u74 74),Z3209,Z3209⟩⟩,⟨⟨Z1008,(R (R Z4734 u8 8) u72 72),Z1008,Z1008⟩,⟨(R (R Z1865 u98 98) u108 108),Z5382,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2688,Z6618,Z2688,Z2688⟩,⟨Z3352,Z7372,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3661,Z7729,Z141⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4852 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2239 44),Z5744,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2885,Z6859,Z2885,Z2885⟩⟩,⟨⟨Z622,Z3841,Z622,Z622⟩,⟨(R u21 Z1461 21),Z4999,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2414,(R (R Z6034 u10 10) u74 74),Z2414,Z2414⟩,⟨(R u57 Z3111 57),Z7010,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4408 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1592 91),Z5125,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2571,Z6258,Z2571,Z2571⟩,⟨Z3259,(R (R Z7263 u10 10) u74 74),Z3259,Z3259⟩⟩,⟨⟨Z1030,(R (R Z4750 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u37 Z1961 37),(R Z5431 u22 22),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6696,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3447,Z7506,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z247,Z3729,Z7790,Z247⟩,⟨Z1355,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1355,Z1355⟩,⟨Z2299,(R (R Z5779 u36 36) u120 120),Z2299,Z2299⟩,⟨(R u121 Z2942 121),Z6883,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z669 u69 69),Z3880,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1504,Z5023,Z1504,Z1504⟩,⟨(R u16 Z2439 16),Z6071,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3160,Z7032,Z3160,Z3160⟩⟩,⟨⟨Z925,Z4544,Z925,Z925⟩,⟨Z1643,Z5175,Z1643,Z1643⟩,⟨Z2618,Z6392,Z2618,Z2618⟩,⟨Z3276,(R (R Z7286 u10 10) u74 74),Z3276,Z3276⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4776 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R Z5468 u22 22) u36 36),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨Z2786,Z6729,Z2786,Z2786⟩,⟨Z3515,Z7543,Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z7554,(R u1 Z5 1)⟩,⟨Z1136,(R (R Z4785 u8 8) u72 72),Z1136,Z1136⟩,⟨(R Z2086 u33 33),(R Z5478 u22 22),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z6753 u10 10) u74 74),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z290,Z3745,Z7795,Z290⟩,⟨(R u27 Z1371 27),(R (R Z4880 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2313 101),Z5789,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2947 57),(R (R Z6908 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z675 16),Z3888,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1513,Z5028,Z1513,Z1513⟩,⟨(R u16 Z2444 16),Z6083,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3175,(R (R Z7174 u10 10) u74 74),Z3175,Z3175⟩⟩,⟨⟨Z930,(R (R Z4576 u36 36) u120 120),Z930,Z930⟩,⟨Z1654,(R Z5183 u120 120),Z1654,Z1654⟩,⟨Z2630,Z6490,Z2630,Z2630⟩,⟨Z3281,(R (R Z7291 u10 10) u74 74),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3574,Z7656,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1173 u7 7),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5604 u120 120),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6777,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3786,Z7833,(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),Z4910,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2359,(R Z5858 u120 120),Z2359,Z2359⟩,⟨(R u121 Z2979 121),Z6930,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z722 u74 74),(R (R (R Z4036 u8 8) u72 72) u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1540,(R Z5053 u120 120),Z1540,Z1540⟩,⟨(R Z2482 u108 108),(R (R Z6186 u10 10) u74 74),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3198,(R (R Z7210 u10 10) u74 74),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z980 91),Z4692,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z5363 u36 36),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2660,Z6592,Z2660,Z2660⟩,⟨(R Z3312 u120 120),Z7340,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,Z7683,(R u1 Z103 1)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4831 u8 8) u72 72),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R Z2220 u108 108),(R Z5716 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2872,Z6837,Z2872,Z2872⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z3825,Z7849,(R u44 (R u16 Z572 16) 44)⟩,⟨(R u91 Z1425 91),Z4985,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2398,Z5986,Z2398,Z2398⟩,⟨Z3089,Z6983,Z3089,Z3089⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4272,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1560 27),(R Z5095 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u34 Z2547 34),(R (R Z6222 u10 10) u74 74),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3220,(R (R Z7242 u10 10) u74 74),Z3220,Z3220⟩⟩,⟨⟨Z1015,(R (R Z4739 u8 8) u72 72),Z1015,Z1015⟩,⟨(R (R Z1870 u98 98) u108 108),Z5391,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2696 u120 120),Z6660,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3372,Z7384,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3670,Z7773,(R (R Z166 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4857 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z5753 u36 36),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2931 121),Z6871,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z643 u5 5),Z3861,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1483,Z5009,Z1483,Z1483⟩,⟨Z2424,Z6046,Z2424,Z2424⟩,⟨(R u121 Z3132 121),Z7015,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z908 u22 22),(R Z4456 u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u16 Z1609 16),Z5136,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2585,Z6354,Z2585,Z2585⟩,⟨Z3265,(R (R Z7269 u10 10) u74 74),Z3265,Z3265⟩⟩,⟨⟨Z1035,(R (R Z4757 u8 8) u72 72),Z1035,Z1035⟩,⟨Z2019,(R (R Z5444 u22 22) u36 36),Z2019,Z2019⟩,⟨(R u101 Z2740 101),(R (R Z6714 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3472,Z7516,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,Z7558,(R u1 Z15 1)⟩,⟨Z1140,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1140,Z1140⟩,⟨(R u121 Z2102 121),(R Z5498 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2811,(R (R Z6759 u10 10) u74 74),Z2811,Z2811⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3750,Z7805,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1380 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),(R Z5813 u120 120),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2951 57),(R (R Z6913 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z3988 u8 8) u72 72),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1526 u22 22),Z5035,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6087,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3181,(R (R Z7180 u10 10) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z934,(R Z4608 u120 120),Z934,Z934⟩,⟨(R Z1658 u80 80),Z5190,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2642,Z6510,Z2642,Z2642⟩,⟨Z3288,Z7311,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3591,Z7663,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u71 Z1184 71),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z5649 u120 120),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2860,Z6800,Z2860,Z2860⟩⟩,⟨⟨Z534,Z3810,Z7837,Z534⟩,⟨(R u27 Z1397 27),(R Z4953 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2371,(R Z5870 u120 120),Z2371,Z2371⟩,⟨Z2998,Z6953,Z2998,Z2998⟩⟩,⟨⟨(R u16 Z728 16),Z4080,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1544,(R Z5073 u22 22),Z1544,Z1544⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6192 u10 10) u74 74),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3202,(R (R Z7214 u10 10) u74 74),Z3202,Z3202⟩⟩,⟨⟨Z992,Z4708,Z992,Z992⟩,⟨(R Z1813 u103 103),Z5370,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2670 u36 36),Z6596,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3317,Z7362,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z7701,(R u65 Z117 65)⟩,⟨Z1238,(R (R Z4842 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u44 Z2226 44),Z5723,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2876,Z6851,Z2876,Z2876⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z3830,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u91 Z1429 91),Z4989,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,Z6006,Z2403,Z2403⟩,⟨Z3100,Z7001,Z3100,Z3100⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4304,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1572 27),(R Z5100 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u34 Z2555 34),(R (R Z6226 u10 10) u74 74),(R u34 Z2555 34),(R u34 Z2555 34)⟩,⟨Z3239,(R (R Z7246 u10 10) u74 74),Z3239,Z3239⟩⟩,⟨⟨Z1021,(R (R Z4743 u8 8) u72 72),Z1021,Z1021⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z5404 u120 120),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2700,Z6672,Z2700,Z2700⟩,⟨Z3378,Z7390,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z187,Z3692,Z7783,Z187⟩,⟨Z1329,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),Z1329,Z1329⟩,⟨(R u37 Z2284 37),(R Z5761 u36 36),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2935 121),Z6876,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z650,Z3868,Z650,Z650⟩,⟨Z1496,(R Z5013 u36 36),Z1496,Z1496⟩,⟨(R Z2432 u103 103),Z6060,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3142 121),Z7025,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z916,Z4472,Z916,Z916⟩,⟨(R u16 Z1622 16),Z5146,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2592 u98 98),Z6370,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3269,(R (R Z7279 u10 10) u74 74),Z3269,Z3269⟩⟩,⟨⟨Z1039,(R (R Z4761 u8 8) u72 72),Z1039,Z1039⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5458 u22 22),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2758,Z6720,Z2758,Z2758⟩,⟨Z3491,Z7534,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,Z7562,(R u65 Z22 65)⟩,⟨(R Z1144 u85 85),(R (R (R Z4795 u8 8) u72 72) u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2117,(R Z5538 u120 120),Z2117,Z2117⟩,⟨Z2829,(R (R Z6763 u10 10) u74 74),Z2829,Z2829⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3755,Z7810,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u91 Z1384 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,(R Z5848 u120 120),Z2348,Z2348⟩,⟨(R u57 Z2955 57),Z6920,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z705,(R (R Z4004 u8 8) u72 72),Z705,Z705⟩,⟨Z1530,Z5041,Z1530,Z1530⟩,⟨(R u44 Z2452 44),Z6095,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3187,(R (R Z7185 u10 10) u74 74),Z3187,Z3187⟩⟩,⟨⟨(R u27 Z954 27),(R Z4636 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u34 Z1732 34),(R (R Z5317 u22 22) u36 36),(R u34 Z1732 34),(R u34 Z1732 34)⟩,⟨Z2647,Z6572,Z2647,Z2647⟩,⟨Z3296,Z7316,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3602,Z7674,(R u65 Z62 65)⟩,⟨Z1201,(R (R Z4813 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u44 Z2179 44),Z5690,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2864,Z6805,Z2864,Z2864⟩⟩,⟨⟨(R u91 Z548 91),Z3816,Z7841,(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),(R Z4958 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2379 u102 102),Z5955,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6957,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u71 Z768 71),Z4104,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1548,Z5081,Z1548,Z1548⟩,⟨(R u121 Z2516 121),(R (R Z6203 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3206,(R (R Z7232 u10 10) u74 74),Z3206,Z3206⟩⟩,⟨⟨Z1003,Z4724,Z1003,Z1003⟩,⟨Z1851,(R (R Z5378 u36 36) u120 120),Z1851,Z1851⟩,⟨Z2682,Z6611,Z2682,Z2682⟩,⟨Z3339,Z7367,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3645,Z7720,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u44 Z2233 44),Z5735,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2880,Z6855,Z2880,Z2880⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3837,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u21 Z1449 21),Z4994,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2409,Z6026,Z2409,Z2409⟩,⟨Z3105,Z7006,Z3105,Z3105⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4348 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1586 91),Z5115,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u34 Z2561 34),(R (R Z6231 u10 10) u74 74),(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3252,(R (R Z7260 u10 10) u74 74),Z3252,Z3252⟩⟩,⟨⟨Z1027,(R (R (R Z4747 u8 8) u72 72) u120 120),Z1027,Z1027⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R Z5412 u120 120),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u37 Z2714 37),Z6684,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3441,Z7397,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z191,Z3722,Z7787,Z191⟩,⟨Z1346,(R (R Z4868 u8 8) u72 72),Z1346,Z1346⟩,⟨(R u37 Z2291 37),(R Z5773 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2939 121),Z6880,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z665 u69 69),Z3876,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1500,(R Z5019 u36 36),Z1500,Z1500⟩,⟨(R u44 Z2436 44),Z6068,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3150 121),Z7029,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z922,Z4532,Z922,Z922⟩,⟨Z1634,(R Z5155 u36 36),Z1634,Z1634⟩,⟨Z2606,Z6385,Z2606,Z2606⟩,⟨Z3273,(R (R Z7283 u10 10) u74 74),Z3273,Z3273⟩⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z4766 u8 8) u72 72),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z5464 u22 22) u36 36),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6726,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3509,Z7538,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,Z7566,(R u65 Z27 65)⟩,⟨Z1148,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1148,Z1148⟩,⟨(R u44 Z2129 44),Z5569,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2845,Z6771,Z2845,Z2845⟩⟩,⟨⟨(R u1 Z424 1),Z3775,Z7814,(R u1 Z424 1)⟩,⟨(R u91 Z1389 91),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2354 u38 38),Z5852,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2975 121),Z6926,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z4020 u8 8) u72 72),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1535,(R Z5047 u120 120),Z1535,Z1535⟩,⟨Z2463,(R (R Z6170 u10 10) u74 74),Z2463,Z2463⟩,⟨Z3194,(R (R Z7204 u10 10) u74 74),Z3194,Z3194⟩⟩,⟨⟨(R u91 Z971 91),Z4676,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z5324 u22 22),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2652,Z6580,Z2652,Z2652⟩,⟨Z3303,Z7335,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z7678,Z88⟩,⟨Z1219,(R (R Z4824 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2211,(R Z5709 u36 36),Z2211,Z2211⟩,⟨Z2868,Z6830,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z557 91),Z3821,Z7845,(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),Z4972,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,(R (R Z5963 u10 10) u74 74),Z2388,Z2388⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6977,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4180,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1552,Z5085,Z1552,Z1552⟩,⟨(R u121 Z2532 121),(R (R Z6214 u10 10) u74 74),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3210,(R (R Z7236 u10 10) u74 74),Z3210,Z3210⟩⟩,⟨⟨Z1011,(R (R Z4735 u8 8) u72 72),Z1011,Z1011⟩,⟨(R (R Z1866 u98 98) u108 108),Z5383,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2689,Z6620,Z2689,Z2689⟩,⟨Z3353,Z7374,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z149,Z3663,Z7731,Z149⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4853 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2242 44),(R Z5747 u120 120),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2915 57),Z6860,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z634,Z3854,Z634,Z634⟩,⟨(R u21 Z1467 21),Z5001,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2415,(R (R Z6035 u10 10) u74 74),Z2415,Z2415⟩,⟨(R u57 Z3112 57),Z7011,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z878 u85 85),Z4424,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1596 91),Z5127,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2574,Z6262,Z2574,Z2574⟩,⟨Z3260,(R (R Z7264 u10 10) u74 74),Z3260,Z3260⟩⟩,⟨⟨Z1031,(R (R Z4752 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u37 Z1969 37),(R Z5432 u22 22),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2729 101),Z6698,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3449,Z7507,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3737,Z7791,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1356 u74 74),(R (R Z4873 u8 8) u72 72),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2304 101),(R Z5780 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2943 121),(R (R Z6901 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z670 u69 69),Z3881,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1506,Z5024,Z1506,Z1506⟩,⟨(R u44 Z2440 44),Z6078,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3167,Z7033,Z3167,Z3167⟩⟩,⟨⟨Z926,Z4548,Z926,Z926⟩,⟨Z1645,Z5176,Z1645,Z1645⟩,⟨Z2621,Z6398,Z2621,Z2621⟩,⟨Z3277,(R (R Z7287 u10 10) u74 74),Z3277,Z3277⟩⟩,⟨⟨Z1132,(R (R Z4777 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u57 Z2067 57),(R (R (R Z5469 u22 22) u36 36) u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2788,Z6730,Z2788,Z2788⟩,⟨Z3517,Z7544,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,Z7555,(R u1 Z6 1)⟩,⟨Z1137,(R (R Z4786 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u121 Z2093 121),(R Z5485 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2804 u102 102),(R (R Z6755 u10 10) u74 74),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3746,Z7796,(R (R Z294 u69 69) u72 72)⟩,⟨(R u27 Z1377 27),(R (R Z4882 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),Z5793,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2948 57),(R (R Z6909 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z679,(R (R Z3976 u8 8) u72 72),Z679,Z679⟩,⟨Z1516,Z5029,Z1516,Z1516⟩,⟨(R u16 Z2445 16),Z6084,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3178,(R (R Z7176 u10 10) u74 74),Z3178,Z3178⟩⟩,⟨⟨Z931,(R Z4584 u36 36),Z931,Z931⟩,⟨(R Z1655 u80 80),Z5184,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2632,Z6497,Z2632,Z2632⟩,⟨Z3282,(R (R Z7292 u10 10) u74 74),Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7657,Z35⟩,⟨(R u71 Z1180 71),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5618,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R (R Z2856 u103 103) u120 120),Z6794,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R Z455 u74 74),Z3787,Z7834,(R Z455 u74 74)⟩,⟨Z1394,(R Z4911 u36 36),Z1394,Z1394⟩,⟨Z2365,(R Z5859 u120 120),Z2365,Z2365⟩,⟨(R u121 Z2980 121),Z6947,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z4040 u8 8) u72 72),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1541,Z5054,Z1541,Z1541⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6187 u10 10) u74 74),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3199,(R (R Z7211 u10 10) u74 74),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z982 91),(R Z4696 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1789 u33 33) u36 36),Z5364,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2662,Z6593,Z2662,Z2662⟩,⟨(R Z3314 u120 120),Z7341,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,Z7697,(R u1 Z104 1)⟩,⟨Z1228,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1228,Z1228⟩,⟨(R Z2221 u108 108),Z5718,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2873,Z6838,Z2873,Z2873⟩⟩,⟨⟨(R u44 Z574 44),Z3826,Z7850,(R u44 Z574 44)⟩,⟨(R u91 Z1426 91),Z4986,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2399,Z5994,Z2399,Z2399⟩,⟨Z3093,Z6986,Z3093,Z3093⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4292,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1564 27),(R Z5097 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u34 Z2551 34),(R (R Z6223 u10 10) u74 74),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3233,(R (R Z7243 u10 10) u74 74),Z3233,Z3233⟩⟩,⟨⟨Z1016,(R (R Z4740 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u37 Z1879 37),Z5394,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2697,Z6664,Z2697,Z2697⟩,⟨Z3373,Z7385,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3689,Z7774,(R (R Z167 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4858 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,(R Z5754 u36 36),Z2276,Z2276⟩,⟨(R u121 Z2932 121),Z6872,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z645,Z3862,Z645,Z645⟩,⟨Z1489,Z5010,Z1489,Z1489⟩,⟨Z2427,Z6048,Z2427,Z2427⟩,⟨(R u121 Z3136 121),Z7022,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z910,Z4460,Z910,Z910⟩,⟨(R u16 Z1614 16),Z5141,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2588 u98 98),Z6358,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3266,(R (R Z7270 u10 10) u74 74),Z3266,Z3266⟩⟩,⟨⟨Z1036,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1036,Z1036⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z5447 u22 22),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R Z2748 u85 85),Z6715,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3473,Z7520,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3545,Z7559,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1141,(R (R Z4790 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u121 Z2106 121),(R (R Z5504 u22 22) u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2813,(R (R Z6760 u10 10) u74 74),Z2813,Z2813⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3752,Z7806,(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z1381 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,Z5816,Z2325,Z2325⟩,⟨(R u57 Z2952 57),(R (R Z6914 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z686 16),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1527,(R Z5038 u120 120),Z1527,Z1527⟩,⟨Z2449,Z6088,Z2449,Z2449⟩,⟨Z3182,(R (R Z7182 u10 10) u74 74),Z3182,Z3182⟩⟩,⟨⟨Z935,Z4616,Z935,Z935⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5201,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2644,Z6512,Z2644,Z2644⟩,⟨Z3291,Z7312,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,Z7664,(R u1 Z41 1)⟩,⟨(R u71 Z1193 71),(R (R (R (R Z4809 u8 8) u22 22) u72 72) u120 120),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2170,Z5657,Z2170,Z2170⟩,⟨Z2861,Z6801,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z541 91),Z3811,Z7838,(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),(R Z4954 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2374,(R Z5871 u120 120),Z2374,Z2374⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6954,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u71 Z761 71),(R Z4084 u36 36),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1545,Z5074,Z1545,Z1545⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6198 u10 10) u74 74),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3203,(R (R Z7227 u10 10) u74 74),Z3203,Z3203⟩⟩,⟨⟨Z995,(R Z4712 u120 120),Z995,Z995⟩,⟨(R Z1814 u103 103),(R Z5375 u36 36),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2676,Z6598,Z2676,Z2676⟩,⟨Z3322,Z7364,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,Z7702,(R u65 Z118 65)⟩,⟨(R Z1249 u120 120),(R (R Z4843 u8 8) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2227 44),Z5724,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2877,Z6852,Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z3832,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1430 91),Z4990,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,Z6010,Z2404,Z2404⟩,⟨(R Z3101 u108 108),Z7003,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4308,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1580 91),(R Z5101 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u34 Z2557 34),(R (R Z6227 u10 10) u74 74),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3245,(R (R Z7247 u10 10) u74 74),Z3245,Z3245⟩⟩,⟨⟨Z1022,(R (R Z4744 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u101 Z1898 101),Z5405,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2703 37),Z6674,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3380,Z7392,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3694,Z7784,(R Z188 u72 72)⟩,⟨(R Z1330 u10 10),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2285 37),(R Z5765 u36 36),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2936 121),Z6877,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z656,Z3873,Z656,Z656⟩,⟨(R Z1497 u85 85),(R Z5014 u36 36),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R Z2433 u103 103),Z6065,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3143 121),Z7026,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z918,Z4512,Z918,Z918⟩,⟨(R u16 Z1623 16),(R Z5148 u36 36),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2593 u98 98),Z6372,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3270,(R (R Z7280 u10 10) u74 74),Z3270,Z3270⟩⟩,⟨⟨Z1040,(R (R Z4762 u8 8) u72 72),Z1040,Z1040⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z5460 u22 22) u120 120),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2764,Z6722,Z2764,Z2764⟩,⟨Z3495,Z7535,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3551,Z7563,(R u65 Z23 65)⟩,⟨(R Z1145 u85 85),(R (R Z4796 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 (R u34 Z2119 34) 44),(R Z5544 u36 36),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨Z2830,Z6767,Z2830,Z2830⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3756,Z7811,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u91 Z1385 91),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2350 u38 38),(R Z5849 u120 120),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2956 57),Z6921,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z706,(R (R Z4008 u8 8) u72 72),Z706,Z706⟩,⟨Z1531,Z5042,Z1531,Z1531⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6096,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3188,(R (R Z7186 u10 10) u74 74),Z3188,Z3188⟩⟩,⟨⟨(R u91 Z964 91),Z4652,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z5318 u22 22),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2648,Z6577,Z2648,Z2648⟩,⟨Z3297,Z7318,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3603,Z7675,(R u65 Z64 65)⟩,⟨Z1206,(R (R Z4814 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2196,(R Z5694 u120 120),Z2196,Z2196⟩,⟨Z2865,Z6820,Z2865,Z2865⟩⟩,⟨⟨(R u91 Z550 91),Z3817,Z7842,(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),(R Z4959 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2380 u102 102),Z5956,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6973,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u71 Z770 71),(R Z4108 u120 120),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1549,Z5082,Z1549,Z1549⟩,⟨(R u121 Z2519 121),(R (R Z6204 u10 10) u74 74),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3207,(R (R Z7233 u10 10) u74 74),Z3207,Z3207⟩⟩,⟨⟨Z1005,Z4732,Z1005,Z1005⟩,⟨Z1854,(R Z5379 u36 36),Z1854,Z1854⟩,⟨Z2683,Z6614,Z2683,Z2683⟩,⟨Z3341,Z7369,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,Z7721,(R u65 Z129 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4850 u8 8) u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u44 Z2235 44),Z5736,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2882,Z6857,Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z3839,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u21 Z1455 21),Z4995,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2411,Z6028,Z2411,Z2411⟩,⟨(R u57 Z3106 57),Z7007,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4356 u22 22) u120 120),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1590 91),Z5116,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2563,(R (R Z6232 u10 10) u74 74),Z2563,Z2563⟩,⟨Z3257,(R (R Z7261 u10 10) u74 74),Z3257,Z3257⟩⟩,⟨⟨Z1028,(R (R Z4748 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u37 Z1959 37),(R Z5414 u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6690,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3443,Z7503,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3726,Z7788,(R Z192 u72 72)⟩,⟨Z1351,(R (R Z4869 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u37 Z2294 37),(R (R Z5775 u36 36) u120 120),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2940 121),Z6881,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z666 u69 69),Z3877,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1501,Z5021,Z1501,Z1501⟩,⟨Z2437,Z6069,Z2437,Z2437⟩,⟨Z3155,Z7030,Z3155,Z3155⟩⟩,⟨⟨Z923,Z4536,Z923,Z923⟩,⟨Z1636,Z5158,Z1636,Z1636⟩,⟨Z2613,Z6387,Z2613,Z2613⟩,⟨Z3274,(R (R Z7284 u10 10) u74 74),Z3274,Z3274⟩⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4768 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R Z5466 u22 22) u36 36),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6727,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3510,Z7540,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3568,Z7652,(R u65 Z31 65)⟩,⟨(R u21 Z1149 21),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u44 (R u34 Z2131 34) 44),(R Z5583 u120 120),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨Z2847,Z6773,Z2847,Z2847⟩⟩,⟨⟨(R Z429 u10 10),Z3776,Z7815,(R Z429 u10 10)⟩,⟨(R u91 Z1390 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2355 u38 38),(R Z5853 u120 120),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2976 121),Z6927,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z4024 u8 8) u72 72),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1537,Z5048,Z1537,Z1537⟩,⟨Z2464,(R (R Z6172 u10 10) u74 74),Z2464,Z2464⟩,⟨Z3195,(R (R Z7206 u10 10) u74 74),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z973 91),(R Z4680 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,(R Z5330 u36 36),Z1765,Z1765⟩,⟨Z2654,Z6582,Z2654,Z2654⟩,⟨Z3306,Z7337,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,Z7679,(R u1 Z90 1)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z4826 u8 8) u72 72),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2214,(R Z5710 u36 36),Z2214,Z2214⟩,⟨Z2869,Z6833,Z2869,Z2869⟩⟩,⟨⟨(R u91 Z558 91),Z3822,Z7846,(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),(R Z4981 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,(R (R Z5964 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3052,Z6978,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z789 16),Z4184,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1554 27),(R Z5089 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2537,(R (R Z6218 u10 10) u74 74),Z2537,Z2537⟩,⟨Z3211,(R (R Z7237 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z1012,(R (R (R Z4736 u8 8) u22 22) u72 72),Z1012,Z1012⟩,⟨(R Z1867 u98 98),Z5384,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2693,Z6624,Z2693,Z2693⟩,⟨Z3355,Z7375,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3665,Z7770,(R (R Z163 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4854 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z5748 u120 120),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2923 57),Z6861,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z639 u5 5),Z3858,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1470,Z5005,Z1470,Z1470⟩,⟨Z2418,(R (R Z6036 u10 10) u74 74),Z2418,Z2418⟩,⟨(R u57 Z3117 57),Z7012,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z883,Z4428,Z883,Z883⟩,⟨(R u91 Z1597 91),(R Z5128 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2578,Z6263,Z2578,Z2578⟩,⟨Z3262,(R (R Z7266 u10 10) u74 74),Z3262,Z3262⟩⟩,⟨⟨Z1032,(R (R (R Z4753 u8 8) u22 22) u72 72),Z1032,Z1032⟩,⟨(R u37 Z1970 37),(R (R Z5433 u22 22) u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2732 101),Z6704,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3469,Z7509,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3739,Z7792,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1357 u74 74),(R (R Z4876 u8 8) u72 72),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2307 101),(R (R Z5783 u36 36) u120 120),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2944 121),(R (R Z6903 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z671,Z3882,Z671,Z671⟩,⟨Z1507,(R Z5025 u120 120),Z1507,Z1507⟩,⟨(R u44 Z2441 44),Z6080,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3172,Z7034,Z3172,Z3172⟩⟩,⟨⟨Z927,(R Z4556 u36 36),Z927,Z927⟩,⟨Z1647,Z5177,Z1647,Z1647⟩,⟨Z2623,Z6464,Z2623,Z2623⟩,⟨Z3278,(R (R Z7288 u10 10) u74 74),Z3278,Z3278⟩⟩,⟨⟨Z1133,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1133,Z1133⟩,⟨(R u57 Z2070 57),(R (R Z5470 u22 22) u36 36),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2797,(R (R Z6748 u10 10) u74 74),Z2797,Z2797⟩,⟨Z3519,Z7545,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3536,Z7556,(R u1 Z9 1)⟩,⟨Z1138,(R (R Z4787 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u121 Z2096 121),(R Z5491 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6756 u10 10) u74 74),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3747,Z7803,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1378 91),(R (R Z4884 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),Z5799,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2949 57),(R (R Z6911 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z680,(R (R Z3980 u8 8) u72 72),Z680,Z680⟩,⟨Z1519,(R Z5032 u120 120),Z1519,Z1519⟩,⟨(R u44 Z2446 44),Z6085,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3179,(R (R Z7177 u10 10) u74 74),Z3179,Z3179⟩⟩,⟨⟨Z932,(R Z4588 u36 36),Z932,Z932⟩,⟨(R Z1656 u80 80),(R Z5187 u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2639,Z6498,Z2639,Z2639⟩,⟨Z3283,Z7308,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,Z7661,(R u1 Z36 1)⟩,⟨Z1181,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1181,Z1181⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z5639 u120 120),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R (R Z2857 u103 103) u120 120),Z6795,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u27 Z528 27),Z3789,Z7835,(R u27 Z528 27)⟩,⟨(R u27 Z1395 27),(R Z4922 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,(R Z5863 u120 120),Z2367,Z2367⟩,⟨(R u121 Z2981 121),Z6950,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z724,(R (R Z4044 u8 8) u72 72),Z724,Z724⟩,⟨Z1542,Z5055,Z1542,Z1542⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6188 u10 10) u74 74),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3200,(R (R Z7212 u10 10) u74 74),Z3200,Z3200⟩⟩,⟨⟨Z985,Z4700,Z985,Z985⟩,⟨Z1799,Z5365,Z1799,Z1799⟩,⟨Z2665,Z6594,Z2665,Z2665⟩,⟨(R Z3315 u120 120),Z7349,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3635,Z7699,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1229,(R (R Z4836 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2222,Z5719,Z2222,Z2222⟩,⟨Z2874,Z6848,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z582 16),Z3828,Z7851,(R u16 Z582 16)⟩,⟨(R u91 Z1427 91),(R Z4987 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,Z5996,Z2401,Z2401⟩,⟨Z3096,Z6988,Z3096,Z3096⟩⟩,⟨⟨(R u16 Z800 16),Z4296,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u27 Z1566 27),(R (R Z5098 u22 22) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u34 Z2553 34),(R (R Z6224 u10 10) u74 74),(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3234,(R (R Z7244 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨Z1018,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1018,Z1018⟩,⟨(R u37 Z1880 37),Z5400,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2698 u120 120),Z6666,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3375,Z7386,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z182,Z3690,Z7775,Z182⟩,⟨Z1307,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1307,Z1307⟩,⟨(R u37 Z2278 37),(R (R Z5757 u36 36) u120 120),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2933 121),Z6873,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z647,Z3864,Z647,Z647⟩,⟨(R Z1494 u85 85),Z5011,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2429 u103 103),Z6053,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3137 121),Z7023,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z913,Z4464,Z913,Z913⟩,⟨(R u16 Z1620 16),(R Z5144 u120 120),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2590 u98 98),Z6366,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3267,(R (R Z7271 u10 10) u74 74),Z3267,Z3267⟩⟩,⟨⟨Z1037,(R (R Z4759 u8 8) u72 72),Z1037,Z1037⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5452 u22 22),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2753,Z6717,Z2753,Z2753⟩,⟨Z3475,Z7531,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,Z7560,(R u65 Z19 65)⟩,⟨(R Z1142 u85 85),(R (R Z4792 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u121 Z2109 121),(R (R Z5505 u22 22) u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2815,(R (R Z6761 u10 10) u74 74),Z2815,Z2815⟩⟩,⟨⟨(R u71 Z343 71),Z3753,Z7807,(R u71 Z343 71)⟩,⟨(R u91 Z1382 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,Z5820,Z2329,Z2329⟩,⟨(R u57 Z2953 57),(R (R Z6915 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z687 16),(R (R Z3996 u8 8) u72 72),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1528,Z5039,Z1528,Z1528⟩,⟨(R u16 Z2450 16),Z6090,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3184,(R (R Z7183 u10 10) u74 74),Z3184,Z3184⟩⟩,⟨⟨(R u27 Z941 27),Z4628,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5264 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2645,Z6514,Z2645,Z2645⟩,⟨Z3293,Z7314,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3598,Z7665,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u71 Z1194 71),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 Z2172 44),(R Z5659 u120 120),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2862,Z6803,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z544 91),Z3813,Z7839,(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),(R (R Z4956 u22 22) u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2376 u102 102),Z5953,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6955,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u71 Z764 71),Z4088,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1546,Z5077,Z1546,Z1546⟩,⟨(R u57 Z2490 57),(R (R Z6201 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3204,(R (R Z7229 u10 10) u74 74),Z3204,Z3204⟩⟩,⟨⟨Z1001,(R Z4716 u120 120),Z1001,Z1001⟩,⟨(R Z1817 u103 103),(R Z5376 u36 36),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2677,Z6600,Z2677,Z2677⟩,⟨Z3326,Z7365,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3642,Z7704,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R (R Z4845 u8 8) u72 72) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u44 Z2229 44),Z5729,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2878,Z6853,Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z3833,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1446,(R Z4992 u36 36),Z1446,Z1446⟩,⟨Z2406,Z6018,Z2406,Z2406⟩,⟨(R Z3102 u108 108),Z7004,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z830,Z4312,Z830,Z830⟩,⟨(R u91 Z1584 91),Z5104,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u34 Z2558 34),(R (R Z6228 u10 10) u74 74),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3246,(R (R Z7257 u10 10) u74 74),Z3246,Z3246⟩⟩,⟨⟨Z1025,(R (R Z4745 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1899 101),(R Z5408 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6680,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3408,Z7395,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3696,Z7785,(R Z189 u72 72)⟩,⟨(R Z1331 u10 10),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2287 37),(R (R Z5770 u36 36) u120 120),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2937 121),Z6878,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z657,Z3874,Z657,Z657⟩,⟨(R Z1498 u85 85),(R (R Z5017 u36 36) u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2434 u103 103),Z6066,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3144 121),Z7027,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z920,(R Z4516 u36 36),Z920,Z920⟩,⟨(R u16 Z1626 16),(R Z5151 u36 36),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2594,Z6378,Z2594,Z2594⟩,⟨Z3271,(R (R Z7281 u10 10) u74 74),Z3271,Z3271⟩⟩,⟨⟨Z1041,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1041,Z1041⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z5462 u22 22),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R Z2774 u38 38),Z6723,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3496,Z7536,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,Z7564,(R u65 Z25 65)⟩,⟨(R Z1146 u85 85),(R (R Z4797 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u34 Z2122 34),(R Z5545 u36 36),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨Z2831,Z6768,Z2831,Z2831⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3757,Z7812,(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u91 Z1387 91),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),Z5850,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2973 121),Z6923,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z707,(R (R (R Z4012 u8 8) u36 36) u72 72),Z707,Z707⟩,⟨Z1533,(R Z5043 u120 120),Z1533,Z1533⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6098,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3192,(R (R Z7187 u10 10) u74 74),Z3192,Z3192⟩⟩,⟨⟨(R u91 Z967 91),(R Z4660 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z5320 u22 22),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2649,Z6578,Z2649,Z2649⟩,⟨Z3300,Z7319,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7676,(R u65 Z67 65)⟩,⟨Z1208,(R (R Z4815 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2207,(R Z5703 u120 120),Z2207,Z2207⟩,⟨Z2866,Z6821,Z2866,Z2866⟩⟩,⟨⟨(R u91 Z554 91),Z3818,Z7843,(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),(R Z4960 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2381 u102 102),(R (R Z5961 u10 10) u74 74),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6974,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4132 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1550,Z5083,Z1550,Z1550⟩,⟨(R u121 Z2525 121),(R (R Z6210 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3208,(R (R Z7234 u10 10) u74 74),Z3208,Z3208⟩⟩,⟨⟨Z1006,(R (R Z4733 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1863,(R Z5380 u36 36),Z1863,Z1863⟩,⟨Z2687,Z6616,Z2687,Z2687⟩,⟨Z3351,Z7371,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,Z7728,(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4851 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2236 44),Z5737,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2884,Z6858,Z2884,Z2884⟩⟩,⟨⟨Z618,Z3840,Z618,Z618⟩,⟨(R u21 Z1456 21),(R Z4998 u120 120),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2412,(R (R Z6033 u10 10) u74 74),Z2412,Z2412⟩,⟨(R u57 Z3110 57),Z7008,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4364 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),(R Z5123 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2568,Z6238,Z2568,Z2568⟩,⟨Z3258,(R (R Z7262 u10 10) u74 74),Z3258,Z3258⟩⟩,⟨⟨Z1029,(R (R Z4749 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u37 Z1960 37),(R (R Z5427 u22 22) u120 120),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6692,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3446,Z7504,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3727,Z7789,(R Z193 u72 72)⟩,⟨(R Z1354 u74 74),(R (R Z4870 u8 8) u72 72),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2296 37),(R Z5776 u36 36),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2941 121),Z6882,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z668 u69 69),Z3879,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1503,Z5022,Z1503,Z1503⟩,⟨Z2438,Z6070,Z2438,Z2438⟩,⟨Z3158,Z7031,Z3158,Z3158⟩⟩,⟨⟨Z924,(R Z4540 u120 120),Z924,Z924⟩,⟨Z1641,(R Z5174 u120 120),Z1641,Z1641⟩,⟨Z2616,Z6388,Z2616,Z2616⟩,⟨Z3275,(R (R Z7285 u10 10) u74 74),Z3275,Z3275⟩⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z4773 u8 8) u72 72),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R Z5467 u22 22) u36 36),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2784,Z6728,Z2784,Z2784⟩,⟨Z3512,Z7541,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3570,Z7654,(R u65 Z32 65)⟩,⟨(R u21 Z1150 21),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u34 Z2134 34),Z5587,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨Z2850,Z6774,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z443 65),Z3780,Z7816,(R u65 Z443 65)⟩,⟨(R u91 Z1391 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2356,Z5854,Z2356,Z2356⟩,⟨(R u121 Z2977 121),Z6928,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z4028 u8 8) u72 72),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1538,(R Z5051 u120 120),Z1538,Z1538⟩,⟨Z2469,(R (R Z6178 u10 10) u74 74),Z2469,Z2469⟩,⟨Z3196,(R (R Z7207 u10 10) u74 74),Z3196,Z3196⟩⟩,⟨⟨(R u91 Z977 91),Z4684,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z5353 u36 36),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2656,Z6583,Z2656,Z2656⟩,⟨Z3309,Z7338,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,Z7680,(R u1 Z91 1)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4827 u8 8) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2217 u108 108),(R (R Z5713 u36 36) u120 120),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2870,Z6834,Z2870,Z2870⟩⟩,⟨⟨Z565,Z3823,Z7847,Z565⟩,⟨(R u91 Z1423 91),Z4982,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,Z5966,Z2392,Z2392⟩,⟨(R u44 Z3069 44),Z6979,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4240 u120 120),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1558 27),(R Z5090 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2541,(R (R Z6220 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3213,(R (R Z7239 u10 10) u74 74),Z3213,Z3213⟩⟩,⟨⟨Z1013,(R (R Z4737 u8 8) u72 72),Z1013,Z1013⟩,⟨(R (R Z1868 u98 98) u108 108),Z5387,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2694 u120 120),Z6654,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3357,Z7376,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3666,Z7771,(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5749 u120 120),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2929 57),Z6869,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z640 u5 5),Z3859,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1476,Z5006,Z1476,Z1476⟩,⟨Z2420,Z6038,Z2420,Z2420⟩,⟨(R u57 Z3118 57),Z7013,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z898,Z4448,Z898,Z898⟩,⟨(R u91 Z1598 91),Z5131,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2580,Z6284,Z2580,Z2580⟩,⟨Z3263,(R (R Z7267 u10 10) u74 74),Z3263,Z3263⟩⟩,⟨⟨Z1033,(R (R Z4755 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u37 Z1972 37),(R Z5441 u22 22),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2734 101),Z6708,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3470,Z7510,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3742,Z7793,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1358 u74 74),(R (R Z4877 u8 8) u72 72),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2310 101),(R (R Z5785 u36 36) u120 120),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2945 121),(R (R Z6905 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z673 16),Z3883,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1510,Z5026,Z1510,Z1510⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6081,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3173,Z7035,Z3173,Z3173⟩⟩,⟨⟨Z928,(R Z4560 u36 36),Z928,Z928⟩,⟨Z1650,(R Z5179 u120 120),Z1650,Z1650⟩,⟨Z2626,Z6486,Z2626,Z2626⟩,⟨Z3279,(R (R Z7289 u10 10) u74 74),Z3279,Z3279⟩⟩,⟨⟨Z1134,(R (R Z4783 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u57 Z2074 57),(R Z5473 u22 22),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6750 u10 10) u74 74),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3521,Z7552,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39752 ok39752)
